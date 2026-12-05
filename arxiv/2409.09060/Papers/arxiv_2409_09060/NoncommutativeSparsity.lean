module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem",
arXiv:2409.09060 (v1), https://arxiv.org/abs/2409.09060 (DOI: 10.7153/mia-2025-28-33).
Original paper copyright (c) 2024 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2409_09060/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2409_09060.HilbertSparsity
public import Papers.arxiv_2409_09060.ModularFrame

/-!
# Noncommutative Sparsity and the Donoho--Elad--Gribonval--Nielsen--Fuchs Theorem

Modular `ℓ₀` and `ℓ₁` sparse representation problems over a unital `C*`-algebra `A`, the modular
null space property and its equivalence with uniform unique `ℓ₁` recovery, mutual-coherence kernel
bounds, the modular `ℓ₁` sparsity theorem, and K. Mahesh Krishna's noncommutative
Donoho--Elad--Gribonval--Nielsen--Fuchs sparsity theorem (`arXiv:2409.09060v1`), together with the
specialization bridge at `A = ℂ` to `Papers.arxiv_2409_09060.HilbertSparsity` and a concrete
overcomplete 17-element unit-inner-product frame witness over `CStarMatrix (Fin 2) (Fin 2) ℂ`
(`M₂(ℂ)`) exhibiting unique `ℓ₁` and `ℓ₀` recovery of a 2-sparse noncommuting coefficient tuple.

## Main declarations

All declarations live in `namespace Papers.arxiv_2409_09060.CStarModule`.

* `IsUniqueModularL0Solution`, `IsUniqueModularL1Solution`: unique solutions to the modular `ℓ₀`
  and `ℓ₁` minimization problems under `modularSynthesisLinearMap`.
* `HasModularNullSpaceProperty`, `hasModularNullSpaceProperty_iff_isUniqueModularL1Solution`:
  modular null space property of order `k` and its equivalence with uniform unique modular `ℓ₁`
  recovery.
* `modular_coherence_ennreal_lt_iff_mul_lt`, `modular_coherence_ennreal_lt_iff_real_lt`:
  equivalences between the `ℝ≥0∞`, product, and positive-real forms of the modular mutual-coherence
  sparsity threshold.
* `eq_neg_sum_mul_inner_of_mem_ker`, `one_add_mutualCoherence_mul_norm_le_of_mem_ker`,
  `one_add_inv_mutualCoherence_mul_norm_le_of_mem_ker`,
  `hasModularNullSpaceProperty_of_coherence`: kernel coordinate identity, norm bounds, and
  mutual-coherence sufficiency for `HasModularNullSpaceProperty`.
* `isUniqueModularL1Solution_of_coherence_ennreal`, `isUniqueModularL1Solution_of_coherence`,
  `isUniqueModularL0Solution_of_coherence_ennreal`, `isUniqueModularL0Solution_of_coherence`,
  `IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal`,
  `IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence`: modular `ℓ₁` sparsity
  theorem, noncommutative Donoho--Elad--Gribonval--Nielsen--Fuchs sparsity theorem, and combined
  global synthesis surjectivity with unique `ℓ₁`/`ℓ₀` recovery on complete modules.
* `complexCoeffEquiv`, `isUnitInnerProductFrame_complex_iff`, `mutualCoherence_complex_eq`,
  `hasModularNullSpaceProperty_complex_iff`, `isUniqueModularL1Solution_complex_iff`,
  `isUniqueModularL0Solution_complex_iff`: specialization bridge at `A = ℂ`.
* `pauliX`, `pauliZ`, `noncommRedundantFrame`, `noncommTwoSparseCoeff`,
  `inner_noncommRedundantFrame_mul_ne_comm`, `hasModularFrameBounds_noncommRedundantFrame`,
  `isUnitInnerProductFrame_noncommRedundantFrame`,
  `ker_modularSynthesisLinearMap_noncommRedundantFrame_ne_bot`,
  `mutualCoherence_noncommRedundantFrame`, `unique_modular_l1_l0_noncommTwoSparseCoeff`:
  overcomplete 17-element witness over `M₂(ℂ)` with noncommuting Gram entries, mutual coherence
  `1 / 4`, and unique `ℓ₁`/`ℓ₀` recovery.

## Source correspondence

Corresponds to `DONOHOELAD.tex` (`arXiv:2409.09060v1`), Section 2 (lines 190--329):
* Problem 2.2 (lines 191--196): `IsUniqueModularL0Solution`.
* Problem 2.3 (lines 197--202): `IsUniqueModularL1Solution`.
* Definition 2.4 and Theorem 2.5 (lines 207--262): `HasModularNullSpaceProperty`,
  `hasModularNullSpaceProperty_iff_isUniqueModularL1Solution`.
* Theorem 2.6, Equation (3), and Equation (4) (lines 264--314):
  `modular_coherence_ennreal_lt_iff_mul_lt`, `modular_coherence_ennreal_lt_iff_real_lt`,
  `eq_neg_sum_mul_inner_of_mem_ker`, `one_add_mutualCoherence_mul_norm_le_of_mem_ker`,
  `one_add_inv_mutualCoherence_mul_norm_le_of_mem_ker`, `hasModularNullSpaceProperty_of_coherence`,
  `isUniqueModularL1Solution_of_coherence_ennreal`, `isUniqueModularL1Solution_of_coherence`.
* Theorem 2.7 (Noncommutative Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem,
  lines 315--329): `isUniqueModularL0Solution_of_coherence_ennreal`,
  `isUniqueModularL0Solution_of_coherence`,
  `IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal`,
  `IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder WithCStarModule ENNReal CStarAlgebra
open CStarModule

namespace Papers.arxiv_2409_09060.CStarModule

/-! ### Modular `ℓ₀` and `ℓ₁` Sparse Representation Problems -/

section ModularL0Problem

variable {A E ι : Type*} [Ring A] [AddCommGroup E] [Module A E] [Fintype ι]

variable (A) in
/-- `c : C⋆ᵐᵒᵈ(A, ι → A)` is the unique solution to the modular `ℓ₀`-minimization problem
`minimize ‖d‖₀ subject to θ_τ* d = x` over `A` if `modularSynthesisLinearMap A τ c = x` and every
distinct feasible tuple `d ≠ c` with `modularSynthesisLinearMap A τ d = x` satisfies
`l0Count c < l0Count d`. -/
def IsUniqueModularL0Solution (τ : ι → E) (x : E) (c : C⋆ᵐᵒᵈ(A, ι → A)) : Prop :=
  modularSynthesisLinearMap A τ c = x ∧
    ∀ d : C⋆ᵐᵒᵈ(A, ι → A), modularSynthesisLinearMap A τ d = x → d ≠ c → l0Count c < l0Count d

variable (A) in
/-- Definitional equation for `CStarModule.IsUniqueModularL0Solution`. -/
theorem isUniqueModularL0Solution_def (τ : ι → E) (x : E) (c : C⋆ᵐᵒᵈ(A, ι → A)) :
    IsUniqueModularL0Solution A τ x c = (modularSynthesisLinearMap A τ c = x ∧
      ∀ d : C⋆ᵐᵒᵈ(A, ι → A),
        modularSynthesisLinearMap A τ d = x → d ≠ c → l0Count c < l0Count d) := rfl

@[simp, grind =]
theorem isUniqueModularL0Solution_iff {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)} :
    IsUniqueModularL0Solution A τ x c ↔ modularSynthesisLinearMap A τ c = x ∧
      ∀ d : C⋆ᵐᵒᵈ(A, ι → A),
        modularSynthesisLinearMap A τ d = x → d ≠ c → l0Count c < l0Count d := Iff.rfl

/-- Feasibility `modularSynthesisLinearMap A τ c = x` of a unique modular `ℓ₀` solution. -/
theorem IsUniqueModularL0Solution.synthesis_eq {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL0Solution A τ x c) : modularSynthesisLinearMap A τ c = x := hc.1
/-- Strict modular `ℓ₀` optimality `l0Count c < l0Count d` against any distinct feasible `d ≠ c`. -/
theorem IsUniqueModularL0Solution.lt_of_ne {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL0Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x)
    (hne : d ≠ c) : l0Count c < l0Count d := hc.2 d hd hne
/-- Weak modular `ℓ₀` optimality `l0Count c ≤ l0Count d` against any feasible `d`. -/
theorem IsUniqueModularL0Solution.le {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL0Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x) :
    l0Count c ≤ l0Count d := by
  by_cases hne : d = c; · subst hne; exact le_rfl
  exact (hc.lt_of_ne hd hne).le
/-- Any feasible `d` with `l0Count d ≤ l0Count c` coincides with the unique modular `ℓ₀` solution
`c`. -/
theorem IsUniqueModularL0Solution.eq_of_l0Count_le {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL0Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x)
    (hle : l0Count d ≤ l0Count c) : d = c := by
  by_contra hne; exact (hc.lt_of_ne hd hne).not_ge hle
/-- Uniqueness of solutions satisfying `IsUniqueModularL0Solution A τ x`. -/
theorem IsUniqueModularL0Solution.unique {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL0Solution A τ x c) (hd : IsUniqueModularL0Solution A τ x d) : c = d :=
  hd.eq_of_l0Count_le hc.synthesis_eq (hc.le hd.synthesis_eq)

variable (A) in
/-- The zero coefficient tuple `0` is always the unique modular `ℓ₀` solution for `0 : E`. -/
theorem isUniqueModularL0Solution_zero (τ : ι → E) : IsUniqueModularL0Solution A τ 0 0 :=
  ⟨map_zero (modularSynthesisLinearMap A τ),
    fun _ _ hd ↦ by rw [l0Count_zero]; exact l0Count_pos_of_ne_zero hd⟩

end ModularL0Problem

section ModularL1Problem

variable {A E ι : Type*} [SeminormedRing A] [AddCommGroup E] [Module A E] [Fintype ι]

variable (A) in
/-- `c : C⋆ᵐᵒᵈ(A, ι → A)` is the unique solution to the modular `ℓ₁`-minimization problem
`minimize ‖d‖₁ subject to θ_τ* d = x` over `A` if `modularSynthesisLinearMap A τ c = x` and every
distinct feasible tuple `d ≠ c` with `modularSynthesisLinearMap A τ d = x` satisfies
`l1Norm c < l1Norm d`. -/
def IsUniqueModularL1Solution (τ : ι → E) (x : E) (c : C⋆ᵐᵒᵈ(A, ι → A)) : Prop :=
  modularSynthesisLinearMap A τ c = x ∧
    ∀ d : C⋆ᵐᵒᵈ(A, ι → A), modularSynthesisLinearMap A τ d = x → d ≠ c → l1Norm c < l1Norm d

variable (A) in
/-- Definitional equation for `CStarModule.IsUniqueModularL1Solution`. -/
theorem isUniqueModularL1Solution_def (τ : ι → E) (x : E) (c : C⋆ᵐᵒᵈ(A, ι → A)) :
    IsUniqueModularL1Solution A τ x c = (modularSynthesisLinearMap A τ c = x ∧
      ∀ d : C⋆ᵐᵒᵈ(A, ι → A),
        modularSynthesisLinearMap A τ d = x → d ≠ c → l1Norm c < l1Norm d) := rfl

@[simp, grind =]
theorem isUniqueModularL1Solution_iff {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)} :
    IsUniqueModularL1Solution A τ x c ↔ modularSynthesisLinearMap A τ c = x ∧
      ∀ d : C⋆ᵐᵒᵈ(A, ι → A),
        modularSynthesisLinearMap A τ d = x → d ≠ c → l1Norm c < l1Norm d := Iff.rfl

/-- Feasibility `modularSynthesisLinearMap A τ c = x` of a unique modular `ℓ₁` solution. -/
theorem IsUniqueModularL1Solution.synthesis_eq {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL1Solution A τ x c) : modularSynthesisLinearMap A τ c = x := hc.1
/-- Strict modular `ℓ₁` optimality `l1Norm c < l1Norm d` against any distinct feasible `d ≠ c`. -/
theorem IsUniqueModularL1Solution.lt_of_ne {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL1Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x)
    (hne : d ≠ c) : l1Norm c < l1Norm d := hc.2 d hd hne
/-- Weak modular `ℓ₁` optimality `l1Norm c ≤ l1Norm d` against any feasible `d`. -/
theorem IsUniqueModularL1Solution.le {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL1Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x) :
    l1Norm c ≤ l1Norm d := by
  by_cases hne : d = c; · subst hne; exact le_rfl
  exact (hc.lt_of_ne hd hne).le
/-- Any feasible `d` with `l1Norm d ≤ l1Norm c` coincides with the unique modular `ℓ₁` solution
`c`. -/
theorem IsUniqueModularL1Solution.eq_of_l1Norm_le {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL1Solution A τ x c) (hd : modularSynthesisLinearMap A τ d = x)
    (hle : l1Norm d ≤ l1Norm c) : d = c := by
  by_contra hne; exact (hc.lt_of_ne hd hne).not_ge hle
/-- Uniqueness of solutions satisfying `IsUniqueModularL1Solution A τ x`. -/
theorem IsUniqueModularL1Solution.unique {τ : ι → E} {x : E} {c d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hc : IsUniqueModularL1Solution A τ x c) (hd : IsUniqueModularL1Solution A τ x d) : c = d :=
  hd.eq_of_l1Norm_le hc.synthesis_eq (hc.le hd.synthesis_eq)

end ModularL1Problem

/-- Over a normed ring `A`, the zero coefficient tuple `0` is always the unique modular `ℓ₁`
solution for `0 : E`. -/
theorem isUniqueModularL1Solution_zero (A : Type*) {E ι : Type*} [NormedRing A] [AddCommGroup E]
    [Module A E] [Fintype ι] (τ : ι → E) : IsUniqueModularL1Solution A τ 0 0 :=
  ⟨map_zero (modularSynthesisLinearMap A τ),
    fun _ _ hd ↦ by rw [l1Norm_zero]; exact l1Norm_pos_of_ne_zero hd⟩

/-! ### Modular Null Space Property and Equivalence Theorem -/

section ModularNullSpaceProperty

section Seminormed

variable {A E ι : Type*} [SeminormedRing A] [AddCommGroup E] [Module A E] [Fintype ι]

variable (A) in
/-- A finite family `τ : ι → E` satisfies the modular null space property of order `k` over `A` if
for every coordinate subset `M : Finset ι` with `M.card ≤ k` and every nonzero tuple `d ≠ 0` in
`LinearMap.ker (modularSynthesisLinearMap A τ)`,
`l1Norm (restrict (↑M : Set ι) d) < (1 / 2) * l1Norm d`. -/
def HasModularNullSpaceProperty (k : ℕ) (τ : ι → E) : Prop :=
  ∀ M : Finset ι, M.card ≤ k →
    ∀ d ∈ LinearMap.ker (modularSynthesisLinearMap A τ), d ≠ 0 →
      l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d

variable (A) in
/-- Definitional equation for `CStarModule.HasModularNullSpaceProperty`. -/
theorem hasModularNullSpaceProperty_def (k : ℕ) (τ : ι → E) :
    HasModularNullSpaceProperty A k τ = (∀ M : Finset ι, M.card ≤ k →
      ∀ d ∈ LinearMap.ker (modularSynthesisLinearMap A τ), d ≠ 0 →
        l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d) := rfl

@[simp, grind =]
theorem hasModularNullSpaceProperty_iff {k : ℕ} {τ : ι → E} :
    HasModularNullSpaceProperty A k τ ↔ ∀ M : Finset ι, M.card ≤ k →
      ∀ d ∈ LinearMap.ker (modularSynthesisLinearMap A τ), d ≠ 0 →
        l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d := Iff.rfl

/-- Antitonicity of `HasModularNullSpaceProperty` in the sparsity order `k`: if `k₁ ≤ k₂` and `τ`
has the modular null space property of order `k₂`, then `τ` has the modular null space property of
order `k₁`. -/
theorem HasModularNullSpaceProperty.anti {k₁ k₂ : ℕ} {τ : ι → E} (hk : k₁ ≤ k₂)
    (h : HasModularNullSpaceProperty A k₂ τ) : HasModularNullSpaceProperty A k₁ τ :=
  fun M hM ↦ h M (hM.trans hk)

end Seminormed

variable {A E ι : Type*} [NormedRing A] [AddCommGroup E] [Module A E] [Fintype ι]

variable (A) in
/-- Over a normed ring `A`, every finite family `τ : ι → E` satisfies the modular null space
property of order `0`. -/
theorem hasModularNullSpaceProperty_zero (τ : ι → E) : HasModularNullSpaceProperty A 0 τ := by
  intro M hM d _ hd0
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hM), Finset.coe_empty, restrict_empty,
    l1Norm_zero]
  exact mul_pos (by norm_num) (l1Norm_pos_of_ne_zero hd0)

/-- **Modular Null Space Property Equivalence Theorem**: over any normed ring `A`, a finite family
`τ : ι → E` satisfies `HasModularNullSpaceProperty A k τ` if and only if every `c` with
`l0Count c ≤ k` is the unique modular `ℓ₁` solution for `x = modularSynthesisLinearMap A τ c`. -/
theorem hasModularNullSpaceProperty_iff_isUniqueModularL1Solution {k : ℕ} {τ : ι → E} :
    HasModularNullSpaceProperty A k τ ↔
      ∀ (x : E) (c : C⋆ᵐᵒᵈ(A, ι → A)),
        x = modularSynthesisLinearMap A τ c → l0Count c ≤ k →
          IsUniqueModularL1Solution A τ x c := by
  refine ⟨fun hnsp x c hx hc ↦ ?_, fun huniq M hM d hd_ker hd0 ↦ ?_⟩
  · refine ⟨hx.symm, fun b hb hne ↦ ?_⟩
    classical
    set M : Finset ι := Finset.univ.filter fun j : ι ↦ (⇑c : ι → A) j ≠ 0
    have hM_set : (↑M : Set ι) = Function.support (⇑c : ι → A) := by
      ext j
      simp only [M, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.mem_support]
    have hM_card : M.card ≤ k := by rwa [← l0Count_eq_card_filter c]
    set a : C⋆ᵐᵒᵈ(A, ι → A) := b - c
    have ha_ker : a ∈ LinearMap.ker (modularSynthesisLinearMap A τ) := by
      rw [LinearMap.mem_ker, map_sub, hb, ← hx, sub_self]
    have ha_nsp := hnsp M hM_card a ha_ker (sub_ne_zero.mpr hne)
    have ha_split := l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) a
    have ha_lt : l1Norm (restrict (↑M : Set ι) a) < l1Norm (restrict (↑M : Set ι)ᶜ a) := by linarith
    have hc_M : restrict (↑M : Set ι) c = c := by rw [hM_set, restrict_support_self]
    have hc_Mc : restrict (↑M : Set ι)ᶜ c = 0 := by rw [hM_set, restrict_compl_support_self]
    have ha_Mc : restrict (↑M : Set ι)ᶜ a = restrict (↑M : Set ι)ᶜ b := by
      rw [show a = b - c from rfl, restrict_sub, hc_Mc, sub_zero]
    have hdiff_M :
        l1Norm c - l1Norm (restrict (↑M : Set ι) b) ≤ l1Norm (restrict (↑M : Set ι) a) := by
      calc l1Norm c - l1Norm (restrict (↑M : Set ι) b)
          = l1Norm (restrict (↑M : Set ι) c) - l1Norm (restrict (↑M : Set ι) b) := by rw [hc_M]
        _ ≤ l1Norm (restrict (↑M : Set ι) c - restrict (↑M : Set ι) b) := sub_l1Norm_le _ _
        _ = l1Norm (-restrict (↑M : Set ι) a) := by
              rw [show a = b - c from rfl, restrict_sub, neg_sub]
        _ = l1Norm (restrict (↑M : Set ι) a) := l1Norm_neg _
    have hb_split := l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) b
    rw [ha_Mc] at ha_lt
    linarith
  · set c : C⋆ᵐᵒᵈ(A, ι → A) := restrict (↑M : Set ι) d
    set b : C⋆ᵐᵒᵈ(A, ι → A) := -restrict (↑M : Set ι)ᶜ d
    have hcu := huniq (modularSynthesisLinearMap A τ c) c rfl
      ((l0Count_restrict_finset_le_card M d).trans hM)
    have hb_syn : modularSynthesisLinearMap A τ b = modularSynthesisLinearMap A τ c := by
      have hsum : modularSynthesisLinearMap A τ c +
          modularSynthesisLinearMap A τ (restrict (↑M : Set ι)ᶜ d) = 0 := by
        rw [← map_add, restrict_add_restrict_compl, LinearMap.mem_ker.mp hd_ker]
      rw [show b = -restrict (↑M : Set ι)ᶜ d from rfl, map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
    have hlt :=
      hcu.lt_of_ne hb_syn (restrict_ne_neg_restrict_compl_of_ne_zero (↑M : Set ι) hd0).symm
    rw [show b = -restrict (↑M : Set ι)ᶜ d from rfl, l1Norm_neg] at hlt
    have hsplit := l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) d
    linarith

end ModularNullSpaceProperty

/-! ### Mutual-Coherence Bridges, Kernel Entry Bounds, and Noncommutative Sparsity Theorems -/

section CoherenceThresholds

variable {A E ι : Type*} [SeminormedAddCommGroup A] [Inner A E]

/-- Equivalence between the extended-nonnegative-real modular coherence bound
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))` (evaluating to `⊤`
when `mutualCoherence A τ = 0`) and the division-free real inequality
`(2 * l0Count c - 1) * mutualCoherence A τ < 1`. -/
theorem modular_coherence_ennreal_lt_iff_mul_lt {τ : ι → E} {c : C⋆ᵐᵒᵈ(A, ι → A)} :
    ((l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))) ↔
      (2 * (l0Count c : ℝ) - 1) * mutualCoherence A τ < 1 := by
  set μ : ℝ := mutualCoherence A τ
  have hμ_nn : 0 ≤ μ := mutualCoherence_nonneg (A := A) τ
  rcases hμ_nn.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero, add_top,
      ENNReal.mul_top (by simp), mul_zero]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ ENNReal.natCast_lt_top (l0Count c)⟩
  · have hrhs_pos : 0 < (1 / 2 : ℝ) * (1 + 1 / μ) := by positivity
    have heq : (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal μ) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 + 1 / μ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one]
    rw [heq, ← ENNReal.ofReal_natCast (l0Count c), ENNReal.ofReal_lt_ofReal_iff hrhs_pos,
      ← lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- When `0 < mutualCoherence A τ`, the `ℝ≥0∞` modular coherence bound is equivalent to the real
division inequality `(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence A τ)`. -/
theorem modular_coherence_ennreal_lt_iff_real_lt {τ : ι → E} {c : C⋆ᵐᵒᵈ(A, ι → A)}
    (hμ : 0 < mutualCoherence A τ) :
    ((l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))) ↔
      (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence A τ) := by
  rw [modular_coherence_ennreal_lt_iff_mul_lt, ← lt_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

end CoherenceThresholds

section NoncommutativeSparsityTheorems

variable {A E ι : Type*} [CStarAlgebra A] [PartialOrder A] [AddCommGroup E] [Module ℂ E]
  [Module A E] [Norm E] [CStarModule A E] [Fintype ι]

/-- Kernel coordinate identity: if `τ : ι → E` has unit inner product over `A` and
`d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)`, then each coordinate satisfies
`d k = -∑ j ∈ Finset.univ.filter (· ≠ k), d j * ⟪τ k, τ j⟫_A`. -/
theorem eq_neg_sum_mul_inner_of_mem_ker [DecidableEq ι] {τ : ι → E}
    (hunit : HasUnitInnerProduct A τ) {d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hd : d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)) (k : ι) :
    d k = -∑ j ∈ Finset.univ.filter (· ≠ k), d j * ⟪τ k, τ j⟫_A := by
  have hinner : ∑ j : ι, d j * ⟪τ k, τ j⟫_A = 0 := by
    have h0 : ⟪τ k, modularSynthesisLinearMap A τ d⟫_A = 0 := by
      rw [LinearMap.mem_ker.mp hd, _root_.CStarModule.inner_zero_right]
    rw [modularSynthesisLinearMap_apply, inner_sum_right] at h0
    have hsum_eq : ∑ j : ι, ⟪τ k, d j • τ j⟫_A = ∑ j : ι, d j * ⟪τ k, τ j⟫_A :=
      Finset.sum_congr rfl fun _ _ ↦ inner_op_smul_right
    rwa [hsum_eq] at h0
  have hfilt : Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by
    ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have he := Finset.add_sum_erase Finset.univ (fun j ↦ d j * ⟪τ k, τ j⟫_A) (Finset.mem_univ k)
  rw [hunit k, mul_one, hfilt, hinner] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Division-free kernel coordinate norm bound: for any unit-inner-product family `τ : ι → E` and
any `d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)`,
`(1 + mutualCoherence A τ) * ‖d k‖ ≤ mutualCoherence A τ * l1Norm d`. -/
theorem one_add_mutualCoherence_mul_norm_le_of_mem_ker {τ : ι → E}
    (hunit : HasUnitInnerProduct A τ) {d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hd : d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)) (k : ι) :
    (1 + mutualCoherence A τ) * ‖d k‖ ≤ mutualCoherence A τ * l1Norm d := by
  classical
  have hdk := eq_neg_sum_mul_inner_of_mem_ker hunit hd k
  have hfilt : Finset.univ.filter (· ≠ k) = Finset.univ.erase k := by
    ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have hnorm : ‖d k‖ ≤ (l1Norm d - ‖d k‖) * mutualCoherence A τ := by
    calc ‖d k‖
        = ‖∑ j ∈ Finset.univ.erase k, d j * ⟪τ k, τ j⟫_A‖ := by rw [hdk, hfilt, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖d j * ⟪τ k, τ j⟫_A‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖d j‖ * ‖⟪τ k, τ j⟫_A‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖d j‖ * mutualCoherence A τ := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact norm_inner_le_mutualCoherence τ (Finset.ne_of_mem_erase hj).symm
      _ = (∑ j ∈ Finset.univ.erase k, ‖d j‖) * mutualCoherence A τ := (Finset.sum_mul _ _ _).symm
      _ = (l1Norm d - ‖d k‖) * mutualCoherence A τ := by
            have hl1 := Finset.sum_erase_add Finset.univ (fun j ↦ ‖d j‖) (Finset.mem_univ k)
            rw [← l1Norm_def] at hl1
            rw [eq_sub_of_add_eq hl1]
  linarith

/-- Positive-coherence kernel coordinate norm bound: when `τ : ι → E` has unit inner product,
`0 < mutualCoherence A τ`, and `d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)`,
`(1 + 1 / mutualCoherence A τ) * ‖d k‖ ≤ l1Norm d`. -/
theorem one_add_inv_mutualCoherence_mul_norm_le_of_mem_ker {τ : ι → E}
    (hunit : HasUnitInnerProduct A τ) (hμ : 0 < mutualCoherence A τ)
    {d : C⋆ᵐᵒᵈ(A, ι → A)} (hd : d ∈ LinearMap.ker (modularSynthesisLinearMap A τ)) (k : ι) :
    (1 + 1 / mutualCoherence A τ) * ‖d k‖ ≤ l1Norm d := by
  have hle := one_add_mutualCoherence_mul_norm_le_of_mem_ker hunit hd k
  have hdiv : ((1 + mutualCoherence A τ) * ‖d k‖) / mutualCoherence A τ ≤ l1Norm d :=
    (div_le_iff₀ hμ).mpr (by linarith)
  have hne : mutualCoherence A τ ≠ 0 := hμ.ne'
  have heq : (1 + 1 / mutualCoherence A τ) * ‖d k‖ =
      ((1 + mutualCoherence A τ) * ‖d k‖) / mutualCoherence A τ := by field_simp; ring
  rwa [heq]

/-- Mutual-coherence sufficient condition for the modular null space property: if `τ : ι → E` has
unit inner product and `(2 * k - 1) * mutualCoherence A τ < 1`, then
`HasModularNullSpaceProperty A k τ`. -/
theorem hasModularNullSpaceProperty_of_coherence {τ : ι → E} {k : ℕ}
    (hunit : HasUnitInnerProduct A τ) (hk : (2 * (k : ℝ) - 1) * mutualCoherence A τ < 1) :
    HasModularNullSpaceProperty A k τ := by
  intro M hM d hd_ker hd0
  set μ : ℝ := mutualCoherence A τ
  have hμ_nn : 0 ≤ μ := mutualCoherence_nonneg τ
  have h1μ_pos : 0 < 1 + μ := by linarith
  have hd_pos : 0 < l1Norm d := l1Norm_pos_of_ne_zero hd0
  have hsum : (1 + μ) * l1Norm (restrict (↑M : Set ι) d) ≤ (M.card : ℝ) * (μ * l1Norm d) := by
    rw [l1Norm_restrict_eq_sum_finset, Finset.mul_sum]
    calc ∑ i ∈ M, (1 + μ) * ‖d i‖
        ≤ ∑ _i ∈ M, μ * l1Norm d :=
          Finset.sum_le_sum fun i _ ↦ one_add_mutualCoherence_mul_norm_le_of_mem_ker hunit hd_ker i
      _ = (M.card : ℝ) * (μ * l1Norm d) := by simp
  have hcard_le : (M.card : ℝ) * (μ * l1Norm d) ≤ ((k : ℝ) * μ) * l1Norm d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (mul_nonneg hμ_nn hd_pos.le)
  have hk_lt : ((k : ℝ) * μ) * l1Norm d < (1 + μ) * ((1 / 2 : ℝ) * l1Norm d) := by
    have hcoeff : (k : ℝ) * μ < (1 + μ) * (1 / 2 : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hcoeff hd_pos
    linarith
  exact lt_of_mul_lt_mul_left (hsum.trans_lt (hcard_le.trans_lt hk_lt)) h1μ_pos.le

/-- **Modular `ℓ₁` Sparsity Theorem** (`ℝ≥0∞` coherence form, valid including when
`mutualCoherence A τ = 0`): for any unit-inner-product family `τ : ι → E`, if
`x = modularSynthesisLinearMap A τ c` and
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))`, then `c` is the
unique modular `ℓ₁` solution for `x`. -/
theorem isUniqueModularL1Solution_of_coherence_ennreal {τ : ι → E} {x : E}
    {c : C⋆ᵐᵒᵈ(A, ι → A)} (hunit : HasUnitInnerProduct A τ)
    (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))) :
    IsUniqueModularL1Solution A τ x c :=
  hasModularNullSpaceProperty_iff_isUniqueModularL1Solution.mp
    (hasModularNullSpaceProperty_of_coherence hunit (modular_coherence_ennreal_lt_iff_mul_lt.mp hc))
    x c hx le_rfl

/-- **Modular `ℓ₁` Sparsity Theorem** (positive-coherence real form): for any unit-inner-product
family `τ : ι → E` with `0 < mutualCoherence A τ`, if `x = modularSynthesisLinearMap A τ c` and
`(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence A τ)`, then `c` is the unique modular `ℓ₁`
solution for `x`. -/
theorem isUniqueModularL1Solution_of_coherence {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)}
    (hunit : HasUnitInnerProduct A τ) (hμ : 0 < mutualCoherence A τ)
    (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence A τ)) :
    IsUniqueModularL1Solution A τ x c :=
  isUniqueModularL1Solution_of_coherence_ennreal hunit hx
    ((modular_coherence_ennreal_lt_iff_real_lt hμ).mpr hc)

/-- **Noncommutative Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem** (`ℝ≥0∞` coherence
form, valid including when `mutualCoherence A τ = 0`): for any unit-inner-product family
`τ : ι → E`, if `x = modularSynthesisLinearMap A τ c` and
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))`, then `c` is the
unique modular `ℓ₀` solution for `x`. -/
theorem isUniqueModularL0Solution_of_coherence_ennreal {τ : ι → E} {x : E}
    {c : C⋆ᵐᵒᵈ(A, ι → A)} (hunit : HasUnitInnerProduct A τ)
    (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))) :
    IsUniqueModularL0Solution A τ x c := by
  have hc1 := isUniqueModularL1Solution_of_coherence_ennreal hunit hx hc
  refine ⟨hx.symm, fun d hd hne ↦ ?_⟩
  by_contra hnot_lt
  have hd_le : (l0Count d : ℝ≥0∞) ≤ (l0Count c : ℝ≥0∞) := Nat.cast_le.mpr (not_lt.mp hnot_lt)
  have hd1 := isUniqueModularL1Solution_of_coherence_ennreal hunit hd.symm (hd_le.trans_lt hc)
  exact lt_asymm (hc1.lt_of_ne hd hne) (hd1.lt_of_ne hx.symm hne.symm)

/-- **Noncommutative Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem** (positive-coherence
real form): for any unit-inner-product family `τ : ι → E` with `0 < mutualCoherence A τ`, if
`x = modularSynthesisLinearMap A τ c` and
`(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence A τ)`, then `c` is the unique modular `ℓ₀`
solution for `x`. -/
theorem isUniqueModularL0Solution_of_coherence {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)}
    (hunit : HasUnitInnerProduct A τ) (hμ : 0 < mutualCoherence A τ)
    (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence A τ)) :
    IsUniqueModularL0Solution A τ x c :=
  isUniqueModularL0Solution_of_coherence_ennreal hunit hx
    ((modular_coherence_ennreal_lt_iff_real_lt hμ).mpr hc)

end NoncommutativeSparsityTheorems

section CompleteUnitInnerProductFrame

variable {A E ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] [CompleteSpace E]
  [Fintype ι]

/-- Combined global synthesis surjectivity and unique modular `ℓ₁` and `ℓ₀` sparse recovery on a
complete Hilbert `C*`-module (`ℝ≥0∞` coherence form): for any unit-inner-product modular frame
`τ : ι → E`, every `y : E` admits a synthesis representation `modularSynthesisLinearMap A τ d = y`,
and any `c` with `x = modularSynthesisLinearMap A τ c` satisfying
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))` is simultaneously
the unique modular `ℓ₁` solution and the unique modular `ℓ₀` solution for `x`. -/
theorem IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal
    {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)} (hτ : IsUnitInnerProductFrame A τ)
    (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence A τ))) :
    (∀ y : E, ∃ d : C⋆ᵐᵒᵈ(A, ι → A), modularSynthesisLinearMap A τ d = y) ∧
      (IsUniqueModularL1Solution A τ x c ∧ IsUniqueModularL0Solution A τ x c) :=
  ⟨hτ.isModularFrame.surjective_modularSynthesisLinearMap,
    isUniqueModularL1Solution_of_coherence_ennreal hτ.hasUnitInnerProduct hx hc,
    isUniqueModularL0Solution_of_coherence_ennreal hτ.hasUnitInnerProduct hx hc⟩

/-- Combined global synthesis surjectivity and unique modular `ℓ₁` and `ℓ₀` sparse recovery on a
complete Hilbert `C*`-module (positive-coherence real form): for any unit-inner-product modular
frame `τ : ι → E` with `0 < mutualCoherence A τ`, every `y : E` admits a synthesis representation
`modularSynthesisLinearMap A τ d = y`, and any `c` with `x = modularSynthesisLinearMap A τ c`
satisfying `(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence A τ)` is simultaneously the unique
modular `ℓ₁` solution and the unique modular `ℓ₀` solution for `x`. -/
theorem IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence
    {τ : ι → E} {x : E} {c : C⋆ᵐᵒᵈ(A, ι → A)} (hτ : IsUnitInnerProductFrame A τ)
    (hμ : 0 < mutualCoherence A τ) (hx : x = modularSynthesisLinearMap A τ c)
    (hc : (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence A τ)) :
    (∀ y : E, ∃ d : C⋆ᵐᵒᵈ(A, ι → A), modularSynthesisLinearMap A τ d = y) ∧
      (IsUniqueModularL1Solution A τ x c ∧ IsUniqueModularL0Solution A τ x c) :=
  hτ.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal hx
    ((modular_coherence_ennreal_lt_iff_real_lt hμ).mpr hc)

end CompleteUnitInnerProductFrame

/-! ### Specialization Bridge at `A = ℂ` to Classical Hilbert-Space Sparsity -/

section ComplexSparsityBridge

/-- Canonical `ℂ`-linear equivalence `C⋆ᵐᵒᵈ(ℂ, ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι` identifying the
standard Hilbert `ℂ`-module of coordinate tuples with `EuclideanSpace ℂ ι`. -/
noncomputable def complexCoeffEquiv (ι : Type*) : C⋆ᵐᵒᵈ(ℂ, ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  (WithCStarModule.linearEquiv ℂ ℂ (ι → ℂ)).trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm

/-- Definitional equation for `CStarModule.complexCoeffEquiv`. -/
theorem complexCoeffEquiv_def (ι : Type*) :
    complexCoeffEquiv ι =
      (WithCStarModule.linearEquiv ℂ ℂ (ι → ℂ)).trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm := rfl
@[simp, grind =] theorem complexCoeffEquiv_apply {ι : Type*} (d : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)) (j : ι) :
    complexCoeffEquiv ι d j = d j := rfl
@[simp, grind =] theorem complexCoeffEquiv_symm_apply {ι : Type*} (d : EuclideanSpace ℂ ι) (j : ι) :
    (complexCoeffEquiv ι).symm d j = d j := rfl
@[simp, grind =] theorem l0Count_complexCoeffEquiv {ι : Type*} (d : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)) :
    FiniteFrame.l0Count (complexCoeffEquiv ι d) = l0Count d := by
  rw [FiniteFrame.l0Count_def, l0Count_def]; rfl
@[simp, grind =] theorem l0Count_complexCoeffEquiv_symm {ι : Type*} (d : EuclideanSpace ℂ ι) :
    l0Count ((complexCoeffEquiv ι).symm d) = FiniteFrame.l0Count d := by
  rw [l0Count_def, FiniteFrame.l0Count_def]; rfl
@[simp, grind =] theorem l1Norm_complexCoeffEquiv {ι : Type*} [Fintype ι] (d : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)) :
    FiniteFrame.l1Norm (complexCoeffEquiv ι d) = l1Norm d := by
  rw [FiniteFrame.l1Norm_def, l1Norm_def]; rfl
@[simp, grind =] theorem l1Norm_complexCoeffEquiv_symm {ι : Type*} [Fintype ι]
    (d : EuclideanSpace ℂ ι) :
    l1Norm ((complexCoeffEquiv ι).symm d) = FiniteFrame.l1Norm d := by
  rw [l1Norm_def, FiniteFrame.l1Norm_def]; rfl
@[simp, grind =] theorem restrict_complexCoeffEquiv {ι : Type*} (s : Set ι) (d : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)) :
    FiniteFrame.restrict s (complexCoeffEquiv ι d) = complexCoeffEquiv ι (restrict s d) := by
  ext j; rw [FiniteFrame.restrict_apply, complexCoeffEquiv_apply, restrict_apply]; rfl

section InnerProductSpaceBridge

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Over `A = ℂ`, the modular mutual coherence `mutualCoherence ℂ τ` equals the Hilbert-space
mutual coherence `FiniteFrame.mutualCoherence ℂ τ`. -/
theorem mutualCoherence_complex_eq (τ : ι → H) :
    mutualCoherence ℂ τ = FiniteFrame.mutualCoherence ℂ τ := by
  rw [mutualCoherence_def, FiniteFrame.mutualCoherence_def]

variable [Fintype ι]

@[grind =]
theorem synthesisMap_complexCoeffEquiv (τ : ι → H) (d : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)) :
    TauCeti.synthesisMap ℂ τ (complexCoeffEquiv ι d) = modularSynthesisLinearMap ℂ τ d := by
  rw [TauCeti.synthesisMap_apply, modularSynthesisLinearMap_apply]; rfl

@[simp, grind =]
theorem modularSynthesisLinearMap_complexCoeffEquiv_symm (τ : ι → H) (d : EuclideanSpace ℂ ι) :
    modularSynthesisLinearMap ℂ τ ((complexCoeffEquiv ι).symm d) = TauCeti.synthesisMap ℂ τ d := by
  rw [modularSynthesisLinearMap_apply, TauCeti.synthesisMap_apply]; rfl

/-- Over `A = ℂ`, `IsUnitInnerProductFrame ℂ τ` is equivalent to
`FiniteFrame.IsNormalizedFrame ℂ τ`. -/
theorem isUnitInnerProductFrame_complex_iff {τ : ι → H} :
    IsUnitInnerProductFrame ℂ τ ↔ FiniteFrame.IsNormalizedFrame ℂ τ := by
  rw [isUnitInnerProductFrame_iff, FiniteFrame.isNormalizedFrame_iff, isModularFrame_complex_iff,
    hasUnitInnerProduct_complex_iff, FiniteFrame.isUnitNorm_iff]

/-- Over `A = ℂ`, `HasModularNullSpaceProperty ℂ k τ` is equivalent to
`FiniteFrame.HasNullSpaceProperty ℂ k τ`. -/
theorem hasModularNullSpaceProperty_complex_iff {k : ℕ} {τ : ι → H} :
    HasModularNullSpaceProperty ℂ k τ ↔ FiniteFrame.HasNullSpaceProperty ℂ k τ := by
  rw [hasModularNullSpaceProperty_iff, FiniteFrame.hasNullSpaceProperty_iff]
  refine forall_congr' fun M ↦ imp_congr_right fun _ ↦ ?_
  refine (complexCoeffEquiv ι).toEquiv.forall_congr fun d ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, LinearMap.mem_ker, synthesisMap_complexCoeffEquiv,
    map_ne_zero_iff _ (complexCoeffEquiv ι).injective, restrict_complexCoeffEquiv,
    l1Norm_complexCoeffEquiv]

/-- Over `A = ℂ`, `IsUniqueModularL1Solution ℂ τ h c` is equivalent to
`FiniteFrame.IsUniqueL1Solution ℂ τ h (complexCoeffEquiv ι c)`. -/
theorem isUniqueModularL1Solution_complex_iff {τ : ι → H} {h : H} {c : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)} :
    IsUniqueModularL1Solution ℂ τ h c ↔
      FiniteFrame.IsUniqueL1Solution ℂ τ h (complexCoeffEquiv ι c) := by
  rw [isUniqueModularL1Solution_iff, FiniteFrame.isUniqueL1Solution_iff,
    synthesisMap_complexCoeffEquiv]
  refine and_congr_right fun _ ↦ (complexCoeffEquiv ι).toEquiv.forall_congr fun d ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, synthesisMap_complexCoeffEquiv,
    (complexCoeffEquiv ι).injective.ne_iff, l1Norm_complexCoeffEquiv]

/-- Over `A = ℂ`, `IsUniqueModularL0Solution ℂ τ h c` is equivalent to
`FiniteFrame.IsUniqueL0Solution ℂ τ h (complexCoeffEquiv ι c)`. -/
theorem isUniqueModularL0Solution_complex_iff {τ : ι → H} {h : H} {c : C⋆ᵐᵒᵈ(ℂ, ι → ℂ)} :
    IsUniqueModularL0Solution ℂ τ h c ↔
      FiniteFrame.IsUniqueL0Solution ℂ τ h (complexCoeffEquiv ι c) := by
  rw [isUniqueModularL0Solution_iff, FiniteFrame.isUniqueL0Solution_iff,
    synthesisMap_complexCoeffEquiv]
  refine and_congr_right fun _ ↦ (complexCoeffEquiv ι).toEquiv.forall_congr fun d ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, synthesisMap_complexCoeffEquiv,
    (complexCoeffEquiv ι).injective.ne_iff, l0Count_complexCoeffEquiv]

end InnerProductSpaceBridge

end ComplexSparsityBridge

/-! ### Overcomplete Noncommutative Witness over `CStarMatrix (Fin 2) (Fin 2) ℂ` -/

section NoncommutativeMatrixWitness

/-- The Pauli swap matrix `[[0, 1], [1, 0]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliX : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)

/-- Definitional equation for `CStarModule.pauliX`. -/
theorem pauliX_def :
    pauliX = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1) := rfl
@[simp, grind =] theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then (0 : ℂ) else 1 := rfl

/-- The Pauli diagonal matrix `[[1, 0], [0, -1]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then 1 else -1) else 0)
/-- Definitional equation for `CStarModule.pauliZ`. -/
theorem pauliZ_def :
    pauliZ = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then 1 else -1) else 0) := rfl
@[simp, grind =] theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := rfl

/-- `pauliX` is self-adjoint in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem star_pauliX : star pauliX = pauliX := by
  ext i j; rw [CStarMatrix.star_apply]; fin_cases i <;> fin_cases j <;> simp
/-- `pauliZ` is self-adjoint in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem star_pauliZ : star pauliZ = pauliZ := by
  ext i j; rw [CStarMatrix.star_apply]; fin_cases i <;> fin_cases j <;> simp
/-- `pauliX` is unitary: `pauliX * star pauliX = 1`. -/
@[grind =] theorem pauliX_mul_star_pauliX : pauliX * star pauliX = 1 := by
  ext i j
  rw [star_pauliX, CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp
/-- `pauliZ` is unitary: `pauliZ * star pauliZ = 1`. -/
@[grind =] theorem pauliZ_mul_star_pauliZ : pauliZ * star pauliZ = 1 := by
  ext i j
  rw [star_pauliZ, CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Noncommutativity of `CStarMatrix (Fin 2) (Fin 2) ℂ`: `pauliX * pauliZ ≠ pauliZ * pauliX`. -/
theorem pauliX_mul_pauliZ_ne_pauliZ_mul_pauliX : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
  simp at h01; norm_num at h01

private lemma norm_one_cstarMatrix_finTwo : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hone_ne : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h; have h00 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [h]; rfl
    simp at h00
  have hsq : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ * ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ * 1 := by
    rw [← CStarRing.norm_self_mul_star, star_one, mul_one, mul_one]
  exact mul_left_cancel₀ (norm_pos_iff.mpr hone_ne).ne' hsq

private lemma norm_eq_one_of_mul_star_self {u : CStarMatrix (Fin 2) (Fin 2) ℂ}
    (hu : u * star u = 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star, hu, norm_one_cstarMatrix_finTwo, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp hsq

/-- Operator norm `‖pauliX‖ = 1` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem norm_pauliX : ‖pauliX‖ = 1 :=
  norm_eq_one_of_mul_star_self pauliX_mul_star_pauliX
/-- Operator norm `‖pauliZ‖ = 1` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem norm_pauliZ : ‖pauliZ‖ = 1 :=
  norm_eq_one_of_mul_star_self pauliZ_mul_star_pauliZ

/-- Overcomplete 17-element unit-inner-product modular frame on the Hilbert `M₂(ℂ)`-module
`C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 16 → CStarMatrix (Fin 2) (Fin 2) ℂ)`, consisting of the
16 canonical basis vectors together with the redundant 17th vector carrying `(1 / 4) • pauliX` at
`0`, `(1 / 4) • pauliZ` at `1`, and `(1 / 4) • 1` at the remaining 14 coordinates. -/
noncomputable def noncommRedundantFrame :
    Fin 16 ⊕ Unit →
      C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 16 → CStarMatrix (Fin 2) (Fin 2) ℂ)
  | Sum.inl i => stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) i
  | Sum.inr () =>
      (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (Fin 16 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm fun i ↦
        if i.1 = 0 then (1 / 4 : ℂ) • pauliX
        else if i.1 = 1 then (1 / 4 : ℂ) • pauliZ
        else (1 / 4 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)

/-- Definitional equation for `CStarModule.noncommRedundantFrame`. -/
theorem noncommRedundantFrame_def :
    noncommRedundantFrame = fun
      | Sum.inl i => stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) i
      | Sum.inr () =>
          (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
            (Fin 16 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm fun i ↦
            if i.1 = 0 then (1 / 4 : ℂ) • pauliX
            else if i.1 = 1 then (1 / 4 : ℂ) • pauliZ
            else (1 / 4 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := rfl
@[simp, grind =] theorem noncommRedundantFrame_inl (i : Fin 16) :
    noncommRedundantFrame (Sum.inl i) = stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) i := rfl
@[simp, grind =] theorem noncommRedundantFrame_inr_apply (i : Fin 16) :
    noncommRedundantFrame (Sum.inr ()) i =
      if i.1 = 0 then (1 / 4 : ℂ) • pauliX
      else if i.1 = 1 then (1 / 4 : ℂ) • pauliZ
      else (1 / 4 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma noncommRedundantFrame_inr_mul_star (i : Fin 16) :
    noncommRedundantFrame (Sum.inr ()) i * star (noncommRedundantFrame (Sum.inr ()) i) =
      (1 / 16 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [noncommRedundantFrame_inr_apply]; split_ifs
  · rw [star_smul, smul_mul_smul_comm, pauliX_mul_star_pauliX]; norm_num
  · rw [star_smul, smul_mul_smul_comm, pauliZ_mul_star_pauliZ]; norm_num
  · rw [star_smul, smul_mul_smul_comm, star_one, mul_one]; norm_num

private lemma norm_noncommRedundantFrame_inr_apply (i : Fin 16) :
    ‖noncommRedundantFrame (Sum.inr ()) i‖ = 1 / 4 := by
  rw [noncommRedundantFrame_inr_apply]; split_ifs
  · rw [norm_smul, norm_pauliX, mul_one, norm_div, norm_one, Complex.norm_ofNat]
  · rw [norm_smul, norm_pauliZ, mul_one, norm_div, norm_one, Complex.norm_ofNat]
  · rw [norm_smul, norm_one_cstarMatrix_finTwo, mul_one, norm_div, norm_one, Complex.norm_ofNat]

/-- The Gram inner products of `noncommRedundantFrame` do not commute in `M₂(ℂ)`:
`⟪τ (Sum.inr ()), τ (Sum.inl 0)⟫ * ⟪τ (Sum.inr ()), τ (Sum.inl 1)⟫` is distinct from the product in
the reverse order. -/
theorem inner_noncommRedundantFrame_mul_ne_comm :
    ⟪noncommRedundantFrame (Sum.inr ()),
        noncommRedundantFrame (Sum.inl 0)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) *
      ⟪noncommRedundantFrame (Sum.inr ()),
        noncommRedundantFrame (Sum.inl 1)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ≠
    ⟪noncommRedundantFrame (Sum.inr ()),
        noncommRedundantFrame (Sum.inl 1)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) *
      ⟪noncommRedundantFrame (Sum.inr ()),
        noncommRedundantFrame (Sum.inl 0)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have h0 : ⟪noncommRedundantFrame (Sum.inr ()),
      noncommRedundantFrame (Sum.inl 0)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      (1 / 4 : ℂ) • pauliX := by
    rw [← star_inner, noncommRedundantFrame_inl, inner_stdBasis_left,
      noncommRedundantFrame_inr_apply]; simp [star_smul, star_pauliX]
  have h1 : ⟪noncommRedundantFrame (Sum.inr ()),
      noncommRedundantFrame (Sum.inl 1)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      (1 / 4 : ℂ) • pauliZ := by
    rw [← star_inner, noncommRedundantFrame_inl, inner_stdBasis_left,
      noncommRedundantFrame_inr_apply]; simp [star_smul, star_pauliZ]
  rw [h0, h1, smul_mul_smul_comm, smul_mul_smul_comm]; intro heq
  apply pauliX_mul_pauliZ_ne_pauliZ_mul_pauliX
  simpa [smul_smul] using congrArg ((16 : ℂ) • ·) heq

/-- Every element of `noncommRedundantFrame` has unit `M₂(ℂ)`-valued inner product. -/
theorem hasUnitInnerProduct_noncommRedundantFrame :
    HasUnitInnerProduct (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame := by
  rw [hasUnitInnerProduct_iff]
  rintro (i | ⟨⟩)
  · rw [noncommRedundantFrame_inl, inner_stdBasis_left, stdBasis_apply_self]
  · rw [pi_inner_apply_eq_sum_mul_star,
      Finset.sum_congr rfl fun i _ ↦ noncommRedundantFrame_inr_mul_star i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h16 : ((16 : ℕ) : ℂ) * (1 / 16 : ℂ) = 1 := by norm_num
    rw [h16, one_smul]

/-- `noncommRedundantFrame` satisfies Frank--Larson modular frame bounds `(1, 2)` over
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem hasModularFrameBounds_noncommRedundantFrame :
    HasModularFrameBounds (CStarMatrix (Fin 2) (Fin 2) ℂ) 1 2 noncommRedundantFrame := by
  rw [hasModularFrameBounds_iff]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
  have hbasis : ∑ i : Fin 16,
      ⟪noncommRedundantFrame (Sum.inl i), x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) *
        ⟪x, noncommRedundantFrame (Sum.inl i)⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
      ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [pi_inner_apply_eq_sum_mul_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [noncommRedundantFrame_inl,
      ← star_inner (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) i) x, inner_stdBasis_left]
  rw [hbasis]
  set v := noncommRedundantFrame (Sum.inr ())
  have hv_norm : ‖v‖ = 1 := hasUnitInnerProduct_noncommRedundantFrame.norm_eq_one (Sum.inr ())
  have hterm_nonneg :
      (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
        ⟪v, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * ⟪x, v⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [← star_inner v x]; exact mul_star_self_nonneg _
  have hterm_le :
      ⟪v, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * ⟪x, v⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
        ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    have hcs :=
      inner_mul_inner_swap_le (A := CStarMatrix (Fin 2) (Fin 2) ℂ) (x := v) (y := x)
    rw [hv_norm, one_pow] at hcs
    erw [one_smul] at hcs
    exact hcs
  refine ⟨by rw [one_smul]; exact le_add_of_nonneg_right hterm_nonneg, ?_⟩
  have htwo :
      (2 : ℝ) • ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) =
        ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) + ⟪x, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo]
  exact add_le_add_right hterm_le _

/-- `noncommRedundantFrame` is a unit-inner-product Frank--Larson modular frame over
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnitInnerProductFrame_noncommRedundantFrame :
    IsUnitInnerProductFrame (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame :=
  ⟨hasModularFrameBounds_noncommRedundantFrame.isModularFrame,
    hasUnitInnerProduct_noncommRedundantFrame⟩

/-- `noncommRedundantFrame` is genuinely overcomplete: the kernel of its modular synthesis morphism
is nontrivial. -/
theorem ker_modularSynthesisLinearMap_noncommRedundantFrame_ne_bot :
    LinearMap.ker
      (modularSynthesisLinearMap (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame) ≠ ⊥ := by
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ
  intro hbot
  set v := noncommRedundantFrame (Sum.inr ())
  set w : C⋆ᵐᵒᵈ(A, Fin 16 ⊕ Unit → A) :=
    (WithCStarModule.equiv A (Fin 16 ⊕ Unit → A)).symm fun j ↦
      match j with | Sum.inl i => v i | Sum.inr () => -1
  have hw_ker : w ∈ LinearMap.ker (modularSynthesisLinearMap A noncommRedundantFrame) := by
    rw [LinearMap.mem_ker, modularSynthesisLinearMap_apply, Fintype.sum_sum_type,
      Finset.univ_unique (α := Unit), Finset.sum_singleton]
    have hsum : ∑ i : Fin 16, w (Sum.inl i) • noncommRedundantFrame (Sum.inl i) = v := by
      simp only [w, WithCStarModule.equiv_symm_pi_apply, noncommRedundantFrame_inl]
      exact sum_smul_stdBasis v
    have hlast : w (Sum.inr ()) • noncommRedundantFrame (Sum.inr ()) = -v := by
      change (-1 : A) • v = -v; rw [neg_smul, one_op_smul]
    rw [hsum, hlast, add_neg_cancel]
  have hw0 : w = 0 := (Submodule.mem_bot A).mp (hbot ▸ hw_ker)
  have hm1 : (-1 : A) = 0 := by change w (Sum.inr ()) = 0; rw [hw0]; rfl
  have h00 : (-1 : A) 0 0 = 0 := by rw [hm1]; rfl
  rw [CStarMatrix.neg_apply, CStarMatrix.one_apply_eq] at h00
  norm_num at h00

/-- The off-diagonal mutual coherence of `noncommRedundantFrame` over
`CStarMatrix (Fin 2) (Fin 2) ℂ` equals `1 / 4`, yielding sparsity threshold
`(1 / 2) * (1 + 1 / (1 / 4)) = 5 / 2`. -/
theorem mutualCoherence_noncommRedundantFrame :
    mutualCoherence (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [mutualCoherence_le_iff noncommRedundantFrame (by norm_num)]
    rintro (i₁ | ⟨⟩) (i₂ | ⟨⟩) hne
    · rw [noncommRedundantFrame_inl, noncommRedundantFrame_inl, inner_stdBasis_left,
        stdBasis_apply_of_ne fun h ↦ hne (congrArg Sum.inl h), norm_zero]
      norm_num
    · rw [noncommRedundantFrame_inl, inner_stdBasis_left, norm_noncommRedundantFrame_inr_apply]
    · rw [norm_inner_symm, noncommRedundantFrame_inl, inner_stdBasis_left,
        norm_noncommRedundantFrame_inr_apply]
    · exact absurd rfl hne
  · have hle := norm_inner_le_mutualCoherence (A := CStarMatrix (Fin 2) (Fin 2) ℂ)
      noncommRedundantFrame (Sum.inl_ne_inr : (Sum.inl 0 : Fin 16 ⊕ Unit) ≠ Sum.inr ())
    rwa [noncommRedundantFrame_inl, inner_stdBasis_left,
      norm_noncommRedundantFrame_inr_apply] at hle

/-- Explicit 2-sparse coefficient vector over `CStarMatrix (Fin 2) (Fin 2) ℂ` with noncommuting
matrix entries `pauliX` at `Sum.inl 0` and `pauliZ` at `Sum.inl 1` and `0` elsewhere. -/
noncomputable def noncommTwoSparseCoeff :
    C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 16 ⊕ Unit → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
    (Fin 16 ⊕ Unit → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm fun
    | Sum.inl i => if i.1 = 0 then pauliX else if i.1 = 1 then pauliZ else 0
    | Sum.inr () => 0

/-- Definitional equation for `CStarModule.noncommTwoSparseCoeff`. -/
theorem noncommTwoSparseCoeff_def :
    noncommTwoSparseCoeff =
      (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (Fin 16 ⊕ Unit → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm fun
        | Sum.inl i => if i.1 = 0 then pauliX else if i.1 = 1 then pauliZ else 0
        | Sum.inr () => 0 := rfl
@[simp, grind =] theorem noncommTwoSparseCoeff_inl (i : Fin 16) :
    noncommTwoSparseCoeff (Sum.inl i) =
      if i.1 = 0 then pauliX else if i.1 = 1 then pauliZ else 0 := rfl
@[simp, grind =] theorem noncommTwoSparseCoeff_inr : noncommTwoSparseCoeff (Sum.inr ()) = 0 := rfl

/-- The two nonzero matrix coefficients of `noncommTwoSparseCoeff` do not commute. -/
theorem noncommTwoSparseCoeff_mul_ne_comm :
    noncommTwoSparseCoeff (Sum.inl 0) * noncommTwoSparseCoeff (Sum.inl 1) ≠
      noncommTwoSparseCoeff (Sum.inl 1) * noncommTwoSparseCoeff (Sum.inl 0) := by
  simpa using pauliX_mul_pauliZ_ne_pauliZ_mul_pauliX

/-- `noncommTwoSparseCoeff` has support size `l0Count noncommTwoSparseCoeff = 2`. -/
theorem l0Count_noncommTwoSparseCoeff : l0Count noncommTwoSparseCoeff = 2 := by
  classical
  have hX0 : pauliX ≠ 0 := fun h ↦ by
    have h01 : pauliX 0 1 = 0 := by rw [h]; rfl
    simp at h01
  have hZ0 : pauliZ ≠ 0 := fun h ↦ by
    have h00 : pauliZ 0 0 = 0 := by rw [h]; rfl
    simp at h00
  rw [l0Count_eq_card_filter]
  have hfilt : (Finset.univ.filter fun j : Fin 16 ⊕ Unit ↦
      (⇑noncommTwoSparseCoeff : Fin 16 ⊕ Unit → CStarMatrix (Fin 2) (Fin 2) ℂ) j ≠ 0) =
      {Sum.inl 0, Sum.inl 1} := by
    ext (i | ⟨⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sum.inl.injEq]
      change (if i.1 = 0 then pauliX else if i.1 = 1 then pauliZ else 0) ≠ 0 ↔ i = 0 ∨ i = 1
      rcases eq_or_ne i 0 with rfl | hi0; · simp [hX0]
      have hi0v : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
      rcases eq_or_ne i 1 with rfl | hi1; · simp [hZ0]
      have hi1v : i.1 ≠ 1 := Fin.val_ne_of_ne hi1
      simp [hi0, hi1, hi0v, hi1v]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, iff_false, not_not]; rfl
  rw [hfilt, Finset.card_pair (by decide)]

/-- Non-degenerate noncommutative sparse recovery witness: `noncommTwoSparseCoeff` has two
noncommuting nonzero `M₂(ℂ)` entries (`l0Count = 2`), strictly satisfies the positive mutual
coherence bound `2 < (1 / 2) * (1 + 1 / (1 / 4)) = 5 / 2` for `noncommRedundantFrame`, and is
simultaneously the unique modular `ℓ₁` solution and the unique modular `ℓ₀` solution for its
synthesized vector. -/
theorem unique_modular_l1_l0_noncommTwoSparseCoeff :
    noncommTwoSparseCoeff (Sum.inl 0) * noncommTwoSparseCoeff (Sum.inl 1) ≠
        noncommTwoSparseCoeff (Sum.inl 1) * noncommTwoSparseCoeff (Sum.inl 0) ∧
      l0Count noncommTwoSparseCoeff = 2 ∧
      0 < mutualCoherence (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame ∧
      (l0Count noncommTwoSparseCoeff : ℝ) <
        (1 / 2 : ℝ) *
          (1 + 1 / mutualCoherence (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame) ∧
      IsUniqueModularL1Solution (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame
        (modularSynthesisLinearMap (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame
          noncommTwoSparseCoeff)
        noncommTwoSparseCoeff ∧
      IsUniqueModularL0Solution (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame
        (modularSynthesisLinearMap (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame
          noncommTwoSparseCoeff)
        noncommTwoSparseCoeff := by
  have hμ : 0 < mutualCoherence (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame := by
    rw [mutualCoherence_noncommRedundantFrame]; norm_num
  have hbound : (l0Count noncommTwoSparseCoeff : ℝ) <
      (1 / 2 : ℝ) *
        (1 + 1 / mutualCoherence (CStarMatrix (Fin 2) (Fin 2) ℂ) noncommRedundantFrame) := by
    rw [l0Count_noncommTwoSparseCoeff, mutualCoherence_noncommRedundantFrame]; norm_num
  have hrec :=
    (isUnitInnerProductFrame_noncommRedundantFrame.exists_synthesis_and_unique_l1_l0_of_coherence
      hμ rfl hbound).2
  exact ⟨noncommTwoSparseCoeff_mul_ne_comm, l0Count_noncommTwoSparseCoeff, hμ, hbound, hrec⟩

end NoncommutativeMatrixWitness

end Papers.arxiv_2409_09060.CStarModule
