module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v3), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09287.ShadowCodes
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Binary Shadow Code Dimension, Minimum-Distance Bounds, and Degree-2 Specialization

This module formalizes Theorem 3(c)–(d)
and Subsection 3.2 (shadow codes of degree 2) of Amir Tasbihi and Frank R. Kschischang,
*"On Binary Shadow Codes"* (`arXiv:2408.09287v3`).

## Main declarations

1. **Theorem 3(c)–(d)**:
   - `two_mul_zeroEntries_le_affineHypersurfaceCard`: Eq. (7) and line 358 ($2 |Z_v| \le
     |\mathcal{V}_q(y^2 - A(x))|$).
   - `thm_shadow_code_dim`: part (c), proving $\dim_{\mathbb{F}_2} C(\mathcal{E}, \mathcal{B}) =
     |\mathcal{B}|$ whenever $\Delta(\mathcal{E}, \mathcal{B}) > 0$.
   - `thm_shadow_code_weight_ge`, `thm_shadow_code_minDist_ge`, and
     `thm_shadow_code_minDist_ge_of_delta_pos`: part (d), proving $\mathrm{wt}(v) \ge
     \Delta(\mathcal{E}, \mathcal{B})$ for every nonzero codeword $v$ and
     $\mathrm{d}_{\min}(C(\mathcal{E}, \mathcal{B})) \ge \Delta(\mathcal{E}, \mathcal{B})$ whenever
     $C(\mathcal{E}, \mathcal{B}) \ne \{0\}$ (guarding the `sInf ∅ = 0` totalization on a
     single-codeword code).
2. **Subsection 3.2 (Shadow codes of degree 2, Eqs. (12)–(13))**:
   - `isBasicPolynomialSet_univ_of_degree_two`, `degreeTwo_shadowDelta_eq`,
     `degreeTwo_card_le_ceil_of_shadowDelta_pos`, `degreeTwo_shadow_properties`, and concrete
     non-vacuity witness `nonvacuity_degreeTwo_zmod11` over $\mathbb{F}_{11}$.

## Source correspondence
- Subsection 3.1, Theorem 3(c)–(d) (`main.tex` lines 310–367) and Subsection 3.2 (`main.tex`
  lines 369–390), `arXiv:2408.09287v3`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09287

/-! ### 1. Proof of Theorem 3(c) and 3(d) (`thm:shadow code properties`, `thm:dmin`) -/

private lemma exists_subset_shadowEval_eq_of_mem_binaryShadowCode {F : Type*} [Field F] [Finite F]
    {ℰ : Finset F} {ℬ : Finset F[X]}
    (hsub : (ℬ : Set F[X]) ⊆ nonVanishingSubmonoid ℰ) {v : ℰ → ZMod 2}
    (hv : v ∈ binaryShadowCode ℰ ℬ) :
    ∃ S ⊆ ℬ, (v ≠ 0 → S.Nonempty) ∧ v = shadowEval ℰ (∏ P ∈ S, P) := by
  classical
  have hmem : v ∈ binaryShadowCodeSet ℰ ℬ := (thm_shadow_code_eq_span hsub).1.symm ▸ hv
  rw [binaryShadowCodeSet_def] at hmem
  obtain ⟨Q, hQ, rfl⟩ := hmem
  obtain ⟨n, rfl⟩ := (mem_generatedSubmonoid_iff ℬ Q).mp hQ
  set S := ℬ.filter fun P ↦ (n P : ZMod 2) = 1
  have hS_sub : S ⊆ ℬ := filter_subset _ _
  have heq : shadowEval ℰ (∏ P ∈ ℬ, P ^ n P) = shadowEval ℰ (∏ P ∈ S, P) := by
    rw [shadowEval_prod ℬ _ (fun P hP ↦ (nonVanishingSubmonoid ℰ).pow_mem (hsub hP) _),
      shadowEval_prod S _ (fun P hP ↦ hsub (hS_sub hP)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [shadowEval_pow (hsub hP)]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (n P : ZMod 2) with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨S, hS_sub, fun hv0 ↦ ?_, heq⟩
  by_contra hsemp
  rw [not_nonempty_iff_eq_empty] at hsemp
  rw [heq, hsemp, prod_empty, shadowEval_one] at hv0
  exact hv0 rfl

/-- **Equation (7) & line 358**: If $A \in \mathcal{N}_{\mathcal{E}}$ evaluates to a square on the
subset $Z_v = \{\eta \in \mathcal{E} : \lg(A(\eta)) = 0\}$, then $Q(x, y) = y^2 - A(x)$ has at
least $2 |Z_v|$ zeros in $F^2$. -/
theorem two_mul_zeroEntries_le_affineHypersurfaceCard {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} {A : F[X]}
    (hA : A ∈ nonVanishingSubmonoid ℰ) :
    2 * (ℰ.filter fun η ↦ lgVal (A.eval η) = 0).card ≤
      MvPolynomial.affineHypersurfaceCard F (kummerBivariate 2 A) := by
  classical
  set Z := ℰ.filter fun η ↦ lgVal (A.eval η) = 0
  have hsq : ∀ η ∈ Z, ∃ β : F, β ≠ 0 ∧ β ^ 2 = A.eval η := fun η hη ↦ by
    obtain ⟨hηℰ, hlg0⟩ := mem_filter.mp hη
    obtain ⟨β, hβ⟩ := lgVal_eq_zero_iff.mp hlg0
    have hβ0 : β ≠ 0 := fun h0 ↦ (mem_nonVanishingSubmonoid_iff.mp hA) η hηℰ
      (by rw [hβ, h0, mul_zero])
    exact ⟨β, hβ0, by rw [sq, ← hβ]⟩
  choose β hβ_ne hβ_sq using hsq
  let f : Z × Bool → Fin 2 → F := fun p ↦
    ![p.1.1, if p.2 then β p.1.1 p.1.2 else -β p.1.1 p.1.2]
  have hf_mem : ∀ p : Z × Bool,
      f p ∈ MvPolynomial.affineHypersurfaceZeroFinset F (kummerBivariate 2 A) := fun p ↦ by
    rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff, eval_kummerBivariate]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    cases p.2 <;> simp [hβ_sq p.1.1 p.1.2, sub_self]
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨η₁, hη₁⟩, b₁⟩ ⟨⟨η₂, hη₂⟩, b₂⟩ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    subst h0
    refine Prod.ext rfl ?_
    by_contra hne
    have h20 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have hneg_ne : β η₁ hη₁ ≠ -β η₁ hη₁ := fun h ↦
      hβ_ne η₁ hη₁ (mul_left_cancel₀ h20 (by linear_combination h))
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hneg_ne h1.symm
    · exact hneg_ne h1
    · exact hne rfl
  rw [MvPolynomial.affineHypersurfaceCard_eq_card_zeroFinset,
    ← Fintype.card_coe (MvPolynomial.affineHypersurfaceZeroFinset F (kummerBivariate 2 A)),
    show 2 * Z.card = Fintype.card (Z × Bool) by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]]
  exact Fintype.card_le_of_injective (fun p ↦ ⟨f p, hf_mem p⟩)
    (fun p₁ p₂ h ↦ hf_inj (congrArg Subtype.val h))

private lemma basic_subset_prod_cases {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} {ℬ : Finset F[X]} (hℰ : ℰ.Nonempty)
    (hℬ : IsBasicPolynomialSet ℰ ℬ) {S : Finset F[X]} (hS_sub : S ⊆ ℬ) (hS_ne : S.Nonempty) :
    (∃ α : F, α ≠ 0 ∧ ¬ IsSquare α ∧ ∏ P ∈ S, P = C α) ∨
      ∃ (SPos : Finset F[X]) (γ : F), SPos.Nonempty ∧ SPos ⊆ ℬ ∧ γ ≠ 0 ∧
        (∀ P ∈ SPos, P.Monic ∧ Irreducible P) ∧
        ∏ P ∈ S, P = C γ * ∏ P ∈ SPos, P ∧
        ∑ P ∈ SPos, P.natDegree ≤ basicTotalDegree ℬ := by
  classical
  have hℬ_ne0 : ∀ P ∈ ℬ, P ≠ 0 := fun P hP h0 ↦ by
    obtain ⟨β, hβ⟩ := hℰ
    exact (mem_nonVanishingSubmonoid_iff.mp (hℬ.sub_nonVanishing hP)) β hβ (by simp [h0])
  set SPos := S.filter fun P ↦ 0 < P.natDegree
  set S₀ := S.filter fun P ↦ P.natDegree = 0
  have hpart : ∏ P ∈ S, P = (∏ P ∈ S₀, P) * (∏ P ∈ SPos, P) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun P ↦ P.natDegree = 0)]
    congr 2; ext P; simp only [SPos, mem_filter, Nat.pos_iff_ne_zero]
  have hS₀_const : ∃ γ : F, γ ≠ 0 ∧ (S₀.Nonempty → ¬ IsSquare γ) ∧ ∏ P ∈ S₀, P = C γ := by
    rcases S₀.eq_empty_or_nonempty with hemp | ⟨P₀, hP₀⟩
    · exact ⟨1, one_ne_zero, fun h ↦ False.elim (by simp [hemp] at h), by simp [hemp]⟩
    · have hS₀_eq : S₀ = {P₀} := by
        ext P; simp only [mem_singleton]
        refine ⟨fun hP ↦ hℬ.unique_deg_zero P (hS_sub (mem_filter.mp hP).1)
          P₀ (hS_sub (mem_filter.mp hP₀).1) (mem_filter.mp hP).2 (mem_filter.mp hP₀).2,
          fun h ↦ h ▸ hP₀⟩
      obtain ⟨α, hα_prim, hP₀_eq⟩ :=
        hℬ.deg_zero_primitive P₀ (hS_sub (mem_filter.mp hP₀).1) (mem_filter.mp hP₀).2
      exact ⟨α, hα_prim.ne_zero, fun _ ↦ hα_prim.not_isSquare hchar,
        by rw [hS₀_eq, prod_singleton, hP₀_eq]⟩
  obtain ⟨γ, hγ0, hγns, hS₀_prod⟩ := hS₀_const
  rcases SPos.eq_empty_or_nonempty with hSPos_emp | hSPos_ne
  · left
    have hS₀_ne : S₀.Nonempty := by
      obtain ⟨P, hP⟩ := hS_ne
      by_cases hdeg : P.natDegree = 0
      · exact ⟨P, mem_filter.mpr ⟨hP, hdeg⟩⟩
      · have hmem : P ∈ SPos := mem_filter.mpr ⟨hP, Nat.pos_of_ne_zero hdeg⟩
        simp [hSPos_emp] at hmem
    exact ⟨γ, hγ0, hγns hS₀_ne, by rw [hpart, hSPos_emp, prod_empty, mul_one, hS₀_prod]⟩
  · right
    have hSPos_sub : SPos ⊆ ℬ := (filter_subset _ S).trans hS_sub
    refine ⟨SPos, γ, hSPos_ne, hSPos_sub, hγ0,
      fun P hP ↦ hℬ.monic_irreducible_of_pos P (hSPos_sub hP) (mem_filter.mp hP).2,
      by rw [hpart, hS₀_prod], ?_⟩
    rw [basicTotalDegree_eq_sum hℬ_ne0]
    exact Finset.sum_le_sum_of_subset hSPos_sub

/-- **Theorem 3(d), codeword weight form (`thm:shadow code properties`)**:
For any finite field $F$ of odd characteristic, any nonempty evaluation set
$\mathcal{E} \subseteq F$, and any basic polynomial set $\mathcal{B}$, every nonzero codeword
$v \in C(\mathcal{E}, \mathcal{B})$ has $\mathrm{wt}(v) \ge \Delta(\mathcal{E}, \mathcal{B})$. -/
theorem thm_shadow_code_weight_ge {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} (hℰ : ℰ.Nonempty) {ℬ : Finset F[X]}
    (hℬ : IsBasicPolynomialSet ℰ ℬ) {v : ℰ → ZMod 2}
    (hv : v ∈ binaryShadowCode ℰ ℬ) (hv0 : v ≠ 0) :
    shadowDelta ℰ ℬ ≤ (hammingNorm v : ℝ) := by
  classical
  obtain ⟨S, hS_sub, hS_ne, rfl⟩ :=
    exists_subset_shadowEval_eq_of_mem_binaryShadowCode hℬ.sub_nonVanishing hv
  set A := ∏ P ∈ S, P
  have hA_mem : A ∈ nonVanishingSubmonoid ℰ :=
    (nonVanishingSubmonoid ℰ).prod_mem fun P hP ↦ hℬ.sub_nonVanishing (hS_sub hP)
  set Z := ℰ.filter fun η ↦ lgVal (A.eval η) = 0
  have hwt_add : hammingNorm (shadowEval ℰ A) + Z.card = ℰ.card := by
    have hZ_card : Z.card = (Finset.univ.filter fun β : ℰ ↦ shadowEval ℰ A β = 0).card := by
      refine Finset.card_bij (fun η hη ↦ ⟨η, (mem_filter.mp hη).1⟩)
        (fun η hη ↦ mem_filter.mpr ⟨mem_univ _,
          by simpa [shadowEval_apply] using (mem_filter.mp hη).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun β hβ ↦ ⟨β.1, mem_filter.mpr ⟨β.2,
          by simpa [shadowEval_apply] using (mem_filter.mp hβ).2⟩, rfl⟩)
    rw [hZ_card, add_comm]
    simpa [hammingNorm, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ℰ))
        (p := fun β : ℰ ↦ shadowEval ℰ A β = 0)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
  rcases basic_subset_prod_cases hchar hℰ hℬ hS_sub (hS_ne hv0) with
    ⟨α, _, hαns, hA_eq⟩ | ⟨SPos, γ, hSPos_ne, _, hγ0, hSPos_mi, hA_eq, hdeg_le⟩
  · have hZ_emp : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro η hη
      have hlg := (mem_filter.mp hη).2
      dsimp only [A] at hlg
      rw [hA_eq, eval_C, lgVal_eq_zero_iff] at hlg
      exact hαns hlg
    rw [hZ_emp, card_empty, add_zero] at hwt_add
    rw [hwt_add, shadowDelta_def]
    have hd_nonneg : (0 : ℝ) ≤ (basicTotalDegree ℬ : ℝ) := Nat.cast_nonneg _
    have hsq : Real.sqrt (Fintype.card F) * Real.sqrt (Fintype.card F) = (Fintype.card F : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith
  · have h2Z := two_mul_zeroEntries_le_affineHypersurfaceCard hchar hA_mem
    have hcor := (abs_le.mp (cor_number_of_zeros hSPos_ne
      (fun P hP ↦ (hSPos_mi P hP).1) (fun P hP ↦ (hSPos_mi P hP).2)
      (fun _ _ _ _ h ↦ h) hγ0)).2
    have hA_def : A = C γ * ∏ P ∈ SPos, P := hA_eq
    rw [← hA_def] at hcor
    have h2Z_real : 2 * (Z.card : ℝ) ≤
        (MvPolynomial.affineHypersurfaceCard F (kummerBivariate 2 A) : ℝ) := by
      exact_mod_cast h2Z
    have hdeg_real : ((∑ P ∈ SPos, P.natDegree : ℕ) : ℝ) ≤ (basicTotalDegree ℬ : ℝ) := by
      exact_mod_cast hdeg_le
    have hwt_real : (hammingNorm (shadowEval ℰ A) : ℝ) = (ℰ.card : ℝ) - (Z.card : ℝ) := by
      have : (hammingNorm (shadowEval ℰ A) : ℝ) + (Z.card : ℝ) = (ℰ.card : ℝ) := by
        exact_mod_cast hwt_add
      linarith
    rw [hwt_real, shadowDelta_def]
    nlinarith

/-- **Theorem 3(c) (`thm:shadow code properties`)**: For any finite field $F$ of odd
characteristic, if $\Delta(\mathcal{E}, \mathcal{B}) > 0$, then the vectors
$\{\Lambda_{\mathcal{E}}(P)\}_{P \in \mathcal{B}}$ are linearly independent over $\mathbb{F}_2$ and
$\dim_{\mathbb{F}_2} C(\mathcal{E}, \mathcal{B}) = |\mathcal{B}|$. -/
theorem thm_shadow_code_dim {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} {ℬ : Finset F[X]}
    (hℬ : IsBasicPolynomialSet ℰ ℬ) (hΔ : 0 < shadowDelta ℰ ℬ) :
    Module.finrank (ZMod 2) (binaryShadowCode ℰ ℬ) = ℬ.card := by
  classical
  have hℰ : ℰ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [shadowDelta_def] at hΔ
    simp only [card_empty, Nat.cast_zero, zero_sub] at hΔ
    have hd_nonneg : (0 : ℝ) ≤ (basicTotalDegree ℬ : ℝ) := Nat.cast_nonneg _
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
    have hsq : Real.sqrt (Fintype.card F) * Real.sqrt (Fintype.card F) = (Fintype.card F : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith
  have hno_dep : ∀ S ⊆ ℬ, S.Nonempty → shadowEval ℰ (∏ P ∈ S, P) ≠ 0 := by
    intro S hS_sub hS_ne h0
    set A := ∏ P ∈ S, P
    have hA_mem : A ∈ nonVanishingSubmonoid ℰ :=
      (nonVanishingSubmonoid ℰ).prod_mem fun P hP ↦ hℬ.sub_nonVanishing (hS_sub hP)
    have hZ_eq : (ℰ.filter fun η ↦ lgVal (A.eval η) = 0) = ℰ := by
      ext η
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hη
      simpa [shadowEval_apply] using congrFun h0 ⟨η, hη⟩
    rcases basic_subset_prod_cases hchar hℰ hℬ hS_sub hS_ne with
      ⟨α, _, hαns, hA_eq⟩ | ⟨SPos, γ, hSPos_ne, _, hγ0, hSPos_mi, hA_eq, hdeg_le⟩
    · obtain ⟨η, hη⟩ := hℰ
      have hlg0 : lgVal (A.eval η) = 0 := by simpa [shadowEval_apply] using congrFun h0 ⟨η, hη⟩
      dsimp only [A] at hlg0
      rw [hA_eq, eval_C, lgVal_eq_zero_iff] at hlg0
      exact hαns hlg0
    · have h2Z := two_mul_zeroEntries_le_affineHypersurfaceCard hchar hA_mem
      rw [hZ_eq] at h2Z
      have hcor := (abs_le.mp (cor_number_of_zeros hSPos_ne
        (fun P hP ↦ (hSPos_mi P hP).1) (fun P hP ↦ (hSPos_mi P hP).2)
        (fun _ _ _ _ h ↦ h) hγ0)).2
      have hA_def : A = C γ * ∏ P ∈ SPos, P := hA_eq
      rw [← hA_def] at hcor
      have h2Z_real : 2 * (ℰ.card : ℝ) ≤
          (MvPolynomial.affineHypersurfaceCard F (kummerBivariate 2 A) : ℝ) := by
        exact_mod_cast h2Z
      have hdeg_real : ((∑ P ∈ SPos, P.natDegree : ℕ) : ℝ) ≤ (basicTotalDegree ℬ : ℝ) := by
        exact_mod_cast hdeg_le
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      rw [shadowDelta_def] at hΔ
      nlinarith
  have hli : LinearIndependent (ZMod 2) (fun P : ℬ ↦ shadowEval ℰ P.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨P₀, hP₀⟩ := hne
    set S := ℬ.attach.filter (fun P ↦ g P = 1)
    have hS_ne : (S.image Subtype.val).Nonempty := by
      refine Finset.Nonempty.image ⟨P₀, mem_filter.mpr ⟨mem_attach _ _, ?_⟩⟩ _
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g P₀) with h0 | h1
      · exact False.elim (hP₀ h0)
      · exact h1
    have hS_sub : S.image Subtype.val ⊆ ℬ := by
      intro P hP
      obtain ⟨Q, _, rfl⟩ := mem_image.mp hP
      exact Q.2
    have hprod_eval : shadowEval ℰ (∏ P ∈ S.image Subtype.val, P) = 0 := by
      rw [shadowEval_prod _ _ (fun P hP ↦ hℬ.sub_nonVanishing (hS_sub hP)),
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), ← hg, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g P) with hg0 | hg1
      · simp [hg0]
      · simp [hg1]
    exact hno_dep (S.image Subtype.val) hS_sub hS_ne hprod_eval
  have hspan_eq : binaryShadowCode ℰ ℬ =
      Submodule.span (ZMod 2) (Set.range fun P : ℬ ↦ shadowEval ℰ P.1) := by
    rw [binaryShadowCode_def]; congr 1; ext w; simp
  rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Theorem 3(d), minimum Hamming distance form (`thm:shadow code properties`)**: When
$C(\mathcal{E}, \mathcal{B})$ contains a nonzero codeword (in particular
whenever $\Delta(\mathcal{E}, \mathcal{B}) > 0$ and $\mathcal{B} \ne \emptyset$),
$\mathrm{d}_{\min}(C(\mathcal{E}, \mathcal{B})) \ge \Delta(\mathcal{E}, \mathcal{B})$. -/
theorem thm_shadow_code_minDist_ge {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} (hℰ : ℰ.Nonempty) {ℬ : Finset F[X]}
    (hℬ : IsBasicPolynomialSet ℰ ℬ) (hne : binaryShadowCode ℰ ℬ ≠ ⊥) :
    shadowDelta ℰ ℬ ≤
      (Set.hammingMinDist (binaryShadowCode ℰ ℬ : Set (ℰ → ZMod 2)) : ℝ) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    Nat.sInf_mem (s := {d | ∃ x ∈ (binaryShadowCode ℰ ℬ : Set (ℰ → ZMod 2)),
      ∃ y ∈ (binaryShadowCode ℰ ℬ : Set (ℰ → ZMod 2)), x ≠ y ∧ hammingDist x y = d})
      ⟨hammingDist 0 v, 0, (binaryShadowCode ℰ ℬ).zero_mem, v, hv, hv0.symm, rfl⟩
  have hd_sub : hammingDist x y = hammingNorm (x - y) := by
    simp only [hammingDist, hammingNorm]
    refine congrArg Finset.card (Finset.filter_congr fun β _ ↦ ?_)
    rw [Pi.sub_apply, sub_ne_zero]
  rw [Set.hammingMinDist_def, ← hdist, hd_sub]
  exact thm_shadow_code_weight_ge hchar hℰ hℬ (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hxy)

/-- Corollary of Theorem 3(c)–(d): if $\Delta(\mathcal{E}, \mathcal{B}) > 0$ and
$\mathcal{B} \ne \emptyset$, then $C(\mathcal{E}, \mathcal{B})$ is nontrivial of dimension
$|\mathcal{B}|$ and $\mathrm{d}_{\min}(C(\mathcal{E}, \mathcal{B})) \ge
\Delta(\mathcal{E}, \mathcal{B})$. -/
theorem thm_shadow_code_minDist_ge_of_delta_pos {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} {ℬ : Finset F[X]}
    (hℬ : IsBasicPolynomialSet ℰ ℬ) (hℬ_ne : ℬ.Nonempty) (hΔ : 0 < shadowDelta ℰ ℬ) :
    Module.finrank (ZMod 2) (binaryShadowCode ℰ ℬ) = ℬ.card ∧
      shadowDelta ℰ ℬ ≤
        (Set.hammingMinDist (binaryShadowCode ℰ ℬ : Set (ℰ → ZMod 2)) : ℝ) := by
  have hℰ : ℰ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [shadowDelta_def] at hΔ
    simp only [card_empty, Nat.cast_zero, zero_sub] at hΔ
    have hd_nonneg : (0 : ℝ) ≤ (basicTotalDegree ℬ : ℝ) := Nat.cast_nonneg _
    have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
    have hsq : Real.sqrt (Fintype.card F) * Real.sqrt (Fintype.card F) = (Fintype.card F : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith [Real.sqrt_nonneg (Fintype.card F)]
  have hdim := thm_shadow_code_dim hchar hℬ hΔ
  have hne : binaryShadowCode ℰ ℬ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    exact hℬ_ne.card_pos.ne hdim
  exact ⟨hdim, thm_shadow_code_minDist_ge hchar hℰ hℬ hne⟩

/-! ### 2. Subsection 3.2: Shadow Codes of Degree 2 (Equations (12)–(13)) -/

/-- Any set $\mathcal{B}_2$ of monic irreducible degree-2 polynomials over $F$ is automatically a
valid basic polynomial set for the full evaluation set $\mathcal{E} = \mathbb{F}_q$
(Subsection 3.2, lines 374–376). -/
theorem isBasicPolynomialSet_univ_of_degree_two {F : Type*} [Field F] [Fintype F]
    {ℬ₂ : Finset F[X]} (hdeg2 : ∀ P ∈ ℬ₂, P.natDegree = 2) (hmon : ∀ P ∈ ℬ₂, P.Monic)
    (hirr : ∀ P ∈ ℬ₂, Irreducible P) :
    IsBasicPolynomialSet (Finset.univ : Finset F) ℬ₂ where
  sub_nonVanishing P hP :=
    irreducible_mem_nonVanishingSubmonoid_of_natDegree_ne_one Finset.univ (hirr P hP)
      (by rw [hdeg2 P hP]; decide)
  monic_irreducible_of_pos P hP _ := ⟨hmon P hP, hirr P hP⟩
  unique_deg_zero P₁ hP₁ _ _ hd₁ _ := by rw [hdeg2 P₁ hP₁] at hd₁; cases hd₁
  deg_zero_primitive P hP hd := by rw [hdeg2 P hP] at hd; cases hd

/-- **Equation (12)**: For a degree-2 shadow code $C(\mathbb{F}_q, \mathcal{B}_2)$ with evaluation
set $\mathcal{E} = \mathbb{F}_q$ ($n = q$) and $k = |\mathcal{B}_2|$ degree-2 basic polynomials,
$d_{\mathcal{B}_2} = 2k$ and $\Delta(\mathbb{F}_q, \mathcal{B}_2) = \frac{n}{2} -
\frac{\sqrt{n}}{2}(2k - 1)$. -/
theorem degreeTwo_shadowDelta_eq {F : Type*} [Field F] [Fintype F] {ℬ₂ : Finset F[X]}
    (hdeg2 : ∀ P ∈ ℬ₂, P.natDegree = 2) :
    basicTotalDegree ℬ₂ = 2 * ℬ₂.card ∧
      shadowDelta (Finset.univ : Finset F) ℬ₂ =
        (Fintype.card F : ℝ) / 2 - Real.sqrt (Fintype.card F) / 2 * (2 * (ℬ₂.card : ℝ) - 1) := by
  have hne0 : ∀ P ∈ ℬ₂, P ≠ 0 := fun P hP h0 ↦ by
    have := hdeg2 P hP; simp [h0] at this
  have htot : basicTotalDegree ℬ₂ = 2 * ℬ₂.card := by
    rw [basicTotalDegree_eq_sum hne0, Finset.sum_congr rfl hdeg2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  refine ⟨htot, ?_⟩
  rw [shadowDelta_def, card_univ, htot, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Equation (13)**: If $\Delta(\mathbb{F}_q, \mathcal{B}_2) > 0$ in a degree-2 shadow code of
length $n = q$, then $k = |\mathcal{B}_2| < \frac{\sqrt{n} + 1}{2}$ and
$k \le \lceil (\sqrt{n} - 1) / 2 \rceil$. -/
theorem degreeTwo_card_le_ceil_of_shadowDelta_pos {F : Type*} [Field F] [Fintype F]
    {ℬ₂ : Finset F[X]} (hdeg2 : ∀ P ∈ ℬ₂, P.natDegree = 2)
    (hΔ : 0 < shadowDelta (Finset.univ : Finset F) ℬ₂) :
    (ℬ₂.card : ℝ) < (Real.sqrt (Fintype.card F) + 1) / 2 ∧
      (ℬ₂.card : ℤ) ≤ ⌈(Real.sqrt (Fintype.card F) - 1) / 2⌉ := by
  rw [(degreeTwo_shadowDelta_eq hdeg2).2] at hΔ
  set s := Real.sqrt (Fintype.card F)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hs_sq : s * s = (Fintype.card F : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hlt : (ℬ₂.card : ℝ) < (s + 1) / 2 := by
    have hmul : s * (2 * (ℬ₂.card : ℝ) - 1) < s * s := by linarith
    have hdiv := lt_of_mul_lt_mul_left hmul hs_pos.le
    linarith
  refine ⟨hlt, ?_⟩
  have hceil : (s - 1) / 2 ≤ (⌈(s - 1) / 2⌉ : ℝ) := Int.le_ceil _
  have hlt_int : ((ℬ₂.card : ℤ) : ℝ) < ((⌈(s - 1) / 2⌉ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt_z : (ℬ₂.card : ℤ) < ⌈(s - 1) / 2⌉ + 1 := Int.cast_lt.mp hlt_int
  omega

/-- End-to-end Subsection 3.2 properties of a degree-2 shadow code $C(\mathbb{F}_q, \mathcal{B}_2)$:
when $\Delta(\mathbb{F}_q, \mathcal{B}_2) > 0$ and $\mathcal{B}_2 \ne \emptyset$, the code has
dimension $k = |\mathcal{B}_2| \le \lceil(\sqrt{n}-1)/2\rceil$ and minimum distance at least
$\frac{n}{2} - \frac{\sqrt{n}}{2}(2k - 1)$. -/
theorem degreeTwo_shadow_properties {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℬ₂ : Finset F[X]} (hℬ₂_ne : ℬ₂.Nonempty)
    (hdeg2 : ∀ P ∈ ℬ₂, P.natDegree = 2) (hmon : ∀ P ∈ ℬ₂, P.Monic)
    (hirr : ∀ P ∈ ℬ₂, Irreducible P)
    (hΔ : 0 < shadowDelta (Finset.univ : Finset F) ℬ₂) :
    let ℰ := (Finset.univ : Finset F)
    let C₂ := binaryShadowCode ℰ ℬ₂
    Module.finrank (ZMod 2) C₂ = ℬ₂.card ∧
      (ℬ₂.card : ℤ) ≤ ⌈(Real.sqrt (Fintype.card F) - 1) / 2⌉ ∧
      (Fintype.card F : ℝ) / 2 - Real.sqrt (Fintype.card F) / 2 * (2 * (ℬ₂.card : ℝ) - 1) ≤
        (Set.hammingMinDist (C₂ : Set (ℰ → ZMod 2)) : ℝ) := by
  have hbasic := isBasicPolynomialSet_univ_of_degree_two hdeg2 hmon hirr
  obtain ⟨hdim, hdmin⟩ := thm_shadow_code_minDist_ge_of_delta_pos hchar hbasic hℬ₂_ne hΔ
  exact ⟨hdim, (degreeTwo_card_le_ceil_of_shadowDelta_pos hdeg2 hΔ).2,
    (degreeTwo_shadowDelta_eq hdeg2).2 ▸ hdmin⟩

/-! ### 3. Concrete Non-Vacuity Witness over $\mathbb{F}_{11}$ (`ZMod 11`) -/

/-- Local primality fact for `11`, used to synthesize `Field (ZMod 11)` in the concrete witness
below without leaking a global instance. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Non-vacuity witness for Theorem 3 and Subsection 3.2: over $F = \mathbb{F}_{11}$ (`ZMod 11`,
$q = 11$), the polynomial $P(x) = x^2 + 1$ is monic and irreducible of degree $2$, giving a binary
$[11, 1]$ degree-2 shadow code with $\Delta(\mathbb{F}_{11}, \{P\}) = \frac{11 - \sqrt{11}}{2} > 3$,
dimension $1$, and minimum Hamming distance at least $4$. -/
theorem nonvacuity_degreeTwo_zmod11 :
    let ℰ := (Finset.univ : Finset (ZMod 11))
    let P : (ZMod 11)[X] := X ^ 2 + 1
    IsBasicPolynomialSet ℰ {P} ∧
      P.natDegree = 2 ∧
      3 < shadowDelta ℰ {P} ∧
      Module.finrank (ZMod 2) (binaryShadowCode ℰ {P}) = 1 ∧
      4 ≤ Set.hammingMinDist (binaryShadowCode ℰ {P} : Set (ℰ → ZMod 2)) := by
  classical
  intro ℰ P
  have hchar : ringChar (ZMod 11) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 11]; decide
  have hP_mon : P.Monic := by
    dsimp only [P]
    exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; decide)
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    compute_degree!
  have hP_irr : Irreducible P := by
    refine (Monic.irreducible_iff_natDegree' hP_mon).mpr ⟨fun h1 ↦ by
      have := congrArg natDegree h1
      rw [hP_deg, natDegree_one] at this
      exact absurd this (by decide), ?_⟩
    intro f g _ hgm hfg hdeg
    rw [hP_deg, Finset.mem_Ioc] at hdeg
    have hg1 : g.natDegree = 1 := by omega
    have hdvd : g ∣ P := ⟨f, by rw [← hfg, mul_comm]⟩
    have hg_eq : g = X - C (-g.coeff 0) := by
      rw [map_neg, sub_neg_eq_add]
      exact hgm.eq_X_add_C hg1
    rw [hg_eq, dvd_iff_isRoot, IsRoot.def] at hdvd
    simp only [P, eval_add, eval_pow, eval_X, eval_one] at hdvd
    generalize (-g.coeff 0) = r at hdvd
    revert r
    decide
  have hbasic := isBasicPolynomialSet_univ_of_degree_two (ℬ₂ := {P})
    (by simp [hP_deg]) (by simp [hP_mon]) (by simp [hP_irr])
  have hΔ_gt3 : 3 < shadowDelta ℰ {P} := by
    rw [show ℰ = Finset.univ from rfl,
      (degreeTwo_shadowDelta_eq (ℬ₂ := {P}) (by simp [hP_deg])).2, ZMod.card 11,
      Finset.card_singleton]
    push_cast
    have hsqrt11 : Real.sqrt 11 < 4 := by
      have h4 : (4 : ℝ) = Real.sqrt 16 :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans (by norm_num)
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨hdim, hdmin⟩ := thm_shadow_code_minDist_ge_of_delta_pos hchar hbasic
    (Finset.singleton_nonempty P) (by linarith)
  refine ⟨hbasic, hP_deg, hΔ_gt3, by simpa using hdim, ?_⟩
  set d := Set.hammingMinDist (binaryShadowCode ℰ {P} : Set (ℰ → ZMod 2))
  have hd_gt3 : (3 : ℝ) < (d : ℝ) := lt_of_lt_of_le hΔ_gt3 hdmin
  have hd_gt3_nat : 3 < d := Nat.cast_lt.mp hd_gt3
  omega

end Papers.arxiv_2408_09287
