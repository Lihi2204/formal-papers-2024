module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Ludwig, "Quotient Modules of Finite
   Length and Their Relation to Fredholm Elements in Semiprime Rings", arXiv:2404.09224 (v2),
   https://arxiv.org/abs/2404.09224v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Papers.arxiv_2404_09224.Defs
public import Papers.arxiv_2404_09224.IdealOrder

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2404_09224.FredholmIdeals
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Length

/-!
# Weak-Fredholm Elements, Multiplication Subadditivity, and J-Semisimple Quotients

Formalizes the first half of Section 4 (`Weak-Fredholm Elements`) from Niklas Ludwig,
*"Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings"*,
`arXiv:2404.09224v2`.

## Main declarations

- `Papers.arxiv_2404_09224.IsWeakPlusFredholm`,
  `Papers.arxiv_2404_09224.IsWeakMinusFredholm`,
  `Papers.arxiv_2404_09224.IsWeakFredholm`: weak⁺-, weak⁻-, and weak-Fredholm elements
  (Definition L246).
- `Papers.arxiv_2404_09224.isWeakFredholm_iff_hasClosedFiniteCoker_mulRight`,
  `Papers.arxiv_2404_09224.xiL_eq_deficiency_mulRight`,
  `Papers.arxiv_2404_09224.xiR_eq_deficiency_mulRight`: characterization of weak-Fredholm
  elements in commutative unital complex Banach algebras via semi⁻-Fredholm multiplication
  operators (Example L252).
- `Papers.arxiv_2404_09224.IsWeakPlusFredholm.mul`, `Papers.arxiv_2404_09224.xiL_mul_le`,
  `Papers.arxiv_2404_09224.IsWeakMinusFredholm.mul`, `Papers.arxiv_2404_09224.xiR_mul_le`:
  multiplicative closure and subadditivity of quotient lengths (Proposition L266).
- `Papers.arxiv_2404_09224.exists_isMaximal_add_span_one_sub_of_isSemisimpleModule_quotient`:
  Lemma `lemma_semi_min` (L280).
- `Papers.arxiv_2404_09224.varrho_lt_top_of_jacobson_eq_bot_of_isSemisimpleModule_quotient`:
  finiteness of $\varrho(L)$ for semisimple quotients in J-semisimple rings (Theorem L293).

## Source correspondence

- `article.tex` (`arXiv:2404.09224v2`): Section 4, Definition L246,
  Example L252, Proposition L266, Lemma `lemma_semi_min` (L280), and Theorem L293 (`L246-L307`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open Module Submodule

public section

section WeakFredholmDefs

variable {A : Type*} [Ring A]

/-- An element `a : A` is *weak⁺-Fredholm* if $\xi_l(a) = \mathrm{len}_A(A / A a) < \infty$. -/
@[expose] def IsWeakPlusFredholm (a : A) : Prop :=
  xiL a < ⊤

/-- An element `a : A` is *weak⁻-Fredholm* if
$\xi_r(a) = \mathrm{len}_{A^{\mathrm{op}}}(A / a A) < \infty$. -/
@[expose] def IsWeakMinusFredholm (a : A) : Prop :=
  xiR a < ⊤

/-- An element `a : A` is *weak-Fredholm* if it is both weak⁺-Fredholm and weak⁻-Fredholm. -/
@[expose] def IsWeakFredholm (a : A) : Prop :=
  IsWeakPlusFredholm a ∧ IsWeakMinusFredholm a

/-- Unfolding lemma for `IsWeakPlusFredholm`. -/
theorem isWeakPlusFredholm_def (a : A) : IsWeakPlusFredholm a = (xiL a < ⊤) := rfl

/-- Unfolding lemma for `IsWeakMinusFredholm`. -/
theorem isWeakMinusFredholm_def (a : A) : IsWeakMinusFredholm a = (xiR a < ⊤) := rfl

/-- Unfolding lemma for `IsWeakFredholm`. -/
theorem isWeakFredholm_def (a : A) :
    IsWeakFredholm a = (IsWeakPlusFredholm a ∧ IsWeakMinusFredholm a) := rfl

/-- Characterization of `IsWeakPlusFredholm`. -/
@[simp, grind =]
theorem isWeakPlusFredholm_iff {a : A} : IsWeakPlusFredholm a ↔ xiL a < ⊤ := Iff.rfl

/-- Characterization of `IsWeakMinusFredholm`. -/
@[simp, grind =]
theorem isWeakMinusFredholm_iff {a : A} : IsWeakMinusFredholm a ↔ xiR a < ⊤ := Iff.rfl

/-- Characterization of `IsWeakFredholm`. -/
@[simp, grind =]
theorem isWeakFredholm_iff {a : A} :
    IsWeakFredholm a ↔ IsWeakPlusFredholm a ∧ IsWeakMinusFredholm a := Iff.rfl

/-- Subadditivity of left quotient length under multiplication: `xiL (a * b) ≤ xiL a + xiL b`. -/
theorem xiL_mul_le (a b : A) : xiL (a * b) ≤ xiL a + xiL b := by
  let La : Ideal A := Ideal.span {a}
  let Lb : Ideal A := Ideal.span {b}
  let Lab : Ideal A := Ideal.span {a * b}
  have hle : Lab ≤ Lb := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ideal_span_singleton_iff]
    exact ⟨a, rfl⟩
  let φ : A →ₗ[A] (A ⧸ Lab) :=
    { toFun := fun x ↦ Lab.mkQ (x * b)
      map_add' := fun x y ↦ by rw [add_mul, map_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, mul_assoc]
        rw [← smul_eq_mul, map_smul] }
  have hker_le : La ≤ LinearMap.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    change Lab.mkQ (a * b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self (a * b)
  let φBar : (A ⧸ La) →ₗ[A] (A ⧸ Lab) := Submodule.liftQ La φ hker_le
  let π : (A ⧸ Lab) →ₗ[A] (A ⧸ Lb) := Submodule.factor hle
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
  have hexact : Function.Exact φBar π := by
    rw [LinearMap.exact_iff]
    ext q
    simp only [LinearMap.mem_ker, LinearMap.mem_range, π, φBar, φ]
    obtain ⟨x, rfl⟩ := Lab.mkQ_surjective q
    change Lb.mkQ x = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_ideal_span_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨La.mkQ r, ?_⟩
      simp [Submodule.liftQ_apply]
    · rintro ⟨q', hq'⟩
      obtain ⟨r, rfl⟩ := La.mkQ_surjective q'
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.mkQ_apply, Submodule.Quotient.eq] at hq'
      rcases mem_ideal_span_singleton_iff.mp hq' with ⟨s, hs⟩
      refine ⟨r - s * a, ?_⟩
      have hsub : r * b - x = s * (a * b) := hs.symm
      have hx_eq : x = (r - s * a) * b := by
        calc x = r * b - (r * b - x) := by noncomm_ring
          _ = r * b - s * (a * b) := by rw [hsub]
          _ = (r - s * a) * b := by noncomm_ring
      exact hx_eq.symm
  have hlen_exact : Module.length A (A ⧸ Lab) =
      Module.length A (LinearMap.range φBar) + Module.length A (A ⧸ Lb) := by
    have hker_eq : LinearMap.ker π = LinearMap.range φBar := LinearMap.exact_iff.mp hexact
    have h1 := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
      (LinearMap.ker π).injective_subtype hπ_surj
      (by rw [LinearMap.exact_iff]; ext y; simp [LinearMap.mem_ker])
    rw [hker_eq] at h1
    exact h1
  have hlen_range : Module.length A (LinearMap.range φBar) ≤ Module.length A (A ⧸ La) :=
    Module.length_le_of_surjective φBar.rangeRestrict φBar.surjective_rangeRestrict
  rw [xiL_def, xi_def, xiL_def, xi_def, xiL_def, xi_def]
  calc Module.length A (A ⧸ Lab)
      = Module.length A (LinearMap.range φBar) + Module.length A (A ⧸ Lb) := hlen_exact
    _ ≤ Module.length A (A ⧸ La) + Module.length A (A ⧸ Lb) :=
          add_le_add_left hlen_range _

/-- Product of two weak⁺-Fredholm elements is weak⁺-Fredholm. -/
theorem IsWeakPlusFredholm.mul {a b : A}
    (ha : IsWeakPlusFredholm a) (hb : IsWeakPlusFredholm b) :
    IsWeakPlusFredholm (a * b) :=
  lt_of_le_of_lt (xiL_mul_le a b) (WithTop.add_lt_top.mpr ⟨ha, hb⟩)

/-- Subadditivity of right quotient length under multiplication: `xiR (a * b) ≤ xiR a + xiR b`. -/
theorem xiR_mul_le (a b : A) : xiR (a * b) ≤ xiR a + xiR b := by
  let Ra : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {a}
  let Rb : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {b}
  let Rab : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {a * b}
  have hle : Rab ≤ Ra := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_rightSpan_singleton_iff]
    exact ⟨b, rfl⟩
  let φ : A →ₗ[Aᵐᵒᵖ] (A ⧸ Rab) :=
    { toFun := fun x ↦ Rab.mkQ (a * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by
        change Rab.mkQ (a * (x * r.unop)) = r • Rab.mkQ (a * x)
        rw [← mul_assoc]
        exact Rab.mkQ.map_smul r (a * x) }
  have hker_le : Rb ≤ LinearMap.ker φ := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    change Rab.mkQ (a * b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  let φBar : (A ⧸ Rb) →ₗ[Aᵐᵒᵖ] (A ⧸ Rab) := Submodule.liftQ Rb φ hker_le
  let π : (A ⧸ Rab) →ₗ[Aᵐᵒᵖ] (A ⧸ Ra) := Submodule.factor hle
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
  have hexact : Function.Exact φBar π := by
    rw [LinearMap.exact_iff]
    ext q
    simp only [LinearMap.mem_ker, LinearMap.mem_range, π, φBar, φ]
    obtain ⟨x, rfl⟩ := Rab.mkQ_surjective q
    change Ra.mkQ x = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_rightSpan_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨Rb.mkQ r, ?_⟩
      simp [Submodule.liftQ_apply]
    · rintro ⟨q', hq'⟩
      obtain ⟨r, rfl⟩ := Rb.mkQ_surjective q'
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.mkQ_apply, Submodule.Quotient.eq] at hq'
      rcases mem_rightSpan_singleton_iff.mp hq' with ⟨s, hs⟩
      refine ⟨r - b * s, ?_⟩
      have hsub : a * r - x = (a * b) * s := hs.symm
      have hx_eq : x = a * (r - b * s) := by
        calc x = a * r - (a * r - x) := by noncomm_ring
          _ = a * r - (a * b) * s := by rw [hsub]
          _ = a * (r - b * s) := by noncomm_ring
      exact hx_eq.symm
  have hlen_exact : Module.length Aᵐᵒᵖ (A ⧸ Rab) =
      Module.length Aᵐᵒᵖ (LinearMap.range φBar) + Module.length Aᵐᵒᵖ (A ⧸ Ra) := by
    have hker_eq : LinearMap.ker π = LinearMap.range φBar := LinearMap.exact_iff.mp hexact
    have h1 := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
      (LinearMap.ker π).injective_subtype hπ_surj
      (by rw [LinearMap.exact_iff]; ext y; simp [LinearMap.mem_ker])
    rw [hker_eq] at h1
    exact h1
  have hlen_range : Module.length Aᵐᵒᵖ (LinearMap.range φBar) ≤ Module.length Aᵐᵒᵖ (A ⧸ Rb) :=
    Module.length_le_of_surjective φBar.rangeRestrict φBar.surjective_rangeRestrict
  rw [xiR_def, rightXi_def, xiR_def, rightXi_def, xiR_def, rightXi_def]
  calc Module.length Aᵐᵒᵖ (A ⧸ Rab)
      = Module.length Aᵐᵒᵖ (LinearMap.range φBar) + Module.length Aᵐᵒᵖ (A ⧸ Ra) := hlen_exact
    _ ≤ Module.length Aᵐᵒᵖ (A ⧸ Rb) + Module.length Aᵐᵒᵖ (A ⧸ Ra) :=
          add_le_add_left hlen_range _
    _ = Module.length Aᵐᵒᵖ (A ⧸ Ra) + Module.length Aᵐᵒᵖ (A ⧸ Rb) := add_comm _ _

/-- Product of two weak⁻-Fredholm elements is weak⁻-Fredholm. -/
theorem IsWeakMinusFredholm.mul {a b : A}
    (ha : IsWeakMinusFredholm a) (hb : IsWeakMinusFredholm b) :
    IsWeakMinusFredholm (a * b) :=
  lt_of_le_of_lt (xiR_mul_le a b) (WithTop.add_lt_top.mpr ⟨ha, hb⟩)

/-- Product of two weak-Fredholm elements is weak-Fredholm. -/
theorem IsWeakFredholm.mul {a b : A}
    (ha : IsWeakFredholm a) (hb : IsWeakFredholm b) :
    IsWeakFredholm (a * b) :=
  ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩

/-- If `L < ⊤` is a proper left ideal such that `A ⧸ L` is a semisimple left `A`-module, then
there exists `q ∉ L` such that `L ⊔ Ideal.span {1 - q}` is a maximal left ideal,
`∀ x ∈ L, x * q ∈ L`, and `q * (1 - q) ∈ L ∧ (1 - q) * q ∈ L`. -/
theorem exists_isMaximal_add_span_one_sub_of_isSemisimpleModule_quotient
    {L : Ideal A} (hL : L < ⊤) (hss : IsSemisimpleModule A (A ⧸ L)) :
    ∃ q : A, q ∉ L ∧ (L ⊔ Ideal.span {1 - q} : Ideal A).IsMaximal ∧
      (∀ x ∈ L, x * q ∈ L) ∧ q * (1 - q) ∈ L ∧ (1 - q) * q ∈ L := by
  have hnt : Nontrivial (A ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL.ne
  obtain ⟨N, hN_simp⟩ := IsSemisimpleModule.exists_simple_submodule (R := A) (M := A ⧸ L)
  have : Nontrivial N := IsSimpleModule.nontrivial A N
  obtain ⟨M, hcompl⟩ := exists_isCompl N
  have h1_mem : L.mkQ 1 ∈ N ⊔ M := by rw [hcompl.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp h1_mem with ⟨n, hnN, m, hmM, hnm⟩
  obtain ⟨q, hq_eq⟩ := L.mkQ_surjective n
  have hq_not : q ∉ L := by
    intro hqL
    have hn0 : n = 0 := by
      rw [← hq_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hqL
    have hm_top : M = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨a, rfl⟩ := L.mkQ_surjective z
      have ha1 : L.mkQ a = a • L.mkQ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [ha1, ← hnm, hn0, zero_add]
      exact M.smul_mem a hmM
    have hN_bot : N = ⊥ := by
      rw [eq_bot_iff]
      intro z hzN
      have hz_inf : z ∈ N ⊓ M := ⟨hzN, hm_top ▸ Submodule.mem_top⟩
      rwa [hcompl.disjoint.eq_bot] at hz_inf
    have hsubN : Subsingleton N := by rw [hN_bot]; infer_instance
    exact false_of_nontrivial_of_subsingleton N
  have h1q_eq : L.mkQ (1 - q) = m := by
    rw [map_sub, hq_eq, ← hnm, add_sub_cancel_left]
  have hLq : ∀ x ∈ L, x * q ∈ L := by
    intro x hxL
    have h0 : L.mkQ x = 0 := by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsum : x • n + x • m = 0 := by
      calc x • n + x • m = x • (n + m) := (smul_add x n m).symm
        _ = x • L.mkQ 1 := by rw [hnm]
        _ = L.mkQ x := by rw [← map_smul, smul_eq_mul, mul_one]
        _ = 0 := h0
    have hxn_inf : x • n ∈ N ⊓ M := by
      refine ⟨N.smul_mem x hnN, ?_⟩
      have hxn_eq : x • n = -(x • m) := eq_neg_of_add_eq_zero_left hsum
      rw [hxn_eq]
      exact M.neg_mem (M.smul_mem x hmM)
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hxn_inf
    have hxq0 : L.mkQ (x * q) = 0 := by
      rw [← smul_eq_mul, map_smul, hq_eq, hxn_inf]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxq0
  have hq1q : q * (1 - q) ∈ L := by
    have hsum : q • n + q • m = n := by
      calc q • n + q • m = q • (n + m) := (smul_add q n m).symm
        _ = q • L.mkQ 1 := by rw [hnm]
        _ = L.mkQ q := by rw [← map_smul, smul_eq_mul, mul_one]
        _ = n := hq_eq
    have hqm_inf : q • m ∈ N ⊓ M := by
      refine ⟨?_, M.smul_mem q hmM⟩
      have hqm_eq : q • m = n - q • n := eq_sub_of_add_eq' hsum
      rw [hqm_eq]
      exact N.sub_mem hnN (N.smul_mem q hnN)
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hqm_inf
    have h0 : L.mkQ (q * (1 - q)) = 0 := by
      rw [← smul_eq_mul, map_smul, h1q_eq, hqm_inf]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have h1qq : (1 - q) * q ∈ L := by
    have hsum : (1 - q) • n + (1 - q) • m = m := by
      calc (1 - q) • n + (1 - q) • m = (1 - q) • (n + m) := (smul_add (1 - q) n m).symm
        _ = (1 - q) • L.mkQ 1 := by rw [hnm]
        _ = L.mkQ (1 - q) := by rw [← map_smul, smul_eq_mul, mul_one]
        _ = m := h1q_eq
    have h1qn_inf : (1 - q) • n ∈ N ⊓ M := by
      refine ⟨N.smul_mem (1 - q) hnN, ?_⟩
      have h1qn_eq : (1 - q) • n = m - (1 - q) • m := eq_sub_of_add_eq hsum
      rw [h1qn_eq]
      exact M.sub_mem hmM (M.smul_mem (1 - q) hmM)
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at h1qn_inf
    have h0 : L.mkQ ((1 - q) * q) = 0 := by
      rw [← smul_eq_mul, map_smul, hq_eq, h1qn_inf]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have hM_eq : M = Submodule.map L.mkQ (Ideal.span {1 - q} : Ideal A) := by
    apply le_antisymm
    · intro z hzM
      obtain ⟨x, rfl⟩ := L.mkQ_surjective z
      have hxqM : L.mkQ (x * q) ∈ M := by
        have h1 : L.mkQ (x * (1 - q)) = x • m := by
          rw [← smul_eq_mul, map_smul, h1q_eq]
        have hxq_sub : L.mkQ (x * q) = L.mkQ x - x • m := by
          rw [← h1, ← map_sub]
          congr 1
          noncomm_ring
        rw [hxq_sub]
        exact M.sub_mem hzM (M.smul_mem x hmM)
      have hxqN : L.mkQ (x * q) ∈ N := by
        rw [← smul_eq_mul, map_smul, hq_eq]
        exact N.smul_mem x hnN
      have hxq_bot : L.mkQ (x * q) ∈ N ⊓ M := ⟨hxqN, hxqM⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hxq_bot
      have hxqL : x * q ∈ L := by
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxq_bot
      have hdiff : x - x * (1 - q) ∈ L := by
        have : x - x * (1 - q) = x * q := by noncomm_ring
        rwa [this]
      refine Submodule.mem_map.mpr ⟨x * (1 - q), mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa using L.neg_mem hdiff
    · rintro _ ⟨y, hy, rfl⟩
      rcases mem_ideal_span_singleton_iff.mp hy with ⟨r, rfl⟩
      have hmul : L.mkQ (r * (1 - q)) = r • m := by
        rw [← smul_eq_mul, map_smul, h1q_eq]
      rw [hmul]
      exact M.smul_mem r hmM
  have hmax : (L ⊔ Ideal.span {1 - q} : Ideal A).IsMaximal := by
    rw [← isSimpleModule_quotient_iff_isMaximal]
    have hcomap : Submodule.comap L.mkQ M = (L ⊔ Ideal.span {1 - q} : Ideal A) := by
      rw [hM_eq, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]
    let e : (A ⧸ (L ⊔ Ideal.span {1 - q} : Ideal A)) ≃ₗ[A] ((A ⧸ L) ⧸ M) :=
      (Submodule.quotEquivOfEq _ _ (by rw [← hcomap, LinearMap.ker_comp, Submodule.ker_mkQ])).trans
        (LinearMap.quotKerEquivOfSurjective (M.mkQ.comp L.mkQ)
          (M.mkQ_surjective.comp L.mkQ_surjective))
    have hMN : ((A ⧸ L) ⧸ M) ≃ₗ[A] N := Submodule.quotientEquivOfIsCompl M N hcompl.symm
    exact (LinearEquiv.isSimpleModule_iff (e.trans hMN)).mpr hN_simp
  exact ⟨q, hq_not, hmax, hLq, hq1q, h1qq⟩

private theorem isSemiprimeRing_of_jacobson_eq_bot (hJ : Ring.jacobson A = ⊥) :
    IsSemiprimeRing A := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have haJ : a ∈ Ring.jacobson A := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hy2 : (y * a) * (y * a) = 0 := by
      calc (y * a) * (y * a) = y * (a * y * a) := by noncomm_ring
        _ = 0 := by rw [ha y, mul_zero]
    refine ⟨⟨1 + y * a, 1 - y * a, ?_, ?_⟩, rfl⟩
    · calc (1 + y * a) * (1 - y * a) = 1 - (y * a) * (y * a) := by noncomm_ring
        _ = 1 := by rw [hy2, sub_zero]
    · calc (1 - y * a) * (1 + y * a) = 1 - (y * a) * (y * a) := by noncomm_ring
        _ = 1 := by rw [hy2, sub_zero]
  rwa [hJ, Ideal.mem_bot] at haJ

/-- If `A` has trivial Jacobson radical (`Ring.jacobson A = ⊥`) and `L` is a left ideal such that
`A ⧸ L` is a semisimple left `A`-module, then `varrho L < ⊤`. -/
theorem varrho_lt_top_of_jacobson_eq_bot_of_isSemisimpleModule_quotient
    (hJ : Ring.jacobson A = ⊥) {L : Ideal A} (hss : IsSemisimpleModule A (A ⧸ L)) :
    varrho L < ⊤ := by
  have hsp : IsSemiprimeRing A := isSemiprimeRing_of_jacobson_eq_bot hJ
  have hfg : Module.Finite A (A ⧸ L) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_injective (LinearMap.id : (A ⧸ L) →ₗ[A] (A ⧸ L))
      Function.injective_id ?_
    rw [Submodule.map_top, LinearMap.range_id]
    refine ⟨({L.mkQ 1} : Finset (A ⧸ L)), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := L.mkQ_surjective x
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨a, by rw [← map_smul, smul_eq_mul, mul_one]⟩
  have hfl : IsFiniteLength A (A ⧸ L) :=
    ((IsSemisimpleModule.finite_tfae (R := A) (M := A ⧸ L)).out 1 4).mp hfg
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfl)
  suffices ∀ (k : ℕ) (I : Ideal A), IsSemisimpleModule A (A ⧸ I) →
      Module.length A (A ⧸ I) ≤ (k : ℕ∞) → varrho I < ⊤ from
    this n L hss hn.ge
  intro k
  induction k with
  | zero =>
    intro I _ hI
    have h0 : Module.length A (A ⧸ I) = 0 := le_antisymm hI bot_le
    have hsub : Subsingleton (A ⧸ I) := Module.length_eq_zero_iff.mp h0
    have hItop : I = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact (Submodule.Quotient.mk_eq_zero I).mp (Subsingleton.elim _ 0)
    have hran_bot : ran (I : Set A) = ⊥ := by
      rw [hItop, eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      simpa using hy 1 Submodule.mem_top
    rw [varrho_def, hran_bot]
    have hlen0 : Module.length Aᵐᵒᵖ (⊥ : Submodule Aᵐᵒᵖ A) = 0 :=
      Module.length_eq_zero_iff.mpr inferInstance
    rw [hlen0]
    exact WithTop.coe_lt_top 0
  | succ k ih =>
    intro I hssI hlenI
    by_cases hle_k : Module.length A (A ⧸ I) ≤ (k : ℕ∞)
    · exact ih I hssI hle_k
    have hI_lt : I < ⊤ := lt_top_iff_ne_top.mpr fun htop' ↦ by
      have h0 : Module.length A (A ⧸ I) = 0 :=
        Module.length_eq_zero_iff.mpr (by rw [htop']; infer_instance)
      exact hle_k (h0 ▸ bot_le)
    rcases k with _ | k'
    · -- `n = 1`: `I` is maximal (`article.tex` L298–L301)
      have hlen1 : Module.length A (A ⧸ I) = 1 := by
        have hpos : (0 : ℕ∞) < Module.length A (A ⧸ I) := lt_of_not_ge hle_k
        have h1 : (1 : ℕ∞) ≤ Module.length A (A ⧸ I) := Order.one_le_iff_pos.mpr hpos
        exact le_antisymm (by simpa using hlenI) h1
      have hI_max : I.IsMaximal :=
        isSimpleModule_quotient_iff_isMaximal.mp (Module.length_eq_one_iff.mp hlen1)
      by_cases hran_bot : ran (I : Set A) = ⊥
      · rw [varrho_def, hran_bot]
        have h0 : Module.length Aᵐᵒᵖ (⊥ : Submodule Aᵐᵒᵖ A) = 0 :=
          Module.length_eq_zero_iff.mpr inferInstance
        rw [h0]
        exact WithTop.coe_lt_top 0
      · have hsimp_ran : IsSimpleModule Aᵐᵒᵖ (ran (I : Set A)) := by
          rw [isSimpleModule_iff_isAtom]
          refine ⟨hran_bot, fun R hR_lt ↦ ?_⟩
          by_contra hR_ne
          have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hR_ne
          obtain ⟨⟨x, hxR⟩, hx0_sub⟩ := exists_ne (0 : R)
          have hx0 : x ≠ 0 := fun h ↦ hx0_sub (Subtype.ext h)
          have hx_ran : x ∈ ran (I : Set A) := hR_lt.le hxR
          have hx_not_J : x ∉ Ring.jacobson A := by
            rw [hJ, Submodule.mem_bot]
            exact hx0
          have hex_b : ∃ b : A, (1 : A) ∉ Ideal.span {1 - x * b} := by
            by_contra hall
            push Not at hall
            have h_all_left : ∀ z : A, ∃ w : A, w * (1 + z * x) = 1 := by
              intro z
              obtain ⟨u', hu'⟩ := mem_ideal_span_singleton_iff.mp (hall (-z))
              have hu'x : u' * (1 + x * z) = 1 := by
                simpa [sub_eq_add_neg, mul_neg] using hu'
              refine ⟨1 - z * u' * x, ?_⟩
              calc (1 - z * u' * x) * (1 + z * x)
                  = 1 + z * x - z * (u' * (1 + x * z)) * x := by noncomm_ring
                _ = 1 + z * x - z * 1 * x := by rw [hu'x]
                _ = 1 := by noncomm_ring
            apply hx_not_J
            rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
            intro z
            obtain ⟨w₁, hw₁⟩ := h_all_left z
            have hw₁_eq : 1 + -(w₁ * z) * x = w₁ := by
              have key : 1 + -(w₁ * z) * x - w₁ = 1 - w₁ * (1 + z * x) := by noncomm_ring
              rwa [hw₁, sub_self, sub_eq_zero] at key
            obtain ⟨w₂, hw₂⟩ := h_all_left (-(w₁ * z))
            rw [hw₁_eq] at hw₂
            have hw₂z : w₂ = 1 + z * x :=
              calc w₂ = w₂ * (w₁ * (1 + z * x)) := by rw [hw₁, mul_one]
                _ = w₂ * w₁ * (1 + z * x) := by rw [mul_assoc]
                _ = 1 + z * x := by rw [hw₂, one_mul]
            exact ⟨⟨1 + z * x, w₁, by rw [← hw₂z]; exact hw₂, hw₁⟩, rfl⟩
          obtain ⟨b, hb_not1⟩ := hex_b
          have hle_span : I ≤ Ideal.span {1 - x * b} := by
            intro a ha
            rw [mem_ideal_span_singleton_iff]
            refine ⟨a, ?_⟩
            calc a * (1 - x * b) = a - (a * x) * b := by noncomm_ring
              _ = a - 0 * b := by rw [hx_ran a ha]
              _ = a := by noncomm_ring
          have hI_eq : I = Ideal.span {1 - x * b} :=
            ((hI_max.out.le_iff.mp hle_span).resolve_left fun htop ↦
              hb_not1 (htop.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))).symm
          have h1xb_mem : 1 - x * b ∈ I := by
            rw [hI_eq]
            exact Ideal.mem_span_singleton_self _
          apply hR_lt.ne
          apply le_antisymm hR_lt.le
          intro y hy_ran
          have hy_eq : y = x * (b * y) := by
            have h0 : (1 - x * b) * y = 0 := hy_ran _ h1xb_mem
            calc y = (1 - x * b) * y + x * (b * y) := by noncomm_ring
              _ = 0 + x * (b * y) := by rw [h0]
              _ = x * (b * y) := zero_add _
          have hspan_le : Submodule.span Aᵐᵒᵖ {x} ≤ R :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxR)
          exact hspan_le (hy_eq ▸ mem_rightSpan_singleton_iff.mpr ⟨b * y, rfl⟩)
        rw [varrho_def, @Module.length_eq_one Aᵐᵒᵖ _ _ _ _ hsimp_ran]
        exact WithTop.coe_lt_top 1
    · -- `n = k' + 2 ≥ 2`: apply `lemma_semi_min`
      obtain ⟨q, hq_not, hM₁_max, hIq, hq1q, h1qq⟩ :=
        exists_isMaximal_add_span_one_sub_of_isSemisimpleModule_quotient hI_lt hssI
      let M₁ : Ideal A := I ⊔ Ideal.span {1 - q}
      let M₂ : Ideal A := I ⊔ Ideal.span {q}
      have hss_quot : ∀ M : Ideal A, I ≤ M → IsSemisimpleModule A (A ⧸ M) := by
        intro M hIM
        let π : (A ⧸ I) →ₗ[A] (A ⧸ M) := Submodule.factor hIM
        have hsurj : Function.Surjective π := Submodule.factor_surjective hIM
        have hquot_eq : ((A ⧸ I) ⧸ LinearMap.ker π) ≃ₗ[A] (A ⧸ M) :=
          LinearMap.quotKerEquivOfSurjective π hsurj
        exact IsSemisimpleModule.congr hquot_eq.symm
      have hlenM₁ : Module.length A (A ⧸ M₁) ≤ ((k' + 1 : ℕ) : ℕ∞) := by
        have h1 : Module.length A (A ⧸ M₁) = 1 :=
          Module.length_eq_one_iff.mpr (isSimpleModule_quotient_iff_isMaximal.mpr hM₁_max)
        rw [h1]
        exact_mod_cast Nat.le_add_left 1 k'
      have hIM₂_lt : I < M₂ := lt_of_le_of_ne le_sup_left fun heq ↦
        hq_not (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self q))
      have hlenM₂ : Module.length A (A ⧸ M₂) ≤ ((k' + 1 : ℕ) : ℕ∞) := by
        let π : (A ⧸ I) →ₗ[A] (A ⧸ M₂) := Submodule.factor le_sup_left
        have hsurj : Function.Surjective π := Submodule.factor_surjective le_sup_left
        have hex := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
          (LinearMap.ker π).injective_subtype hsurj
          (by rw [LinearMap.exact_iff]; ext y; simp [LinearMap.mem_ker])
        have hker_ne : LinearMap.ker π ≠ ⊥ := by
          intro hbot
          apply hIM₂_lt.ne
          apply le_antisymm le_sup_left
          intro x hx
          have h0 : π (I.mkQ x) = 0 := by
            change M₂.mkQ x = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hx
          have hmem : I.mkQ x ∈ LinearMap.ker π := h0
          rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
          exact hmem
        have hker_pos : (0 : ℕ∞) < Module.length A (LinearMap.ker π) :=
          Module.length_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
        have hker_one : (1 : ℕ∞) ≤ Module.length A (LinearMap.ker π) :=
          Order.one_le_iff_pos.mpr hker_pos
        have hsum : Module.length A (LinearMap.ker π) + Module.length A (A ⧸ M₂) ≤
            (1 : ℕ∞) + ((k' + 1 : ℕ) : ℕ∞) := by
          rw [← hex]
          have hk2 : ((k' + 1 + 1 : ℕ) : ℕ∞) = (1 : ℕ∞) + ((k' + 1 : ℕ) : ℕ∞) := by
            push_cast; ring
          rwa [hk2] at hlenI
        have h1sum : (1 : ℕ∞) + Module.length A (A ⧸ M₂) ≤
            (1 : ℕ∞) + ((k' + 1 : ℕ) : ℕ∞) :=
          (add_le_add_left hker_one _).trans hsum
        exact WithTop.add_le_add_iff_left (WithTop.coe_ne_top : ((1 : ℕ) : WithTop ℕ) ≠ ⊤)
          |>.mp h1sum
      have hv₁ : varrho M₁ < ⊤ := ih M₁ (hss_quot M₁ le_sup_left) hlenM₁
      have hv₂ : varrho M₂ < ⊤ := ih M₂ (hss_quot M₂ le_sup_left) hlenM₂
      have hran_sub : ran (I : Set A) ≤ ran (M₂ : Set A) ⊔ ran (M₁ : Set A) := by
        intro y hy
        have hy₁ : (1 - q) * y ∈ ran (M₂ : Set A) := by
          intro s hs
          rcases Submodule.mem_sup.mp hs with ⟨a, haI, b, hb, rfl⟩
          rcases mem_ideal_span_singleton_iff.mp hb with ⟨r, rfl⟩
          calc (a + r * q) * ((1 - q) * y)
              = (a - a * q) * y + r * ((q * (1 - q)) * y) := by noncomm_ring
            _ = 0 + r * 0 := by
                  rw [hy _ (I.sub_mem haI (hIq a haI)), hy _ hq1q]
            _ = 0 := by noncomm_ring
        have hy₂ : q * y ∈ ran (M₁ : Set A) := by
          intro s hs
          rcases Submodule.mem_sup.mp hs with ⟨a, haI, b, hb, rfl⟩
          rcases mem_ideal_span_singleton_iff.mp hb with ⟨r, rfl⟩
          calc (a + r * (1 - q)) * (q * y)
              = (a * q) * y + r * (((1 - q) * q) * y) := by noncomm_ring
            _ = 0 + r * 0 := by
                  rw [hy _ (hIq a haI), hy _ h1qq]
            _ = 0 := by noncomm_ring
        have hy_decomp : y = (1 - q) * y + q * y := by noncomm_ring
        rw [hy_decomp]
        exact Submodule.add_mem_sup hy₁ hy₂
      let Ψ : (ran (M₂ : Set A) × ran (M₁ : Set A)) →ₗ[Aᵐᵒᵖ]
          ↥(ran (M₂ : Set A) ⊔ ran (M₁ : Set A)) :=
        { toFun := fun p ↦ Submodule.inclusion le_sup_left p.1 +
            Submodule.inclusion le_sup_right p.2
          map_add' := fun u v ↦ by
            apply Subtype.ext
            change (u.1.1 + v.1.1) + (u.2.1 + v.2.1) = (u.1.1 + u.2.1) + (v.1.1 + v.2.1)
            abel
          map_smul' := fun r p ↦ by
            apply Subtype.ext
            change r • p.1.1 + r • p.2.1 = r • (p.1.1 + p.2.1)
            rw [smul_add] }
      have hΨ_surj : Function.Surjective Ψ := by
        rintro ⟨z, hz⟩
        rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
      have hlen_sup : Module.length Aᵐᵒᵖ ↥(ran (M₂ : Set A) ⊔ ran (M₁ : Set A)) ≤
          varrho M₂ + varrho M₁ := by
        calc Module.length Aᵐᵒᵖ ↥(ran (M₂ : Set A) ⊔ ran (M₁ : Set A))
            ≤ Module.length Aᵐᵒᵖ (ran (M₂ : Set A) × ran (M₁ : Set A)) :=
                Module.length_le_of_surjective Ψ hΨ_surj
          _ = Module.length Aᵐᵒᵖ (ran (M₂ : Set A)) + Module.length Aᵐᵒᵖ (ran (M₁ : Set A)) :=
                Module.length_prod Aᵐᵒᵖ (ran (M₂ : Set A)) (ran (M₁ : Set A))
          _ = varrho M₂ + varrho M₁ := rfl
      have hlen_ran : varrho I ≤ varrho M₂ + varrho M₁ :=
        (Module.length_le_of_injective (Submodule.inclusion hran_sub)
          (Submodule.inclusion_injective _)).trans hlen_sup
      exact lt_of_le_of_lt hlen_ran (WithTop.add_lt_top.mpr ⟨hv₂, hv₁⟩)

end WeakFredholmDefs

section CommBanachExample

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem length_complex_eq_length_ideal_of_eq (k : ℕ) (I : Ideal A)
    (hk : Module.length A (A ⧸ I) = (k : ℕ∞)) :
    Module.length ℂ (A ⧸ I) = (k : ℕ∞) := by
  induction k generalizing I with
  | zero =>
    have hsub : Subsingleton (A ⧸ I) := Module.length_eq_zero_iff.mp hk
    exact Module.length_eq_zero_iff.mpr hsub
  | succ k ih =>
    have hnt : Nontrivial (A ⧸ I) := Module.length_pos_iff.mp (by rw [hk]; simp)
    have hfl : IsFiniteLength A (A ⧸ I) :=
      Module.length_ne_top_iff.mp (by rw [hk]; exact (WithTop.coe_lt_top _).ne)
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl
    obtain ⟨S, hS_ne, hS_min⟩ :=
      IsArtinian.set_has_minimal {N : Submodule A (A ⧸ I) | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
    have hS_atom : IsAtom S := ⟨hS_ne, fun b hb ↦ by_contra fun hb0 ↦ hS_min b hb0 hb⟩
    have hS_simp : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS_atom
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨⟨s₀, hs₀⟩, hs₀_ne⟩ := exists_ne (0 : S)
    let ψ : A →ₗ[A] S :=
      { toFun := fun x ↦ x • ⟨s₀, hs₀⟩
        map_add' := fun x y ↦ add_smul x y _
        map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_smul] }
    have hψ_ne : LinearMap.range ψ ≠ ⊥ := by
      intro hbot
      have h1 : ψ 1 ∈ LinearMap.range ψ := ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at h1
      exact hs₀_ne (by simpa [ψ] using h1)
    have hψ_surj : Function.Surjective ψ := by
      rw [← LinearMap.range_eq_top]
      exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range ψ)).resolve_left hψ_ne
    let m : Ideal A := LinearMap.ker ψ
    have hm_max : m.IsMaximal := by
      rw [← isSimpleModule_quotient_iff_isMaximal]
      exact (LinearEquiv.isSimpleModule_iff
        (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)).mpr hS_simp
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    let eGM : ℂ ≃ₐ[ℂ] (A ⧸ m) :=
      NormedRing.algEquivComplexOfComplete (isUnit_iff_ne_zero (G₀ := A ⧸ m))
    have hlen_m : Module.length ℂ (A ⧸ m) = 1 := by
      rw [(eGM.symm.toLinearEquiv).length_eq, Module.length_eq_finrank ℂ ℂ,
        Module.finrank_self, Nat.cast_one]
    have hlen_S : Module.length ℂ S = 1 := by
      rw [← ((LinearMap.quotKerEquivOfSurjective ψ hψ_surj).restrictScalars ℂ).length_eq, hlen_m]
    let I' : Ideal A := Submodule.comap I.mkQ S
    let e' : (A ⧸ I') ≃ₗ[A] ((A ⧸ I) ⧸ S) :=
      (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
        (LinearMap.quotKerEquivOfSurjective (S.mkQ.comp I.mkQ)
          (S.mkQ_surjective.comp I.mkQ_surjective))
    have hexA := Module.length_eq_add_of_exact S.subtype S.mkQ
      S.injective_subtype S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
    rw [hk, @Module.length_eq_one A _ _ _ _ hS_simp, ← e'.length_eq] at hexA
    have h1 : (1 : ℕ∞) + Module.length A (A ⧸ I') = 1 + (k : ℕ∞) := by
      simpa [add_comm] using hexA.symm
    have hlenI' : Module.length A (A ⧸ I') = (k : ℕ∞) :=
      WithTop.add_left_cancel (WithTop.coe_ne_top : ((1 : ℕ) : WithTop ℕ) ≠ ⊤) h1
    have hlenI'_C : Module.length ℂ ((A ⧸ I) ⧸ S) = (k : ℕ∞) := by
      rw [← (e'.restrictScalars ℂ).length_eq]
      exact ih I' hlenI'
    have hexC := Module.length_eq_add_of_exact (S.restrictScalars ℂ).subtype
      (S.restrictScalars ℂ).mkQ (S.restrictScalars ℂ).injective_subtype
      (S.restrictScalars ℂ).mkQ_surjective
      (LinearMap.exact_subtype_mkQ (S.restrictScalars ℂ))
    have hlen_S' : Module.length ℂ ↥(Submodule.restrictScalars ℂ S) = 1 := hlen_S
    have hlenI'_C' : Module.length ℂ ((A ⧸ I) ⧸ Submodule.restrictScalars ℂ S) = (k : ℕ∞) :=
      hlenI'_C
    rw [hexC, hlen_S', hlenI'_C', add_comm]
    rfl

omit [CompleteSpace A] in
private theorem length_ideal_lt_top_of_length_complex_lt_top (I : Ideal A)
    (hC : Module.length ℂ (A ⧸ I) < ⊤) :
    Module.length A (A ⧸ I) < ⊤ := by
  have hflC : IsFiniteLength ℂ (A ⧸ I) := Module.length_ne_top_iff.mp hC.ne
  obtain ⟨hNoethC, hArtC⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hflC
  have hNoethA : IsNoetherian A (A ⧸ I) :=
    isNoetherian_iff.mpr
      (InvImage.wf (Submodule.restrictScalars ℂ)
        ((@isNoetherian_iff ℂ (A ⧸ I) _ _).mp hNoethC))
  have hArtA : IsArtinian A (A ⧸ I) :=
    InvImage.wf (Submodule.restrictScalars ℂ) hArtC
  have hflA : IsFiniteLength A (A ⧸ I) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoethA, hArtA⟩
  exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr hflA)

private noncomputable def quotRestrictScalarsEquiv (I : Ideal A) :
    (A ⧸ I.restrictScalars ℂ) ≃ₗ[ℂ] (A ⧸ I) where
  toFun u := Quotient.liftOn' u I.mkQ fun _ _ hxy ↦
    (Submodule.Quotient.eq I).mpr ((Submodule.quotientRel_def (I.restrictScalars ℂ)).mp hxy)
  map_add' u v := by
    obtain ⟨x, rfl⟩ := (I.restrictScalars ℂ).mkQ_surjective u
    obtain ⟨y, rfl⟩ := (I.restrictScalars ℂ).mkQ_surjective v
    exact map_add I.mkQ x y
  map_smul' c u := by
    obtain ⟨x, rfl⟩ := (I.restrictScalars ℂ).mkQ_surjective u
    change I.mkQ (c • x) = c • I.mkQ x
    rw [← algebraMap_smul A c x, map_smul, algebraMap_smul]
  invFun u := Quotient.liftOn' u (I.restrictScalars ℂ).mkQ fun _ _ hxy ↦
    (Submodule.Quotient.eq (I.restrictScalars ℂ)).mpr ((Submodule.quotientRel_def I).mp hxy)
  left_inv u := by obtain ⟨x, rfl⟩ := (I.restrictScalars ℂ).mkQ_surjective u; rfl
  right_inv u := by obtain ⟨x, rfl⟩ := I.mkQ_surjective u; rfl

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem xiR_eq_xiL_comm (a : A) : xiR a = xiL a := by
  rw [xiR_def, rightXi_def, xiL_def, xi_def]
  let Ra : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {a}
  let La : Ideal A := Ideal.span {a}
  have hset : (Ra : Set A) = (La : Set A) := by
    ext x
    simp only [SetLike.mem_coe, Ra, La, mem_rightSpan_singleton_iff, mem_ideal_span_singleton_iff,
      mul_comm]
  let σ : Aᵐᵒᵖ →+* A :=
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun x y ↦ by
        rw [MulOpposite.unop_mul, mul_comm]
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let φ : (A ⧸ Ra) →ₛₗ[σ] (A ⧸ La) :=
    { toFun := fun u ↦ Quotient.liftOn' u (fun x ↦ La.mkQ x) fun x y hxy ↦ by
        rw [Submodule.quotientRel_def] at hxy
        simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact (Set.ext_iff.mp hset (x - y)).mp hxy
      map_add' := fun u v ↦ by
        obtain ⟨x, rfl⟩ := Ra.mkQ_surjective u
        obtain ⟨y, rfl⟩ := Ra.mkQ_surjective v
        exact map_add La.mkQ x y
      map_smul' := fun r u ↦ by
        obtain ⟨x, rfl⟩ := Ra.mkQ_surjective u
        change La.mkQ (r • x) = r.unop • La.mkQ x
        rw [← map_smul, MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_comm] }
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ra.mkQ_surjective u
      obtain ⟨y, rfl⟩ := Ra.mkQ_surjective v
      change La.mkQ x = La.mkQ y at huv
      simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at huv ⊢
      exact (Set.ext_iff.mp hset (x - y)).mpr huv
    · obtain ⟨x, rfl⟩ := La.mkQ_surjective q
      exact ⟨Ra.mkQ x, rfl⟩
  have : RingHomSurjective σ := ⟨fun x ↦ ⟨MulOpposite.op x, rfl⟩⟩
  exact LinearMap.length_eq_of_bijective φ hbij

/-- Continuous right-multiplication operator $x \mapsto x a$ on a commutative unital complex
Banach algebra. -/
noncomputable def mulRightCLM (a : A) : A →L[ℂ] A :=
  ((LinearMap.mulRight A a).restrictScalars ℂ).mkContinuous ‖a‖
    fun x ↦ (norm_mul_le x a).trans_eq (mul_comm _ _)

/-- In a commutative unital complex Banach algebra `A`, an element `a : A` is weak-Fredholm iff
the right-multiplication operator `mulRightCLM a : A →L[ℂ] A` has closed range of finite
codimension (`HasClosedFiniteCoker`). -/
theorem isWeakFredholm_iff_hasClosedFiniteCoker_mulRight (a : A) :
    IsWeakFredholm a ↔ (mulRightCLM a).HasClosedFiniteCoker := by
  let La : Ideal A := Ideal.span {a}
  let Ma : A →L[ℂ] A := mulRightCLM a
  have hrange : Ma.range = La.restrictScalars ℂ := by
    ext x
    exact mem_ideal_span_singleton_iff.symm
  let eQuot : (A ⧸ Ma.range) ≃ₗ[ℂ] (A ⧸ La) :=
    (Submodule.quotEquivOfEq Ma.range (La.restrictScalars ℂ) hrange).trans
      (quotRestrictScalarsEquiv La)
  rw [ContinuousLinearMap.hasClosedFiniteCoker_iff_cofg_range, Submodule.CoFG,
    isWeakFredholm_iff, isWeakPlusFredholm_iff, isWeakMinusFredholm_iff,
    xiR_eq_xiL_comm, and_self, xiL_def, xi_def]
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    have hlenC : Module.length ℂ (A ⧸ La) < ⊤ := by
      rw [length_complex_eq_length_ideal_of_eq k La hk.symm]
      exact WithTop.coe_lt_top k
    have hflC : IsFiniteLength ℂ (A ⧸ La) := Module.length_ne_top_iff.mp hlenC.ne
    have hfinLa : Module.Finite ℂ (A ⧸ La) :=
      Module.finite_def.mpr ((isFiniteLength_iff_isNoetherian_isArtinian.mp hflC).1.noetherian ⊤)
    exact Module.Finite.equiv eQuot.symm
  · intro hfin
    have : Module.Finite ℂ (A ⧸ La) := Module.Finite.equiv eQuot
    have hflC : IsFiniteLength ℂ (A ⧸ La) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hlenC : Module.length ℂ (A ⧸ La) < ⊤ :=
      lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr hflC)
    exact length_ideal_lt_top_of_length_complex_lt_top La hlenC

/-- In a commutative unital complex Banach algebra, `xiL a = (mulRightCLM a).deficiency`. -/
theorem xiL_eq_deficiency_mulRight (a : A) :
    xiL a = (mulRightCLM a).deficiency := by
  let La : Ideal A := Ideal.span {a}
  let Ma : A →L[ℂ] A := mulRightCLM a
  have hrange : Ma.range = La.restrictScalars ℂ := by
    ext x
    exact mem_ideal_span_singleton_iff.symm
  let eQuot : (A ⧸ Ma.range) ≃ₗ[ℂ] (A ⧸ La) :=
    (Submodule.quotEquivOfEq Ma.range (La.restrictScalars ℂ) hrange).trans
      (quotRestrictScalarsEquiv La)
  have hdef : Ma.deficiency = Module.length ℂ (A ⧸ La) := by
    rw [ContinuousLinearMap.deficiency_def, LinearMap.deficiency_def, eQuot.rank_eq,
      ← Module.length_eq_rank]
  rw [hdef, xiL_def, xi_def]
  by_cases htop : Module.length A (A ⧸ La) = ⊤
  · rw [htop]
    by_contra hne
    have hlt : Module.length ℂ (A ⧸ La) < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hne h.symm
    exact (length_ideal_lt_top_of_length_complex_lt_top La hlt).ne htop
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hk, length_complex_eq_length_ideal_of_eq k La hk.symm]
    rfl

/-- Right-ideal counterpart of `xiL_eq_deficiency_mulRight`. -/
theorem xiR_eq_deficiency_mulRight (a : A) :
    xiR a = (mulRightCLM a).deficiency := by
  rw [xiR_eq_xiL_comm, xiL_eq_deficiency_mulRight]

end CommBanachExample

end

end Papers.arxiv_2404_09224
