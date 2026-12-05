module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2401_02751.CategoryA
public import Papers.arxiv_2401_02751.PolynomialType

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.Quotient
import Papers.arxiv_2401_02751.HilbertSerre
import Papers.arxiv_2401_02751.QuasiFinite
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Local-Base Hilbert–Serre Bridge and Finite Filtration Lemmas (Sections 5 & 6)

This module provides two foundational bridges used in **Theorem 5.2** (`\label{amao}`) and
**Theorem 6.1(3)** (`\label{main-body}`) of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`):

1. **Finite decreasing filtration lemmas** (`associatedPrimes_filtration_subset`,
   `length_filtration_eq_sum`): for any decreasing sequence of `A`-submodules
   `F 0 ≥ F 1 ≥ ⋯ ≥ F m` of `W` with `F 0 = ⊤`, `Ass_A(W ⧸ F m)` is contained in the union of
   `Ass_A(F i ⧸ F (i + 1))` over `i < m`, and `ℓ_A(W ⧸ F m) = ∑_{i < m} ℓ_A(F i ⧸ F (i + 1))`.
2. **Local-to-Artinian Hilbert–Serre reduction** (`hilbertPoly_inGMod_of_finiteLength`): if
   `(A, 𝔪)` is a Noetherian local ring, `ℬ` is a standard graded `A`-algebra, and `E ∈ gmod(ℬ)`
   satisfies `ℓ_A(ℰ n) < ∞` for all `n ∈ ℤ`, then `n ↦ ℓ_A(ℰ n)` is of polynomial type with
   dimension bound `ringKrullDim B` (`deg ≤ dim B - 1`), proved by reducing `A` modulo the
   annihilator of the finite-length generator components to an Artinian local quotient ring and
   applying Bruns–Herzog Theorem 4.1.3 (`hilbertPoly_gradedModule_of_artinian`).

## Source correspondence

* `main.tex`:
  * Section 5 (lines 582–596): finite filtration on `N_{j-1} ⧸ M_{j-1}` and Hilbert–Serre bound.
  * Section 6 (line 636): reduction of `gmod(ℛ)` with finite-length pieces over local `A` to an
    Artinian local base.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Forward index shift for `IsPolynomialType` and `IsPolynomialTypeOfDimBound` -/

/-- Forward shifting `n ↦ f (n + k)` preserves `IsPolynomialType`. -/
theorem IsPolynomialType.shift_add {f : ℕ → ℕ} (k : ℕ) (hf : IsPolynomialType f) :
    IsPolynomialType (fun n ↦ f (n + k)) := by
  obtain ⟨P, n₀, hP⟩ := (isPolynomialType_iff f).mp hf
  refine (isPolynomialType_iff _).mpr
    ⟨P.comp (Polynomial.X + Polynomial.C (k : ℚ)), n₀, fun n hn ↦ ?_⟩
  rw [hP (n + k) (by omega)]
  simp [Polynomial.eval_comp, Nat.cast_add]

/-- Forward shifting `n ↦ f (n + k)` preserves `IsPolynomialTypeOfDimBound`. -/
theorem IsPolynomialTypeOfDimBound.shift_add {d : WithBot ℕ∞} {f : ℕ → ℕ} (k : ℕ)
    (hf : IsPolynomialTypeOfDimBound d f) :
    IsPolynomialTypeOfDimBound d (fun n ↦ f (n + k)) := by
  obtain ⟨P, n₀, hP, hdeg⟩ := (isPolynomialTypeOfDimBound_iff d f).mp hf
  let Q : Polynomial ℚ := P.comp (Polynomial.X + Polynomial.C (k : ℚ))
  refine (isPolynomialTypeOfDimBound_iff d _).mpr ⟨Q, n₀, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hP (n + k) (by omega)]
    simp [Q, Polynomial.eval_comp, Nat.cast_add]
  · have hP_ne : P ≠ 0 := by rintro rfl; simp [Q] at hm
    have hm_le_Q : m ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hm
    have hlin_deg : (Polynomial.X + Polynomial.C (k : ℚ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    have hQ_le_P : Q.natDegree ≤ P.natDegree := by
      calc Q.natDegree ≤ P.natDegree * (Polynomial.X + Polynomial.C (k : ℚ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left P.natDegree hlin_deg
        _ = P.natDegree := mul_one _
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hm_le : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ((P.natDegree + 1 : ℕ) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    exact hm_le.trans (hdeg P.natDegree hlead)

/-! ### Finite decreasing submodule filtrations -/

section Filtration

/-- The `i`-th successive quotient `F i ⧸ F (i + 1)` of an `ℕ`-indexed submodule sequence `F`. -/
abbrev filtrationStepQuot {A W : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    (F : ℕ → Submodule A W) (i : ℕ) : Type u :=
  ↥(F i) ⧸ (F (i + 1)).comap (F i).subtype

private lemma antitone_of_succ_le {α : Type*} [Preorder α] {F : ℕ → α}
    (h : ∀ i : ℕ, F (i + 1) ≤ F i) : ∀ {a b : ℕ}, a ≤ b → F b ≤ F a := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih => exact (h (a + k)).trans (ih (Nat.le_add_right a k))

private lemma filtration_step_exact {A W : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    (F : ℕ → Submodule A W) (hF : ∀ i : ℕ, F (i + 1) ≤ F i) (m : ℕ) :
    ∃ (ι : filtrationStepQuot F m →ₗ[A] (↥(F 0) ⧸ (F (m + 1)).comap (F 0).subtype))
      (π : (↥(F 0) ⧸ (F (m + 1)).comap (F 0).subtype) →ₗ[A] (↥(F 0) ⧸ (F m).comap (F 0).subtype)),
      Function.Injective ι ∧ Function.Surjective π ∧ Function.Exact ι π := by
  have hm0 : F m ≤ F 0 := antitone_of_succ_le hF (Nat.zero_le m)
  let inc : ↥(F m) →ₗ[A] ↥(F 0) := Submodule.inclusion hm0
  have hcomap_le : (F (m + 1)).comap (F m).subtype ≤
      ((F (m + 1)).comap (F 0).subtype).comap inc := fun _ hx ↦ hx
  let ι := ((F (m + 1)).comap (F m).subtype).mapQ ((F (m + 1)).comap (F 0).subtype) inc hcomap_le
  let π := Submodule.factor (Submodule.comap_mono (f := (F 0).subtype) (hF m))
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    have heq : ((F (m + 1)).comap (F 0).subtype).comap inc = (F (m + 1)).comap (F m).subtype := rfl
    rw [heq]
    exact Submodule.mkQ_map_self _
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.mkQ _ x, rfl⟩
  have hex : Function.Exact ι π := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.mkQ ((F m).comap (F 0).subtype) x = 0 ↔
      ∃ p, ι p = Submodule.mkQ ((F (m + 1)).comap (F 0).subtype) x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨fun hxm ↦ ⟨Submodule.mkQ _ ⟨x.1, hxm⟩, rfl⟩, ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
    have hdiff : inc y - x ∈ (F (m + 1)).comap (F 0).subtype := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
      exact hp
    have hyx : y.1 - x.1 ∈ F m := hF m hdiff
    have hx_eq : x.1 = y.1 - (y.1 - x.1) := by abel
    rw [Submodule.subtype_apply, hx_eq]
    exact (F m).sub_mem y.2 hyx
  exact ⟨ι, π, hι_inj, hπ_surj, hex⟩

/-- Associated primes of `W ⧸ F m` lie in the union of the associated primes of the successive
quotients `F i ⧸ F (i + 1)` (`i < m`) when `F 0 = ⊤`. -/
theorem associatedPrimes_filtration_subset {A W : Type u} [CommRing A] [AddCommGroup W]
    [Module A W] (F : ℕ → Submodule A W) (hF₀ : F 0 = ⊤) (hF : ∀ i : ℕ, F (i + 1) ≤ F i)
    (m : ℕ) :
    associatedPrimes A (W ⧸ F m) ⊆ ⋃ i : Fin m, associatedPrimes A (filtrationStepQuot F i) := by
  have h0_sub : ∀ k : ℕ,
      associatedPrimes A (↥(F 0) ⧸ (F k).comap (F 0).subtype) ⊆
        ⋃ i : Fin k, associatedPrimes A (filtrationStepQuot F i) := by
    intro k
    induction k with
    | zero =>
      have htop : (F 0).comap (F 0).subtype = ⊤ := by ext x; simp
      have : Subsingleton (↥(F 0) ⧸ (F 0).comap (F 0).subtype) := by
        rw [htop]; infer_instance
      rw [associatedPrimes.eq_empty_of_subsingleton]
      exact Set.empty_subset _
    | succ k ih =>
      obtain ⟨ι, π, hι_inj, _, hex⟩ := filtration_step_exact F hF k
      intro P hP
      rcases associatedPrimes.subset_union_of_exact hι_inj hex hP with hP_step | hP_prev
      · exact Set.mem_iUnion.mpr ⟨Fin.last k, hP_step⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ih hP_prev)
        exact Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩
  let eqvTop : ↥(F 0) ≃ₗ[A] W := (LinearEquiv.ofEq (F 0) ⊤ hF₀).trans Submodule.topEquiv
  have hmap_eq : ((F m).comap (F 0).subtype).map eqvTop.toLinearMap = F m := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    refine ⟨fun ⟨x, hxm, hxw⟩ ↦ ?_, fun hwm ↦ ⟨⟨w, hF₀.symm ▸ Submodule.mem_top⟩, hwm, rfl⟩⟩
    have hx_val : x.1 = w := hxw
    rwa [← hx_val]
  let eqvQuot : (↥(F 0) ⧸ (F m).comap (F 0).subtype) ≃ₗ[A] (W ⧸ F m) :=
    Submodule.Quotient.equiv _ (F m) eqvTop hmap_eq
  rw [← LinearEquiv.AssociatedPrimes.eq eqvQuot]
  exact h0_sub m

/-- Length of `W ⧸ F m` equals the sum of the lengths of `F i ⧸ F (i + 1)` (`i < m`) when
`F 0 = ⊤`. -/
theorem length_filtration_eq_sum {A W : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    (F : ℕ → Submodule A W) (hF₀ : F 0 = ⊤) (hF : ∀ i : ℕ, F (i + 1) ≤ F i) (m : ℕ) :
    Module.length A (W ⧸ F m) = ∑ i : Fin m, Module.length A (filtrationStepQuot F i) := by
  have h0_len : ∀ k : ℕ,
      Module.length A (↥(F 0) ⧸ (F k).comap (F 0).subtype) =
        ∑ i : Fin k, Module.length A (filtrationStepQuot F i) := by
    intro k
    induction k with
    | zero =>
      have htop : (F 0).comap (F 0).subtype = ⊤ := by ext x; simp
      have : Subsingleton (↥(F 0) ⧸ (F 0).comap (F 0).subtype) := by
        rw [htop]; infer_instance
      simp [Module.length_eq_zero]
    | succ k ih =>
      obtain ⟨ι, π, hι_inj, hπ_surj, hex⟩ := filtration_step_exact F hF k
      rw [Module.length_eq_add_of_exact ι π hι_inj hπ_surj hex, ih, Fin.sum_univ_castSucc,
        add_comm]
      simp
  let eqvTop : ↥(F 0) ≃ₗ[A] W := (LinearEquiv.ofEq (F 0) ⊤ hF₀).trans Submodule.topEquiv
  have hmap_eq : ((F m).comap (F 0).subtype).map eqvTop.toLinearMap = F m := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    refine ⟨fun ⟨x, hxm, hxw⟩ ↦ ?_, fun hwm ↦ ⟨⟨w, hF₀.symm ▸ Submodule.mem_top⟩, hwm, rfl⟩⟩
    have hx_val : x.1 = w := hxw
    rwa [← hx_val]
  let eqvQuot : (↥(F 0) ⧸ (F m).comap (F 0).subtype) ≃ₗ[A] (W ⧸ F m) :=
    Submodule.Quotient.equiv _ (F m) eqvTop hmap_eq
  rw [← eqvQuot.length_eq, h0_len m]

end Filtration

/-! ### Local-to-Artinian Hilbert–Serre reduction for `gmod(ℬ)` -/

section LocalHilbertSerre

@[ext]
private structure ModOverQuot (E : Type u) where
  val : E

private instance {E : Type u} [AddCommGroup E] : AddCommGroup (ModOverQuot E) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := ModOverQuot.ext (add_assoc _ _ _)
  zero_add _ := ModOverQuot.ext (zero_add _)
  add_zero _ := ModOverQuot.ext (add_zero _)
  nsmul_zero _ := ModOverQuot.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ModOverQuot.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ModOverQuot.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ModOverQuot.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := ModOverQuot.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ModOverQuot.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ModOverQuot.ext (neg_add_cancel _)
  add_comm _ _ := ModOverQuot.ext (add_comm _ _)

private lemma finset_sum_enat_lt_top {α : Type*} (t : Finset α) (f : α → ℕ∞)
    (hf : ∀ x ∈ t, f x < ⊤) : ∑ x ∈ t, f x < ⊤ := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    rw [Finset.sum_cons]
    have h1 := hf a (Finset.mem_cons_self a u)
    have h2 := ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
    cases hfa : f a with
    | top => rw [hfa] at h1; exact absurd rfl h1.ne
    | coe n₁ =>
      cases hsum_u : ∑ x ∈ u, f x with
      | top => rw [hsum_u] at h2; exact absurd rfl h2.ne
      | coe n₂ =>
        change (n₁ : ℕ∞) + (n₂ : ℕ∞) < ⊤
        rw [← Nat.cast_add]
        exact WithTop.coe_lt_top (n₁ + n₂)

/-- **Local-base Hilbert–Serre theorem** (Section 6, line 636; Section 5, line 595):
If `(A, 𝔪)` is a Noetherian local ring, `ℬ` is a standard graded `A`-algebra, and `E ∈ gmod(ℬ)`
has `ℓ_A(ℰ n) < ∞` for all `n ∈ ℤ`, then `n ↦ ℓ_A(ℰ n)` is of polynomial type with dimension bound
`ringKrullDim B` (`deg ≤ dim B - 1`). -/
theorem hilbertPoly_inGMod_of_finiteLength {A B E : Type u}
    [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B]
    {ℬ : ℕ → Submodule A B} [GradedAlgebra ℬ] [hBG : IsStandardGraded A ℬ]
    [AddCommGroup E] [Module B E] [Module A E] [IsScalarTower A B E]
    {ℰ : ℤ → Submodule A E} (hE : InGMod ℬ ℰ)
    (hfl : ∀ n : ℤ, IsFiniteLength A (ℰ n)) :
    IsPolynomialTypeOfDimBound (ringKrullDim B)
      (fun n : ℕ ↦ (Module.length A (ℰ (n : ℤ))).toNat) := by
  classical
  let _ := hE.isGradedMod
  let _ := hE.isGradedMod.decomposition
  have := hE.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := E)
  let D_set : Finset ℤ := s.biUnion fun g ↦ (DirectSum.decompose ℰ g).support
  let V := ∀ d : D_set, ℰ d.1
  have hfin_d : ∀ d : D_set, Module.Finite A (ℰ d.1) := fun d ↦ hE.moduleFinite_grade d.1
  have : Module.Finite A V := inferInstance
  have hlen_V_lt : Module.length A V < ⊤ := by
    rw [Module.length_pi_of_fintype]
    exact finset_sum_enat_lt_top Finset.univ (fun d : D_set ↦ Module.length A (ℰ d.1))
      fun d _ ↦ (Module.length_ne_top_iff.mpr (hfl d.1)).lt_top
  let J₀ : Ideal A := Module.annihilator A V
  have hJ₀_ann : ∀ a ∈ J₀, ∀ x : E, a • x = 0 := by
    intro a ha
    have haV := Module.mem_annihilator.mp ha
    have ha_gen : ∀ g ∈ s, a • g = 0 := by
      intro g hg
      conv_lhs => rw [← DirectSum.sum_support_decompose ℰ g, Finset.smul_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd_mem : d ∈ D_set := Finset.mem_biUnion.mpr ⟨g, hg, hd⟩
      let v₀ : V := fun m ↦ DirectSum.decompose ℰ g m.1
      have hv₀ : a • v₀ = 0 := haV v₀
      exact congrArg Subtype.val (congrFun hv₀ ⟨d, hd_mem⟩)
    intro x
    have hx_top : x ∈ Submodule.span B (s : Set E) := hs ▸ Submodule.mem_top
    induction hx_top using Submodule.span_induction with
    | mem g hg => exact ha_gen g hg
    | zero => exact smul_zero a
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
    | smul b x' _ ih' =>
      rw [← algebraMap_smul B a (b • x'), smul_comm, algebraMap_smul, ih', smul_zero]
  by_cases hJ₀_top : J₀ = ⊤
  · refine IsPolynomialTypeOfDimBound.of_eventually_zero (ringKrullDim B) ⟨0, fun n _ ↦ ?_⟩
    have h1 : (1 : A) ∈ J₀ := hJ₀_top ▸ Submodule.mem_top
    have : Subsingleton (ℰ (n : ℤ)) :=
      ⟨fun x y ↦ Subtype.ext (by
        rw [← one_smul A x.1, ← one_smul A y.1, hJ₀_ann 1 h1 x.1, hJ₀_ann 1 h1 y.1])⟩
    simp [Module.length_eq_zero]
  · let A' := A ⧸ J₀
    have : Nontrivial A' := Submodule.Quotient.nontrivial_iff.mpr hJ₀_top
    have : IsLocalRing A' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective
    -- Prove `IsArtinianRing A'` via `Module.length` embedding `A' ↪ V^k`
    obtain ⟨k, pV, hpV⟩ := Module.Finite.exists_fin' A V
    let genV : Fin k → V := fun i ↦ pV (Pi.single i 1)
    let emb_raw : A →ₗ[A] (Fin k → V) :=
      { toFun a i := a • genV i
        map_add' a₁ a₂ := funext fun i ↦ add_smul a₁ a₂ (genV i)
        map_smul' c a := funext fun i ↦ mul_smul c a (genV i) }
    have hker_emb : LinearMap.ker emb_raw = J₀ := by
      ext a
      rw [LinearMap.mem_ker, Module.mem_annihilator]
      refine ⟨fun ha v ↦ ?_, fun ha ↦ funext fun i ↦ ha (genV i)⟩
      obtain ⟨w, rfl⟩ := hpV v
      have hw : w = ∑ i : Fin k, w i • Pi.single i 1 := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hai : a • pV (Pi.single i 1) = 0 := congrFun ha i
      rw [map_smul, smul_comm, hai, smul_zero]
    let embA : A' →ₗ[A] (Fin k → V) := J₀.liftQ emb_raw hker_emb.ge
    have hemb_inj : Function.Injective embA := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
      exact hker_emb.le
    have hlen_Vk_lt : Module.length A (Fin k → V) < ⊤ := by
      rw [Module.length_pi_of_fintype]
      exact finset_sum_enat_lt_top Finset.univ (fun _ : Fin k ↦ Module.length A V)
        fun _ _ ↦ hlen_V_lt
    have hlen_A'_A : Module.length A A' < ⊤ :=
      (Module.length_le_of_injective embA hemb_inj).trans_lt hlen_Vk_lt
    have hlen_A'_self : Module.length A' A' ≠ ⊤ := by
      rw [← Module.length_eq_of_surjective (S := A) (R := A') (M := A')
        Ideal.Quotient.mk_surjective]
      exact hlen_A'_A.ne
    have : IsArtinianRing A' :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (Module.length_ne_top_iff.mp hlen_A'_self)).2
    -- Quotient `B` by the homogeneous ideal `I₀ = J₀.map (algebraMap A B)`
    let I₀ : Ideal B := J₀.map (algebraMap A B)
    have hI₀_hom : I₀.IsHomogeneous ℬ := by
      change (Ideal.span (algebraMap A B '' (J₀ : Set A))).IsHomogeneous ℬ
      refine Ideal.homogeneous_span _ _ fun x hx ↦ ?_
      rcases hx with ⟨a, _, rfl⟩
      refine ⟨0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem
    let B' := B ⧸ I₀
    let algA'B' : A' →+* B' :=
      Ideal.Quotient.lift J₀ ((Ideal.Quotient.mk I₀).comp (algebraMap A B)) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ ha)
    let _ : Algebra A' B' := algA'B'.toAlgebra
    have : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
    let ℬ_A : ℕ → Submodule A B' := TauCeti.GradedAlgebra.quotientPiece ℬ I₀
    let _ : GradedAlgebra ℬ_A := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ℬ I₀ hI₀_hom
    let ℬ' : ℕ → Submodule A' B' := fun m ↦
      { carrier := (ℬ_A m : Set B')
        add_mem' := (ℬ_A m).add_mem
        zero_mem' := (ℬ_A m).zero_mem
        smul_mem' := fun q {x} hx ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change (algebraMap A A' a) • x ∈ ℬ_A m
          rw [algebraMap_smul]
          exact (ℬ_A m).smul_mem a hx }
    let _ : SetLike.GradedMonoid ℬ' :=
      { one_mem := SetLike.GradedOne.one_mem (A := ℬ_A)
        mul_mem := fun _ _ _ _ hx hy ↦ SetLike.GradedMul.mul_mem (A := ℬ_A) hx hy }
    have hInt_B' : DirectSum.IsInternal ℬ' := by
      have hInt_A := TauCeti.GradedAlgebra.isInternal_quotientPiece ℬ I₀ hI₀_hom
      refine ⟨fun x y hxy ↦ ?_, fun b' ↦ ?_⟩
      · let castDS : (⨁ m, ℬ' m) →+ (⨁ m, ℬ_A m) :=
          DirectSum.toAddMonoid fun m ↦
            (DirectSum.lof A ℕ (fun j ↦ ℬ_A j) m).toAddMonoidHom.comp
              { toFun := fun z ↦ ⟨z.1, z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hcoe : ∀ w : ⨁ m, ℬ' m,
            DirectSum.coeAddMonoidHom ℬ_A (castDS w) = DirectSum.coeAddMonoidHom ℬ' w := by
          intro w
          induction w using DirectSum.induction_on with
          | zero => simp
          | of m z => simp [castDS, DirectSum.lof_eq_of]
          | add u v hu hv => simp [hu, hv]
        have hinj_cast : Function.Injective castDS := by
          intro u v huv
          ext m
          have hm := congrArg (fun z : ⨁ k, ℬ_A k ↦ (z m : B')) huv
          have eval_m : ∀ w : ⨁ k, ℬ' k, ((castDS w) m : B') = (w m : B') := by
            intro w
            induction w using DirectSum.induction_on with
            | zero => simp
            | of k z =>
              by_cases hkm : k = m
              · subst hkm; simp [castDS]
              · simp [castDS, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkm)]
            | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
          rw [eval_m, eval_m] at hm
          exact hm
        apply hinj_cast
        apply hInt_A.1
        change DirectSum.coeAddMonoidHom ℬ_A (castDS x) =
          DirectSum.coeAddMonoidHom ℬ_A (castDS y)
        rw [hcoe, hcoe]
        exact hxy
      · obtain ⟨w, rfl⟩ := hInt_A.2 b'
        let uncastDS : (⨁ m, ℬ_A m) →+ (⨁ m, ℬ' m) :=
          DirectSum.toAddMonoid fun m ↦
            (DirectSum.lof A' ℕ (fun j ↦ ℬ' j) m).toAddMonoidHom.comp
              { toFun := fun z ↦ ⟨z.1, z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        refine ⟨uncastDS w, ?_⟩
        induction w using DirectSum.induction_on with
        | zero => simp
        | of m z =>
          change DirectSum.coeAddMonoidHom ℬ' (uncastDS (DirectSum.of (fun k ↦ ℬ_A k) m z)) =
            DirectSum.coeAddMonoidHom ℬ_A (DirectSum.of (fun k ↦ ℬ_A k) m z)
          simp [uncastDS, DirectSum.lof_eq_of]
        | add u v hu hv =>
          change DirectSum.coeAddMonoidHom ℬ' (uncastDS (u + v)) =
            DirectSum.coeAddMonoidHom ℬ_A (u + v)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv
    let _ : GradedAlgebra ℬ' := DirectSum.IsInternal.gradedAlgebra hInt_B'
    have hB'₀ : ∀ x ∈ ℬ' 0, x ∈ (⊥ : Subalgebra A' B') := by
      intro x hx
      rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I₀).mp hx with ⟨b₀, hb₀, rfl⟩
      obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp (hBG.grade_zero_le b₀ hb₀)
      exact Algebra.mem_bot.mpr ⟨Ideal.Quotient.mk J₀ a, rfl⟩
    have hB'₁ : Algebra.adjoin A' (ℬ' 1 : Set B') = ⊤ := by
      rw [eq_top_iff]
      rintro x _
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb_top : b ∈ Algebra.adjoin A (ℬ 1 : Set B) := hBG.adjoin_grade_one ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb_top
      · intro y hy
        exact Algebra.subset_adjoin
          ((TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I₀).mpr ⟨y, hy, rfl⟩)
      · intro a
        change algebraMap A' B' (Ideal.Quotient.mk J₀ a) ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
    have hB'₁_fg : Module.Finite A' (ℬ' 1) := by
      have := hBG.finite_grade_one
      obtain ⟨m₁, p₁, hp₁⟩ := Module.Finite.exists_fin' A (ℬ 1)
      let g₁ : Fin m₁ → ℬ' 1 := fun i ↦
        let y := p₁ (Pi.single i 1)
        ⟨Ideal.Quotient.mk I₀ y.1,
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I₀).mpr ⟨y.1, y.2, rfl⟩⟩
      let q₁ : (Fin m₁ → A') →ₗ[A'] ℬ' 1 :=
        { toFun v := ∑ i : Fin m₁, v i • g₁ i
          map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
          map_smul' c v := by simp [mul_smul, Finset.smul_sum] }
      refine Module.Finite.of_surjective q₁ fun z ↦ ?_
      rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I₀).mp z.2 with ⟨b, hb, hzb⟩
      obtain ⟨w, hw⟩ := hp₁ ⟨b, hb⟩
      refine ⟨fun i ↦ Ideal.Quotient.mk J₀ (w i), Subtype.ext ?_⟩
      have hw_sum : p₁ w = ∑ i : Fin m₁, w i • p₁ (Pi.single i 1) := by
        conv_lhs => rw [show w = ∑ i : Fin m₁, w i • Pi.single i 1 by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul p₁ (w i) _
      have hzb' : Ideal.Quotient.mk I₀ (p₁ w).1 = z.1 := by
        rw [hw]; exact hzb
      rw [← hzb', hw_sum, Submodule.coe_sum, map_sum]
      change (∑ i : Fin m₁, ((Ideal.Quotient.mk J₀ (w i)) • g₁ i : ℬ' 1)).1 = _
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (algebraMap A B (w i)) • Ideal.Quotient.mk I₀ (p₁ (Pi.single i 1)).1 =
        Ideal.Quotient.mk I₀ (w i • (p₁ (Pi.single i 1)).1)
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← Algebra.smul_def]
    -- Descend `E` to `E' = ModOverQuot E` as a graded `B'`-module
    have hI₀_ann : ∀ b ∈ I₀, ∀ x : E, b • x = 0 := by
      intro b hb x
      change b ∈ Ideal.span (algebraMap A B '' (J₀ : Set A)) at hb
      induction hb using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, ha, rfl⟩
        rw [algebraMap_smul]
        exact hJ₀_ann a ha x
      | zero => exact zero_smul B x
      | add b₁ b₂ _ _ ih₁ ih₂ => rw [add_smul, ih₁, ih₂, add_zero]
      | smul c b' _ ih' => rw [smul_eq_mul, mul_smul, ih', smul_zero]
    let E' := ModOverQuot E
    let _ : Module A E' :=
      { smul a x := ⟨a • x.val⟩
        one_smul x := ModOverQuot.ext (one_smul A x.val)
        mul_smul a₁ a₂ x := ModOverQuot.ext (mul_smul a₁ a₂ x.val)
        smul_zero a := ModOverQuot.ext (smul_zero a)
        smul_add a x y := ModOverQuot.ext (smul_add a x.val y.val)
        add_smul a₁ a₂ x := ModOverQuot.ext (add_smul a₁ a₂ x.val)
        zero_smul x := ModOverQuot.ext (zero_smul A x.val) }
    let smulB' : B' → E' → E' := fun q x ↦
      Quotient.liftOn' q (fun b ↦ ⟨b • x.val⟩) fun b₁ b₂ hrel ↦ ModOverQuot.ext (by
        have hdiff : b₁ - b₂ ∈ I₀ := (Submodule.quotientRel_def I₀).mp hrel
        rw [← sub_eq_zero]
        change b₁ • x.val - b₂ • x.val = 0
        rw [← sub_smul]
        exact hI₀_ann (b₁ - b₂) hdiff x.val)
    let _ : Module B' E' :=
      { smul := smulB'
        one_smul x := ModOverQuot.ext (one_smul B x.val)
        mul_smul q₁ q₂ x := by
          obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          exact ModOverQuot.ext (mul_smul b₁ b₂ x.val)
        smul_zero q := by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact ModOverQuot.ext (smul_zero b)
        smul_add q x y := by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact ModOverQuot.ext (smul_add b x.val y.val)
        add_smul q₁ q₂ x := by
          obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          exact ModOverQuot.ext (add_smul b₁ b₂ x.val)
        zero_smul x := ModOverQuot.ext (zero_smul B x.val) }
    let _ : Module A' E' := Module.compHom E' (algebraMap A' B')
    have : IsScalarTower A' B' E' :=
      ⟨fun q₁ q₂ x ↦ by
        change smulB' (algebraMap A' B' q₁ * q₂) x = smulB' (algebraMap A' B' q₁) (smulB' q₂ x)
        exact mul_smul (algebraMap A' B' q₁) q₂ x⟩
    have : IsScalarTower A A' E' :=
      ⟨fun a q x ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hac : a • (Ideal.Quotient.mk J₀ c) = Ideal.Quotient.mk J₀ (a * c) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        rw [hac]
        exact ModOverQuot.ext (by
          change algebraMap A B (a * c) • x.val = a • (algebraMap A B c • x.val)
          rw [map_mul, mul_smul, algebraMap_smul])⟩
    let ℰ' : ℤ → Submodule A' E' := fun n ↦
      { carrier := { x : E' | x.val ∈ ℰ n }
        add_mem' := fun hx hy ↦ (ℰ n).add_mem hx hy
        zero_mem' := (ℰ n).zero_mem
        smul_mem' := fun q {x} hx ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change (algebraMap A B a) • x.val ∈ ℰ n
          rw [algebraMap_smul]
          exact (ℰ n).smul_mem a hx }
    have hInt_ℰ' : DirectSum.IsInternal ℰ' := by
      have hInt_E := hE.isGradedMod.isInternal
      refine ⟨fun x y hxy ↦ ?_, fun e' ↦ ?_⟩
      · let castE : (⨁ n, ℰ' n) →+ (⨁ n, ℰ n) :=
          DirectSum.toAddMonoid fun n ↦
            (DirectSum.lof A ℤ (fun k ↦ ℰ k) n).toAddMonoidHom.comp
              { toFun := fun z ↦ ⟨z.1.val, z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hcoe : ∀ w : ⨁ n, ℰ' n,
            DirectSum.coeAddMonoidHom ℰ (castE w) = (DirectSum.coeAddMonoidHom ℰ' w).val := by
          intro w
          induction w using DirectSum.induction_on with
          | zero => rfl
          | of n z => simp [castE, DirectSum.lof_eq_of]
          | add u v hu hv =>
            rw [map_add, map_add, map_add]
            exact congrArg₂ (· + ·) hu hv
        have hinj_cast : Function.Injective castE := by
          intro u v huv
          ext n
          have hn := congrArg (fun z : ⨁ k, ℰ k ↦ (z n : E)) huv
          have eval_n : ∀ w : ⨁ k, ℰ' k, ((castE w) n : E) = ((w n : ℰ' n) : E').val := by
            intro w
            induction w using DirectSum.induction_on with
            | zero => rfl
            | of k z =>
              by_cases hkn : k = n
              · subst hkn; simp [castE]
              · simp [castE, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]; rfl
            | add u₁ u₂ h₁ h₂ =>
              rw [map_add]
              change ((castE u₁) n : E) + ((castE u₂) n : E) = ((u₁ n).1).val + ((u₂ n).1).val
              exact congrArg₂ (· + ·) h₁ h₂
          rwa [eval_n, eval_n] at hn
        apply hinj_cast
        apply hInt_E.1
        rw [hcoe, hcoe, hxy]
      · obtain ⟨w, hw⟩ := hInt_E.2 e'.val
        let uncastE : (⨁ n, ℰ n) →+ (⨁ n, ℰ' n) :=
          DirectSum.toAddMonoid fun n ↦
            (DirectSum.lof A' ℤ (fun k ↦ ℰ' k) n).toAddMonoidHom.comp
              { toFun := fun z ↦ ⟨⟨z.1⟩, z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hcoeE : ∀ w' : ⨁ n, ℰ n,
            (DirectSum.coeAddMonoidHom ℰ' (uncastE w')).val = DirectSum.coeAddMonoidHom ℰ w' := by
          intro w'
          induction w' using DirectSum.induction_on with
          | zero => rfl
          | of n z =>
            change (DirectSum.coeAddMonoidHom ℰ' (uncastE (DirectSum.of (fun k ↦ ℰ k) n z))).val =
              DirectSum.coeAddMonoidHom ℰ (DirectSum.of (fun k ↦ ℰ k) n z)
            simp [uncastE, DirectSum.lof_eq_of]
          | add u v hu hv =>
            rw [map_add, map_add, map_add]
            exact congrArg₂ (· + ·) hu hv
        exact ⟨uncastE w, ModOverQuot.ext ((hcoeE w).trans hw)⟩
    let _ : DirectSum.Decomposition ℰ' := hInt_ℰ'.chooseDecomposition
    have : SetLike.GradedSMul ℬ' ℰ' :=
      { smul_mem := fun m n q x hq hx ↦ by
          rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I₀).mp hq with ⟨b, hb, rfl⟩
          exact hE.isGradedMod.graded_smul.smul_mem hb hx }
    have : Module.Finite B' E' := by
      obtain ⟨mE, pE, hpE⟩ := Module.Finite.exists_fin' B E
      let qE : (Fin mE → B') →ₗ[B'] E' :=
        { toFun v := ∑ i : Fin mE, v i • ⟨pE (Pi.single i 1)⟩
          map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
          map_smul' c v := by simp [mul_smul, Finset.smul_sum] }
      refine Module.Finite.of_surjective qE fun x ↦ ?_
      obtain ⟨w, hw⟩ := hpE x.val
      refine ⟨fun i ↦ Ideal.Quotient.mk I₀ (w i), ModOverQuot.ext ?_⟩
      have hw_sum : pE w = ∑ i : Fin mE, w i • pE (Pi.single i 1) := by
        conv_lhs => rw [show w = ∑ i : Fin mE, w i • Pi.single i 1 by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul pE (w i) _
      rw [← hw, hw_sum]
      have hval_sum : ∀ t : Finset (Fin mE),
          (∑ i ∈ t, (Ideal.Quotient.mk I₀ (w i) • (⟨pE (Pi.single i 1)⟩ : E'))).val =
            ∑ i ∈ t, w i • pE (Pi.single i 1) :=
        Finset.induction (by rfl) fun i t hi ih ↦ by
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congrArg (w i • pE (Pi.single i 1) + ·) ih
      exact hval_sum Finset.univ
    have hHS := (hilbertPoly_gradedModule_of_artinian ℬ' hB'₀ hB'₁ hB'₁_fg ℰ').2.2.2
    have hlen_eq : ∀ n : ℤ, Module.length A' (ℰ' n) = Module.length A (ℰ n) := by
      intro n
      have : IsScalarTower A A' (ℰ' n) :=
        ⟨fun a q z ↦ Subtype.ext (smul_assoc a q z.1)⟩
      rw [← Module.length_eq_of_surjective (S := A) (R := A') (M := ℰ' n)
        Ideal.Quotient.mk_surjective]
      let eqv_n : ℰ' n ≃ₗ[A] ℰ n :=
        { toFun z := ⟨z.1.val, z.2⟩
          invFun z := ⟨⟨z.1⟩, z.2⟩
          left_inv _ := rfl
          right_inv _ := rfl
          map_add' _ _ := rfl
          map_smul' a z := Subtype.ext (by
            change ((a • z.1 : E').val) = a • z.1.val
            rfl) }
      exact eqv_n.length_eq
    refine (hHS.mono (ringKrullDim_quotient_le I₀)).of_eventually_eq ⟨0, fun n _ ↦ ?_⟩
    rw [hlen_eq (n : ℤ)]

end LocalHilbertSerre

end Papers.arxiv_2401_02751
