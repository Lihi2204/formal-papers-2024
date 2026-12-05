module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Brzeziński, Jan Stevens, "On
   unsolvable equations of prime degree", arXiv:2406.14221, https://arxiv.org/abs/2406.14221v3,
   DOI: https://doi.org/10.1080/00029890.2026.2660614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14221.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Conjugation-Invariant Prime-Degree Radical Chains and Real Roots

This module formalizes the prime-exponent refinement of radical towers, the properties of the
positive real norm radical `radNorm q a`, the construction of conjugation-invariant prime-degree
radical chains together with extraction of the first step making an irreducible polynomial
reducible, and the existence of a real root for odd-degree polynomials with real coefficients.

## Main declarations

- `exists_prime_radical_tower_of_isRadicalStep`,
  `exists_prime_radical_tower_of_isRadicalTower`: refinement of simple radical steps and radical
  towers into chains of prime-degree simple radical steps (`IsPrimeRadicalTowerChain`).
- `radNorm_pow_eq`, `ofReal_radNorm_pow_eq`, `ofReal_radNorm_pow_mem`,
  `radNorm_eq_normSq`, `ofReal_radNorm_eq_mul_star`, `ofReal_radNorm_mem_adjoin_pair`,
  `ofReal_radNorm_mem_of_exists_root`, `ofReal_radNorm_mem_of_reducible`,
  `star_eq_radNorm_div`: properties of the `q`-th root of `a * star a` for `a ∈ K` over a
  conjugation-invariant subfield `K ⊆ ℂ`.
- `conjInvariant_adjoin_radNorm_adjoin`, `exists_conjInvariant_prime_radical_chain`,
  `exists_conjInvariant_prime_radical_chain_of_solvable`,
  `IsConjInvariantPrimeRadicalChain.mono`, `IsConjInvariantPrimeRadicalChain.le_step`,
  `IsConjInvariantPrimeRadicalChain.base_le`, `exists_first_reducible_step_in_chain`: construction
  of conjugation-invariant prime-degree radical chains and localization of the first reducibility
  step.
- `exists_real_root_of_hasRealCoeffs_odd`, `realRoots_nonempty_of_hasRealCoeffs_odd`: every
  odd-degree polynomial over `K ⊆ ℂ` with real coefficients has a real root.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 2.2 (`lines 515–522`): `exists_prime_radical_tower_of_isRadicalStep`,
    `exists_prime_radical_tower_of_isRadicalTower`.
  - Section 2.3 (`lines 647–685`, Lemma 11 `\label{LemConjInv}`; `lines 699–708`, Remark 13
    `\label{remWeber}`): `conjInvariant_adjoin_radNorm_adjoin`,
    `exists_conjInvariant_prime_radical_chain`,
    `exists_conjInvariant_prime_radical_chain_of_solvable`.
  - Section 2.3 (`lines 690–696`, Lemma 12 `\label{lemRho}`): `radNorm_pow_eq`,
    `ofReal_radNorm_pow_eq`, `ofReal_radNorm_pow_mem`, `radNorm_eq_normSq`,
    `ofReal_radNorm_eq_mul_star`, `ofReal_radNorm_mem_adjoin_pair`,
    `ofReal_radNorm_mem_of_exists_root`, `ofReal_radNorm_mem_of_reducible`, `star_eq_radNorm_div`.
  - Section 3 (`lines 736–744`, beginning of proof of `\label{thmOurKronecker}`):
    `exists_real_root_of_hasRealCoeffs_odd`, `realRoots_nonempty_of_hasRealCoeffs_odd`,
    `IsConjInvariantPrimeRadicalChain.mono`, `exists_first_reducible_step_in_chain`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Prime-exponent refinement of radical steps and radical towers -/

/-- Prepending a single step `K → N` to a chain `N = M 0 → ... → M t = L`. -/
private theorem exists_cons_chain {α : Type*} (P : α → α → Prop)
    {K N L : α} {t : ℕ} {M : Fin (t + 1) → α}
    (hKN : P K N) (h0 : M 0 = N) (hlast : M (Fin.last t) = L)
    (hstep : ∀ i : Fin t, P (M i.castSucc) (M i.succ)) :
    Fin.cons (α := fun _ ↦ α) K M 0 = K ∧
      Fin.cons (α := fun _ ↦ α) K M (Fin.last (t + 1)) = L ∧
      ∀ i : Fin (t + 1), P (Fin.cons (α := fun _ ↦ α) K M i.castSucc)
        (Fin.cons (α := fun _ ↦ α) K M i.succ) := by
  have hlast_eq : (Fin.last (t + 1) : Fin (t + 2)) = (Fin.last t).succ := rfl
  refine ⟨Fin.cons_zero _ _, by rw [hlast_eq, Fin.cons_succ, hlast], fun i ↦ ?_⟩
  refine Fin.cases ?_ ?_ i
  · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
      Fin.cons_one, h0] using hKN
  · intro j
    have hcs : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hcs, Fin.cons_succ, Fin.cons_succ]
    exact hstep j

/-- Appending a single step `N → L` to a chain `K = M 0 → ... → M t = N`. -/
private theorem exists_snoc_chain {α : Type*} (P : α → α → Prop)
    {K N L : α} {t : ℕ} {M : Fin (t + 1) → α}
    (h0 : M 0 = K) (hlast : M (Fin.last t) = N)
    (hstep : ∀ i : Fin t, P (M i.castSucc) (M i.succ)) (hNL : P N L) :
    Fin.snoc (α := fun _ ↦ α) M L 0 = K ∧
      Fin.snoc (α := fun _ ↦ α) M L (Fin.last (t + 1)) = L ∧
      ∀ i : Fin (t + 1), P (Fin.snoc (α := fun _ ↦ α) M L i.castSucc)
        (Fin.snoc (α := fun _ ↦ α) M L i.succ) := by
  refine ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using h0, Fin.snoc_last _ _,
    fun i ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hstep j
  · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast] using hNL

/-- Concatenating two `IsPrimeRadicalTowerChain`s sharing the middle field `N`. -/
private theorem isPrimeRadicalTowerChain_trans {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t₁ t₂ : ℕ} {K N L : IntermediateField F E}
    {M₁ : Fin (t₁ + 1) → IntermediateField F E}
    {M₂ : Fin (t₂ + 1) → IntermediateField F E}
    (h₁ : IsPrimeRadicalTowerChain K N M₁) (h₂ : IsPrimeRadicalTowerChain N L M₂) :
    ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsPrimeRadicalTowerChain K L M := by
  induction t₂ generalizing L with
  | zero =>
    rcases isPrimeRadicalTowerChain_iff.mp h₂ with ⟨h₂0, h₂last, -⟩
    have hNL : N = L := by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [← h₂0, ← h0, h₂last]
    exact ⟨t₁, M₁, hNL ▸ h₁⟩
  | succ t₂ ih =>
    rcases isPrimeRadicalTowerChain_iff.mp h₂ with ⟨h₂0, h₂last, h₂step⟩
    let M₂' : Fin (t₂ + 1) → IntermediateField F E := fun j ↦ M₂ j.castSucc
    have h₂' : IsPrimeRadicalTowerChain N (M₂ (Fin.last t₂).castSucc) M₂' :=
      isPrimeRadicalTowerChain_iff.mpr ⟨h₂0, rfl, fun j ↦ h₂step j.castSucc⟩
    obtain ⟨t, M, hM⟩ := ih h₂'
    rcases isPrimeRadicalTowerChain_iff.mp hM with ⟨hM0, hMlast, hMstep⟩
    have hlast_step : ∃ (α : E) (q : ℕ),
        IsPrimeRadicalStep (M₂ (Fin.last t₂).castSucc) L α q := by
      have hlast_eq : (Fin.last t₂).succ = Fin.last (t₂ + 1) := rfl
      simpa only [hlast_eq, h₂last] using h₂step (Fin.last t₂)
    exact ⟨t + 1, Fin.snoc M L, isPrimeRadicalTowerChain_iff.mpr
      (exists_snoc_chain (fun A B ↦ ∃ (α : E) (q : ℕ), IsPrimeRadicalStep A B α q)
        hM0 hMlast hMstep hlast_step)⟩

/-- Every simple radical step `L = K ⊔ F⟮α⟯` with `0 < n` and `α ^ n ∈ K` refines to a finite
chain of prime-degree simple radical steps from `K` to `L` (`\sqrt[rs]{a} = \sqrt[r]{\sqrt[s]{a}}`).
-/
theorem exists_prime_radical_tower_of_isRadicalStep {F E : Type*} [Field F] [Field E]
    [Algebra F E] {K L : IntermediateField F E} {α : E} {n : ℕ}
    (hstep : IntermediateField.IsRadicalStep K L α n) :
    ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsPrimeRadicalTowerChain K L M := by
  rcases IntermediateField.isRadicalStep_iff.mp hstep with ⟨hn, hαn, rfl⟩
  induction n using Nat.strongRecOn generalizing K α with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [pow_one] at hαn
      have hsup : K ⊔ F⟮α⟯ = K := sup_eq_left.mpr (adjoin_simple_le_iff.mpr hαn)
      rw [hsup]
      exact ⟨0, fun _ ↦ K,
        isPrimeRadicalTowerChain_iff.mpr ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hdvd
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      let β : E := α ^ m
      have hβp : β ^ p ∈ K := by
        dsimp only [β]
        rwa [← pow_mul, mul_comm]
      let K₁ : IntermediateField F E := K ⊔ F⟮β⟯
      have hstep₁ : IsPrimeRadicalStep K K₁ β p :=
        isPrimeRadicalStep_iff.mpr ⟨hp, IntermediateField.isRadicalStep_iff.mpr ⟨hp.pos, hβp, rfl⟩⟩
      have hαm : α ^ m ∈ K₁ :=
        le_sup_right (a := K) (b := F⟮β⟯) (mem_adjoin_simple_self F β)
      have hstep₂ : IntermediateField.IsRadicalStep K₁ (K₁ ⊔ F⟮α⟯) α m :=
        IntermediateField.isRadicalStep_iff.mpr ⟨hm_pos, hαm, rfl⟩
      obtain ⟨t, M, hM⟩ := ih m hm_lt hm_pos hαm hstep₂
      have hK₁_sup : K₁ ⊔ F⟮α⟯ = K ⊔ F⟮α⟯ := by
        dsimp only [K₁]
        rw [sup_assoc]
        congr 1
        refine sup_eq_right.mpr (adjoin_simple_le_iff.mpr ?_)
        exact pow_mem (mem_adjoin_simple_self F α) m
      rw [hK₁_sup] at hM
      rcases isPrimeRadicalTowerChain_iff.mp hM with ⟨hM0, hMlast, hMstep⟩
      exact ⟨t + 1, Fin.cons K M, isPrimeRadicalTowerChain_iff.mpr
        (exists_cons_chain (fun A B ↦ ∃ (x : E) (q : ℕ), IsPrimeRadicalStep A B x q)
          ⟨β, p, hstep₁⟩ hM0 hMlast hMstep)⟩

/-- Every radical tower `IntermediateField.IsRadicalTower K L` refines to a finite chain
`IsPrimeRadicalTowerChain K L M` of prime-degree simple radical steps. -/
theorem exists_prime_radical_tower_of_isRadicalTower {F E : Type*} [Field F] [Field E]
    [Algebra F E] {K L : IntermediateField F E}
    (h : IntermediateField.IsRadicalTower K L) :
    ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsPrimeRadicalTowerChain K L M := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ K,
      isPrimeRadicalTowerChain_iff.mpr ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩
  | @step N x n hn hx _ ih =>
    obtain ⟨t₁, M₁, hM₁⟩ := ih
    obtain ⟨t₂, M₂, hM₂⟩ :=
      exists_prime_radical_tower_of_isRadicalStep
        (IntermediateField.isRadicalStep_iff.mpr ⟨hn, hx, rfl⟩)
    exact isPrimeRadicalTowerChain_trans hM₁ hM₂

/-! ### Properties of the positive real norm radical `radNorm` (Lemma 12) -/

/-- For `q ≠ 0` and `a : K` (`K : Subfield ℂ`), `(radNorm q a) ^ q = Complex.normSq (a : ℂ)`. -/
theorem radNorm_pow_eq {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) (a : K) :
    (radNorm q a) ^ q = Complex.normSq (a : ℂ) := by
  rw [radNorm_def, Real.rpow_eq_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Complex.normSq_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hq), Real.rpow_one]

/-- In `ℂ`, `((radNorm q a : ℂ)) ^ q = (a : ℂ) * star (a : ℂ)` for `q ≠ 0`. -/
theorem ofReal_radNorm_pow_eq {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) (a : K) :
    ((radNorm q a : ℂ)) ^ q = (a : ℂ) * star (a : ℂ) := by
  rw [← Complex.ofReal_pow, radNorm_pow_eq hq]
  change ((Complex.normSq (a : ℂ) : ℂ)) = (a : ℂ) * (starRingEnd ℂ) (a : ℂ)
  exact (Complex.mul_conj (a : ℂ)).symm

/-- When `K` is conjugation invariant and `q ≠ 0`, `((radNorm q a : ℂ)) ^ q ∈ K`. -/
theorem ofReal_radNorm_pow_mem {K : Subfield ℂ} (hK : IsConjInvariant K) {q : ℕ} (hq : q ≠ 0)
    (a : K) :
    ((radNorm q a : ℂ)) ^ q ∈ K := by
  rw [ofReal_radNorm_pow_eq hq]
  exact K.mul_mem a.2 (isConjInvariant_iff.mp hK (a : ℂ) a.2)

/-- For any complex root `α` of `X ^ q - C a` (`α ^ q = (a : ℂ)` with `q ≠ 0`),
`radNorm q a = Complex.normSq α`. -/
theorem radNorm_eq_normSq {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) {a : K} {α : ℂ}
    (hα : α ^ q = (a : ℂ)) :
    radNorm q a = Complex.normSq α := by
  have hpow : (radNorm q a) ^ q = (Complex.normSq α) ^ q := by
    rw [radNorm_pow_eq hq, ← hα, map_pow]
  exact (pow_left_inj₀ (radNorm_nonneg q a) (Complex.normSq_nonneg α) hq).mp hpow

/-- For any root `α : ℂ` of `X ^ q - C a` (`α ^ q = (a : ℂ)` with `q ≠ 0`),
the positive real root `ρ = radNorm q a` satisfies `(radNorm q a : ℂ) = α * star α`. -/
theorem ofReal_radNorm_eq_mul_star {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) {a : K} {α : ℂ}
    (hα : α ^ q = (a : ℂ)) :
    (radNorm q a : ℂ) = α * star α := by
  rw [radNorm_eq_normSq hq hα]
  change (Complex.normSq α : ℂ) = α * (starRingEnd ℂ) α
  exact (Complex.mul_conj α).symm

/-- For any `α : ℂ` with `α ^ q = (a : ℂ)` and `q ≠ 0`,
`(radNorm q a : ℂ) ∈ K(α, star α)`. -/
theorem ofReal_radNorm_mem_adjoin_pair {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) {a : K} {α : ℂ}
    (hα : α ^ q = (a : ℂ)) :
    (radNorm q a : ℂ) ∈ IntermediateField.adjoin K ({α, star α} : Set ℂ) := by
  rw [ofReal_radNorm_eq_mul_star hq hα]
  exact mul_mem (IntermediateField.subset_adjoin K _ (by simp))
    (IntermediateField.subset_adjoin K _ (by simp))

/-- If `K` is conjugation invariant and `X ^ q - C a` has a root in `K`
(`∃ b : K, b ^ q = a`), then `(radNorm q a : ℂ) ∈ K`. -/
theorem ofReal_radNorm_mem_of_exists_root {K : Subfield ℂ} (hK : IsConjInvariant K)
    {q : ℕ} (hq : q ≠ 0) {a : K} (hroot : ∃ b : K, b ^ q = a) :
    (radNorm q a : ℂ) ∈ K := by
  obtain ⟨b, hb⟩ := hroot
  have hb' : (b : ℂ) ^ q = (a : ℂ) := by
    simpa only [SubmonoidClass.coe_pow] using congr_arg Subtype.val hb
  rw [ofReal_radNorm_eq_mul_star hq hb']
  exact K.mul_mem b.2 (isConjInvariant_iff.mp hK (b : ℂ) b.2)

/-- If `K` is conjugation invariant, `q` is prime, and `X ^ q - C a : K[X]` is reducible
(`¬ Irreducible (X ^ q - C a)`), then `(radNorm q a : ℂ) ∈ K`. -/
theorem ofReal_radNorm_mem_of_reducible {K : Subfield ℂ} (hK : IsConjInvariant K)
    {q : ℕ} (hq : q.Prime) {a : K} (hred : ¬ Irreducible (X ^ q - C a)) :
    (radNorm q a : ℂ) ∈ K := by
  rw [irreducible_X_pow_sub_C_iff_of_prime hq] at hred
  push Not at hred
  exact ofReal_radNorm_mem_of_exists_root hK hq.ne_zero hred

/-- If `a ≠ 0` and `α ^ q = (a : ℂ)` (`q ≠ 0`), then `α ≠ 0` and
`star α = (radNorm q a : ℂ) / α`. -/
theorem star_eq_radNorm_div {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) {a : K} (ha : a ≠ 0)
    {α : ℂ} (hα : α ^ q = (a : ℂ)) :
    α ≠ 0 ∧ star α = (radNorm q a : ℂ) / α := by
  have ha_coe : (a : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have hα0 : α ≠ 0 := by
    intro h0
    apply ha_coe
    rw [← hα, h0, zero_pow hq]
  refine ⟨hα0, ?_⟩
  rw [ofReal_radNorm_eq_mul_star hq hα, mul_comm, mul_div_cancel_right₀ _ hα0]

/-! ### Conjugation-invariant prime-degree radical chains (Lemma 11) -/

/-- Helper: `(IntermediateField.adjoin K₁ S).toSubfield ≤ P` whenever `K₁ ≤ P` and `S ⊆ P`. -/
private theorem adjoin_toSubfield_le {K₁ P : Subfield ℂ} {S : Set ℂ}
    (hK₁ : K₁ ≤ P) (hS : S ⊆ (P : Set ℂ)) :
    (IntermediateField.adjoin K₁ S).toSubfield ≤ P := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
  refine Set.union_subset ?_ hS
  rintro _ ⟨r, rfl⟩
  exact hK₁ r.2

/-- Two-step conjugation-invariant prime-degree refinement of a single prime-degree step: given
`K` conjugation invariant, `q` prime, and `α ^ q ∈ K`, adjoining `ρ = radNorm q ⟨α ^ q, hα⟩` gives
a conjugation-invariant extension `K₁ = K(ρ)` with `ρ ^ q ∈ K`, and adjoining `α` to `K₁` gives
`K₂ = K₁(α) = K(α, star α)`, which is conjugation invariant with `α ^ q ∈ K₁`. -/
theorem conjInvariant_adjoin_radNorm_adjoin {K : Subfield ℂ} (hK : IsConjInvariant K)
    {q : ℕ} (hq : q.Prime) {α : ℂ} (hα : α ^ q ∈ K) :
    let a : K := ⟨α ^ q, hα⟩
    let ρ : ℂ := (radNorm q a : ℂ)
    let K₁ : Subfield ℂ := (IntermediateField.adjoin K ({ρ} : Set ℂ)).toSubfield
    let K₂ : Subfield ℂ := (IntermediateField.adjoin K₁ ({α} : Set ℂ)).toSubfield
    ρ ^ q ∈ K ∧ IsConjInvariant K₁ ∧ α ^ q ∈ K₁ ∧
      K₂ = (IntermediateField.adjoin K ({α, star α} : Set ℂ)).toSubfield ∧
      IsConjInvariant K₂ := by
  intro a ρ K₁ K₂
  have hρ_pow : ρ ^ q ∈ K := ofReal_radNorm_pow_mem hK hq.ne_zero a
  have hK₁_conj : IsConjInvariant K₁ := by
    rw [isConjInvariant_adjoin_singleton_iff hK]
    have hstar_ρ : star ρ = ρ := Complex.conj_ofReal _
    rw [hstar_ρ]
    exact IntermediateField.mem_adjoin_simple_self K ρ
  have hK_le_K₁ : K ≤ K₁ := fun z hz ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({ρ} : Set ℂ)) ⟨z, hz⟩
  have hα_pow_K₁ : α ^ q ∈ K₁ := hK_le_K₁ hα
  have hK₂_eq : K₂ = (IntermediateField.adjoin K ({α, star α} : Set ℂ)).toSubfield := by
    let P : Subfield ℂ := (IntermediateField.adjoin K ({α, star α} : Set ℂ)).toSubfield
    apply le_antisymm
    · have hK_le_P : K ≤ P := fun z hz ↦
        IntermediateField.algebraMap_mem
          (IntermediateField.adjoin K ({α, star α} : Set ℂ)) ⟨z, hz⟩
      have hρ_in_P : ρ ∈ P := ofReal_radNorm_mem_adjoin_pair hq.ne_zero (a := a) rfl
      have hK₁_le_P : K₁ ≤ P := adjoin_toSubfield_le hK_le_P (Set.singleton_subset_iff.mpr hρ_in_P)
      have hα_in_P : α ∈ P :=
        IntermediateField.subset_adjoin K ({α, star α} : Set ℂ) (Set.mem_insert α _)
      exact adjoin_toSubfield_le hK₁_le_P (Set.singleton_subset_iff.mpr hα_in_P)
    · have hK_le_K₂ : K ≤ K₂ := fun w hw ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({α} : Set ℂ))
          ⟨w, hK_le_K₁ hw⟩
      have hα_in_K₂ : α ∈ K₂ := IntermediateField.mem_adjoin_simple_self K₁ α
      have hρ_in_K₂ : ρ ∈ K₂ :=
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({α} : Set ℂ))
          ⟨ρ, IntermediateField.mem_adjoin_simple_self K ρ⟩
      have hstar_in_K₂ : star α ∈ K₂ := by
        rcases eq_or_ne a 0 with ha0 | ha0
        · have hαq0 : α ^ q = 0 := by
            simpa only [ZeroMemClass.coe_zero] using congr_arg Subtype.val ha0
          have hα0 : α = 0 := (pow_eq_zero_iff'.mp hαq0).1
          rw [hα0, star_zero]
          exact K₂.zero_mem
        · obtain ⟨-, hstar_eq⟩ := star_eq_radNorm_div hq.ne_zero ha0 (a := a) rfl
          rw [hstar_eq]
          exact K₂.div_mem hρ_in_K₂ hα_in_K₂
      refine adjoin_toSubfield_le hK_le_K₂ ?_
      intro u hu
      rcases hu with rfl | hmem
      · exact hα_in_K₂
      · rw [Set.mem_singleton_iff] at hmem
        exact hmem ▸ hstar_in_K₂
  have hK₂_conj : IsConjInvariant K₂ := by
    rw [hK₂_eq]
    exact isConjInvariant_adjoin_pair hK α
  exact ⟨hρ_pow, hK₁_conj, hα_pow_K₁, hK₂_eq, hK₂_conj⟩

/-- Appending one conjugation-invariant prime-degree step to `IsConjInvariantPrimeRadicalChain`. -/
private theorem isConjInvariantPrimeRadicalChain_snoc {t : ℕ} {K N L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} (hM : IsConjInvariantPrimeRadicalChain K N M)
    (hL_conj : IsConjInvariant L) {α : ℂ} {q : ℕ} (hq : q.Prime) (hα : α ^ q ∈ N)
    (hL : L = (IntermediateField.adjoin N ({α} : Set ℂ)).toSubfield) :
    IsConjInvariantPrimeRadicalChain K L (Fin.snoc M L) := by
  rcases isConjInvariantPrimeRadicalChain_iff.mp hM with ⟨h0, hlast, hconj, hstep⟩
  have hsnoc := exists_snoc_chain
    (fun A B : Subfield ℂ ↦ ∃ (x : ℂ) (p : ℕ),
      p.Prime ∧ x ^ p ∈ A ∧ B = (IntermediateField.adjoin A ({x} : Set ℂ)).toSubfield)
    h0 hlast hstep ⟨α, q, hq, hα, hL⟩
  refine isConjInvariantPrimeRadicalChain_iff.mpr ⟨hsnoc.1, hsnoc.2.1, ?_, hsnoc.2.2⟩
  intro j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · simpa only [Fin.snoc_castSucc] using hconj i
  · simpa only [Fin.snoc_last] using hL_conj

/-- If `K : Subfield ℂ` is conjugation invariant and `L : IntermediateField K ℂ` is a radical
tower over `⊥`, then `L.toSubfield` is contained in the terminal field `L'` of a
conjugation-invariant prime-degree radical chain starting at `K`. -/
theorem exists_conjInvariant_prime_radical_chain {K : Subfield ℂ} (hK : IsConjInvariant K)
    {L : IntermediateField K ℂ}
    (hL : IntermediateField.IsRadicalTower (⊥ : IntermediateField K ℂ) L) :
    ∃ (t : ℕ) (L' : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
      IsConjInvariantPrimeRadicalChain K L' M ∧ L.toSubfield ≤ L' := by
  obtain ⟨n, N, hN⟩ := exists_prime_radical_tower_of_isRadicalTower hL
  rcases isPrimeRadicalTowerChain_iff.mp hN with ⟨hN0, hNlast, hNstep⟩
  have hmain : ∀ m : Fin (n + 1),
      ∃ (t : ℕ) (L' : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
        IsConjInvariantPrimeRadicalChain K L' M ∧ (N m).toSubfield ≤ L' := by
    intro m
    induction m using Fin.induction with
    | zero =>
      refine ⟨0, K, fun _ ↦ K,
        isConjInvariantPrimeRadicalChain_iff.mpr ⟨rfl, rfl, fun _ ↦ hK, fun i ↦ Fin.elim0 i⟩, ?_⟩
      rw [hN0]
      intro z hz
      rw [IntermediateField.mem_toSubfield, IntermediateField.mem_bot] at hz
      obtain ⟨c, rfl⟩ := hz
      exact c.2
    | succ i ih =>
      obtain ⟨t, K_m, M, hM, hle⟩ := ih
      rcases isConjInvariantPrimeRadicalChain_iff.mp hM with ⟨-, hMlast, hMconj, -⟩
      obtain ⟨α, q, hstep_p⟩ := hNstep i
      rcases isPrimeRadicalStep_iff.mp hstep_p with ⟨hq, hstep_i⟩
      rcases IntermediateField.isRadicalStep_iff.mp hstep_i with ⟨-, hαq, hNi_succ⟩
      have hαq_Km : α ^ q ∈ K_m := hle hαq
      have hKm_conj : IsConjInvariant K_m := by
        rw [← hMlast]
        exact hMconj (Fin.last t)
      let E₁ : Subfield ℂ := (IntermediateField.adjoin K_m ({α} : Set ℂ)).toSubfield
      have hK_le_Km : K ≤ K_m := fun w hw ↦
        hle (IntermediateField.algebraMap_mem (N i.castSucc) ⟨w, hw⟩)
      have hKm_le_E₁ : K_m ≤ E₁ := fun w hw ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K_m ({α} : Set ℂ)) ⟨w, hw⟩
      have hα_in_E₁ : α ∈ E₁ := IntermediateField.mem_adjoin_simple_self K_m α
      have hNi_le_E₁ : (N i.succ).toSubfield ≤ E₁ := by
        rw [hNi_succ, IntermediateField.sup_toSubfield]
        refine sup_le (le_trans hle hKm_le_E₁) ?_
        exact adjoin_toSubfield_le (le_trans hK_le_Km hKm_le_E₁)
          (Set.singleton_subset_iff.mpr hα_in_E₁)
      by_cases hbar : star α ∈ IntermediateField.adjoin K_m ({α} : Set ℂ)
      · have hE₁_conj : IsConjInvariant E₁ :=
          (isConjInvariant_adjoin_singleton_iff hKm_conj α).mpr hbar
        exact ⟨t + 1, E₁, Fin.snoc M E₁,
          isConjInvariantPrimeRadicalChain_snoc hM hE₁_conj hq hαq_Km rfl, hNi_le_E₁⟩
      · obtain ⟨hρ_pow, hK₁_conj, hα_pow_K₁, -, hK₂_conj⟩ :=
          conjInvariant_adjoin_radNorm_adjoin hKm_conj hq hαq_Km
        let a : K_m := ⟨α ^ q, hαq_Km⟩
        let ρ : ℂ := (radNorm q a : ℂ)
        let K₁ : Subfield ℂ := (IntermediateField.adjoin K_m ({ρ} : Set ℂ)).toSubfield
        let K₂ : Subfield ℂ := (IntermediateField.adjoin K₁ ({α} : Set ℂ)).toSubfield
        have hM₁ : IsConjInvariantPrimeRadicalChain K K₁ (Fin.snoc M K₁) :=
          isConjInvariantPrimeRadicalChain_snoc hM hK₁_conj hq hρ_pow rfl
        have hM₂ : IsConjInvariantPrimeRadicalChain K K₂ (Fin.snoc (Fin.snoc M K₁) K₂) :=
          isConjInvariantPrimeRadicalChain_snoc hM₁ hK₂_conj hq hα_pow_K₁ rfl
        have hKm_le_K₁ : K_m ≤ K₁ := fun w hw ↦
          IntermediateField.algebraMap_mem (IntermediateField.adjoin K_m ({ρ} : Set ℂ)) ⟨w, hw⟩
        have hK_m_le_K₂ : K_m ≤ K₂ := fun w hw ↦
          IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({α} : Set ℂ))
            ⟨w, hKm_le_K₁ hw⟩
        have hα_in_K₂ : α ∈ K₂ := IntermediateField.mem_adjoin_simple_self K₁ α
        have hE₁_le_K₂ : E₁ ≤ K₂ :=
          adjoin_toSubfield_le hK_m_le_K₂ (Set.singleton_subset_iff.mpr hα_in_K₂)
        exact ⟨t + 2, K₂, Fin.snoc (Fin.snoc M K₁) K₂, hM₂, le_trans hNi_le_E₁ hE₁_le_K₂⟩
  simpa only [hNlast] using hmain (Fin.last n)

/-- Conjugation-invariant prime-degree radical chain for a solvable polynomial: if `K : Subfield ℂ`
is conjugation invariant and `f : K[X]` is nonzero and solvable by radicals over `K`, then there
exists a conjugation-invariant prime-degree radical chain `K = M 0 ≤ ... ≤ M t = L` such that `L`
contains all complex roots of `f`. -/
theorem exists_conjInvariant_prime_radical_chain_of_solvable {K : Subfield ℂ}
    (hK : IsConjInvariant K) {f : K[X]} (hf0 : f ≠ 0) (hsolv : IsPolySolvableByRadicals f) :
    ∃ (t : ℕ) (L : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
      IsConjInvariantPrimeRadicalChain K L M ∧ ∀ z : ℂ, aeval z f = 0 → z ∈ L := by
  have hroots_solv : ∀ z : ℂ, aeval z f = 0 → z ∈ solvableByRad K ℂ :=
    (isPolySolvableByRadicals_iff_forall_root_mem_solvableByRad hf0).mp hsolv
  let S : Set ℂ := (complexRoots f : Set ℂ)
  let Kf : IntermediateField K ℂ := IntermediateField.adjoin K S
  have hKf_fd : FiniteDimensional K Kf := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    have hz_root : aeval z f = 0 := (mem_complexRoots_iff hf0).mp hz
    exact isAlgebraic_iff_isIntegral.mp ⟨f, hf0, hz_root⟩
  have hKf_le : Kf ≤ solvableByRad K ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    exact hroots_solv z ((mem_complexRoots_iff hf0).mp hz)
  have hKf_rad : IntermediateField.IsRadicallySolvable (⊥ : IntermediateField K ℂ) Kf :=
    IntermediateField.isRadicallySolvable_bot_iff_le_solvableByRad.mpr hKf_le
  obtain ⟨N, hKf_le_N, hN_tower⟩ := (IntermediateField.isRadicallySolvable_iff _ _).mp hKf_rad
  obtain ⟨t, L, M, hM, hN_le_L⟩ := exists_conjInvariant_prime_radical_chain hK hN_tower
  refine ⟨t, L, M, hM, fun z hz ↦ ?_⟩
  have hz_mem_S : z ∈ S := (mem_complexRoots_iff hf0).mpr hz
  have hz_in_Kf : z ∈ Kf := IntermediateField.subset_adjoin K S hz_mem_S
  exact hN_le_L (hKf_le_N hz_in_Kf)

/-! ### Monotonicity and first reducibility step in a conjugation-invariant chain -/

/-- Each step `M i.castSucc ≤ M i.succ` in an `IsConjInvariantPrimeRadicalChain` is an inclusion
of subfields of `ℂ`. -/
theorem IsConjInvariantPrimeRadicalChain.le_step {t : ℕ} {K L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} (h : IsConjInvariantPrimeRadicalChain K L M) (i : Fin t) :
    M i.castSucc ≤ M i.succ := by
  rcases isConjInvariantPrimeRadicalChain_iff.mp h with ⟨-, -, -, hstep⟩
  obtain ⟨α, _, -, -, hsucc⟩ := hstep i
  rw [hsucc]
  intro z hz
  exact IntermediateField.algebraMap_mem
    (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)) ⟨z, hz⟩

/-- Monotonicity of `IsConjInvariantPrimeRadicalChain`: if `i ≤ j`, then `M i ≤ M j`. -/
theorem IsConjInvariantPrimeRadicalChain.mono {t : ℕ} {K L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} (h : IsConjInvariantPrimeRadicalChain K L M)
    {i j : Fin (t + 1)} (hij : i ≤ j) :
    M i ≤ M j := by
  have hmono : Monotone M := Fin.monotone_iff_le_succ.mpr fun k ↦ h.le_step k
  exact hmono hij

/-- Every field `M j` in an `IsConjInvariantPrimeRadicalChain K L M` contains `K`. -/
theorem IsConjInvariantPrimeRadicalChain.base_le {t : ℕ} {K L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} (h : IsConjInvariantPrimeRadicalChain K L M)
    (j : Fin (t + 1)) :
    K ≤ M j := by
  rcases isConjInvariantPrimeRadicalChain_iff.mp h with ⟨h0, -, -, -⟩
  rw [← h0]
  exact h.mono (Fin.zero_le j)

/-- If `f : K[X]` has degree `1 < f.natDegree` and all complex roots of `f` belong to a subfield
`L : Subfield ℂ` with `K ≤ L`, then `f` mapped to `L[X]` is not irreducible. -/
private theorem not_irreducible_map_of_all_roots_mem {K L : Subfield ℂ} (hKL : K ≤ L)
    {f : K[X]} (hdeg : 1 < f.natDegree) (hroots : ∀ z : ℂ, aeval z f = 0 → z ∈ L) :
    ¬ Irreducible (f.map (Subfield.inclusion hKL)) := by
  let fL : L[X] := f.map (Subfield.inclusion hKL)
  have hinj : Function.Injective (Subfield.inclusion hKL) := (Subfield.inclusion hKL).injective
  have hfL_deg : 1 < fL.natDegree := by
    dsimp only [fL]
    rwa [natDegree_map_eq_of_injective hinj]
  let fC : ℂ[X] := f.map (Subfield.subtype K)
  have hfC_natDeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (Subfield.subtype K).injective f
  have hfC_deg : 0 < fC.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < fC.natDegree))]
    exact Nat.cast_pos.mpr (by omega)
  obtain ⟨z, hz⟩ := Complex.exists_root hfC_deg
  have hz_aeval : aeval z f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact IsRoot.def.mp hz
  have hzL : z ∈ L := hroots z hz_aeval
  have hfL_root : fL.IsRoot ⟨z, hzL⟩ := by
    rw [IsRoot.def]
    apply (Subfield.subtype L).injective
    rw [map_zero, ← eval₂_hom, ← eval_map]
    have hmap_eq : fL.map (Subfield.subtype L) = fC := by
      dsimp only [fL, fC]
      rw [Polynomial.map_map]
      rfl
    rw [hmap_eq]
    exact IsRoot.def.mp hz
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hfL_root
  intro hirr
  have hfL_ne : fL ≠ 0 := hirr.ne_zero
  have hX_ne : (X - C (⟨z, hzL⟩ : L) : L[X]) ≠ 0 := X_sub_C_ne_zero _
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hfL_ne)
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have h0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h0
    omega
  · have h0 := natDegree_eq_zero_of_isUnit hu
    have hmul_deg := natDegree_mul hX_ne hq_ne
    rw [← hq, natDegree_X_sub_C, h0] at hmul_deg
    omega

/-- Given a conjugation-invariant prime-degree radical chain `K = M 0 ≤ ... ≤ M t = L` and an
irreducible polynomial `f : K[X]` of degree `1 < f.natDegree` whose complex roots all lie in `L`,
there exists a step `i : Fin t` such that `f` remains irreducible over `M i.castSucc` and becomes
reducible (`¬ Irreducible`) over `M i.succ`. -/
theorem exists_first_reducible_step_in_chain {t : ℕ} {K L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} (hM : IsConjInvariantPrimeRadicalChain K L M)
    {f : K[X]} (hirr : Irreducible f) (hdeg : 1 < f.natDegree)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z ∈ L) :
    ∃ i : Fin t,
      Irreducible (f.map (Subfield.inclusion (hM.base_le i.castSucc))) ∧
      ¬ Irreducible (f.map (Subfield.inclusion (hM.base_le i.succ))) := by
  classical
  rcases isConjInvariantPrimeRadicalChain_iff.mp hM with ⟨h0, hlast, -, -⟩
  have h0_irr : Irreducible (f.map (Subfield.inclusion (hM.base_le 0))) := by
    have h_iff : ∀ (N : Subfield ℂ) (hKN : K ≤ N), N = K →
        Irreducible (f.map (Subfield.inclusion hKN)) := by
      rintro N hKN rfl
      have hid : Subfield.inclusion hKN = RingHom.id N := by
        ext x
        rfl
      rwa [hid, Polynomial.map_id]
    exact h_iff (M 0) (hM.base_le 0) h0
  have hlast_not_irr : ¬ Irreducible (f.map (Subfield.inclusion (hM.base_le (Fin.last t)))) := by
    have hroots' : ∀ z : ℂ, aeval z f = 0 → z ∈ M (Fin.last t) := by
      rw [hlast]
      exact hroots
    exact not_irreducible_map_of_all_roots_mem (hM.base_le (Fin.last t)) hdeg hroots'
  have hex : ∃ n : ℕ, ∃ hn : n < t + 1,
      ¬ Irreducible (f.map (Subfield.inclusion (hM.base_le ⟨n, hn⟩))) :=
    ⟨t, Nat.lt_succ_self t, hlast_not_irr⟩
  obtain ⟨hm_lt, hm_not_irr⟩ := Nat.find_spec hex
  have hm_ne_zero : Nat.find hex ≠ 0 := by
    intro hm0
    have hfin0 : (⟨Nat.find hex, hm_lt⟩ : Fin (t + 1)) = 0 := Fin.ext hm0
    rw [hfin0] at hm_not_irr
    exact hm_not_irr h0_irr
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  have hk_lt_t : k < t := by omega
  let i : Fin t := ⟨k, hk_lt_t⟩
  have hk_lt_find : k < Nat.find hex := by omega
  have hk_irr : Irreducible (f.map (Subfield.inclusion (hM.base_le i.castSucc))) := by
    by_contra hk_not
    exact Nat.find_min hex hk_lt_find ⟨Nat.lt_trans hk_lt_t (Nat.lt_succ_self t), hk_not⟩
  have hsucc_eq : i.succ = ⟨Nat.find hex, hm_lt⟩ := Fin.ext hk_eq.symm
  refine ⟨i, hk_irr, ?_⟩
  rwa [hsucc_eq]

/-! ### Existence of a real root for odd-degree polynomials with real coefficients -/

/-- Every polynomial `f : K[X]` (`K : Subfield ℂ`) with real coefficients (`HasRealCoeffs f`) and
odd natural degree (`Odd f.natDegree`) has at least one real root in `ℂ`. -/
theorem exists_real_root_of_hasRealCoeffs_odd {K : Subfield ℂ} {f : K[X]}
    (hf : HasRealCoeffs f) (hodd : Odd f.natDegree) :
    ∃ z : ℂ, aeval z f = 0 ∧ z.im = 0 := by
  obtain ⟨g, hg_deg, hg_map⟩ := (hasRealCoeffs_iff_exists_real_poly f).mp hf
  have hg_odd : Odd g.natDegree := hg_deg.symm ▸ hodd
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hg_odd
  refine ⟨(r : ℂ), ?_, Complex.ofReal_im r⟩
  rw [aeval_def, eval₂_eq_eval_map]
  change eval (algebraMap ℝ ℂ r) (f.map (Subfield.subtype K)) = 0
  rw [hg_map, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
    IsRoot.def.mp hr, map_zero]

/-- For any polynomial `f : K[X]` (`K : Subfield ℂ`) with real coefficients and odd natural
degree, the finite set `realRoots f` of real roots of `f` is nonempty. -/
theorem realRoots_nonempty_of_hasRealCoeffs_odd {K : Subfield ℂ} {f : K[X]}
    (hf : HasRealCoeffs f) (hodd : Odd f.natDegree) :
    (realRoots f).Nonempty := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hodd
  obtain ⟨z, hz0, hzim⟩ := exists_real_root_of_hasRealCoeffs_odd hf hodd
  exact ⟨z, (mem_realRoots_iff hf0).mpr ⟨hz0, hzim⟩⟩

end Papers.arxiv_2406_14221
