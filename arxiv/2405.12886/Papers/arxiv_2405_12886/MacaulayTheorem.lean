module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12886.Defs
public import Papers.arxiv_2405_12886.GotzmannStabilization
public import Papers.arxiv_2405_12886.MacaulayShadow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Papers.arxiv_2405_12886.DiscreteDerivatives
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Macaulay's Characterization of Hilbert Polynomials (Theorem 1)

This module proves **Theorem 1** (`main.tex:46-48`, citing Macaulay 1927) unconditionally under
standard Lean axioms:

- `macaulay_hilbertPolynomial_iff`: for `n : ℕ` and `p : ℚ[X]`, there exists a nonzero
  homogeneous ideal `I ⊆ ℂ[x₀, ..., x_n]` with Hilbert polynomial `p` if and only if
  `p = gotzmannPoly λ` for some integer partition `λ = (λ₁, ..., λ_r)` satisfying
  `n ≥ λ₁ ≥ ... ≥ λ_r ≥ 1`.
- `zeroIdeal_hilbertPolynomial` and `zeroIdeal_hilbertPolynomial_not_gotzmannLe`: the zero ideal
  `⊥ ⊆ ℂ[x₀, ..., x_n]` has Hilbert polynomial `choose (x + n) n = gotzmannPoly [n + 1]` of
  degree `n`, which cannot be represented with `λ₁ ≤ n`.
- `macaulay_hilbertPolynomial_all_ideals_iff`: full classification for all homogeneous ideals
  (including `I = ⊥`).
-/

public section

namespace Papers.arxiv_2405_12886

open Polynomial

/-! ## Leading Monomials of a Homogeneous Ideal -/

/-- `α` is the lex-leading monomial of `f : MvPolynomial (Fin (n + 1)) ℂ`. -/
def IsLeadingMonom {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) (α : Fin (n + 1) →₀ ℕ) : Prop :=
  f.coeff α ≠ 0 ∧ ∀ β ∈ f.support, β = α ∨ monomLexLt β α

/-- Every nonzero degree-`d` homogeneous polynomial has a unique lex-leading monomial in
`monomSet (n + 1) d`. -/
private theorem exists_isLeadingMonom {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hdeg : f.IsHomogeneous d) (hne : f ≠ 0) :
    ∃ α ∈ monomSet (n + 1) d, IsLeadingMonom f α := by
  have hsupp_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  have hsupp_sub : f.support ⊆ monomSet (n + 1) d := by
    intro β hβ
    rw [mem_monomSet_iff]
    have hcoeff : f.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    have hdegβ := hdeg hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdegβ
  obtain ⟨α, hα_supp, hα_min⟩ := Finset.exists_min_image f.support (lexRank (n + 1) d) hsupp_ne
  refine ⟨α, hsupp_sub hα_supp, MvPolynomial.mem_support_iff.mp hα_supp, fun β hβ ↦ ?_⟩
  rcases monomLexLt_trichotomy β α with hlt | rfl | hgt
  · exact Or.inr hlt
  · exact Or.inl rfl
  · exfalso
    have hle := hα_min β hβ
    have hlt_r := lexRank_lt_of_monomLexLt (hsupp_sub hβ) hgt
    omega

/-- Multiplying by `X i` shifts the lex-leading monomial by `Finsupp.single i 1`. -/
private theorem isLeadingMonom_mul_X {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    {α : Fin (n + 1) →₀ ℕ} (h : IsLeadingMonom f α) (i : Fin (n + 1)) :
    IsLeadingMonom (MvPolynomial.X i * f) (α + Finsupp.single i 1) := by
  have hmul_eq : MvPolynomial.X i * f =
      ∑ β ∈ f.support, MvPolynomial.monomial (β + Finsupp.single i 1) (f.coeff β) := by
    conv_lhs => rw [f.as_sum, MvPolynomial.X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1)]
  have hcoeff_eq : ∀ γ : Fin (n + 1) →₀ ℕ,
      (MvPolynomial.X i * f).coeff (γ + Finsupp.single i 1) = f.coeff γ := by
    intro γ
    rw [hmul_eq, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hγ : γ ∈ f.support
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro β _ hβne
        have hne : β + Finsupp.single i 1 ≠ γ + Finsupp.single i 1 := fun heq ↦
          hβne (add_right_cancel heq)
        simp [hne]
      · intro hnot; exact absurd hγ hnot
    · rw [MvPolynomial.mem_support_iff, not_not] at hγ
      rw [hγ]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : β + Finsupp.single i 1 ≠ γ + Finsupp.single i 1 := fun heq ↦ by
        have : β = γ := add_right_cancel heq
        subst this
        exact MvPolynomial.mem_support_iff.mp hβ hγ
      simp [hne]
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rw [hcoeff_eq]; exact h.1
  · have hδ_ne : (MvPolynomial.X i * f).coeff δ ≠ 0 := MvPolynomial.mem_support_iff.mp hδ
    rw [hmul_eq, MvPolynomial.coeff_sum] at hδ_ne
    have hex : ∃ β ∈ f.support,
        (MvPolynomial.monomial (β + Finsupp.single i 1) (f.coeff β)).coeff δ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hδ_ne (Finset.sum_eq_zero hall)
    rcases hex with ⟨β, hβ, hβne⟩
    rw [MvPolynomial.coeff_monomial] at hβne
    have hδ_eq : β + Finsupp.single i 1 = δ := by
      by_contra hne; simp [hne] at hβne
    rw [← hδ_eq]
    rcases h.2 β hβ with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (monomLexLt_add_right (Finsupp.single i 1) hlt)

/-- The finite set of lex-leading monomials of degree-`d` elements of `I`. -/
noncomputable def leadingMonomSet (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) := by
  classical
  exact (monomSet (n + 1) d).filter fun α ↦
    ∃ f ∈ idealHomogeneousComponent n I d,
      IsLeadingMonom (f : MvPolynomial (Fin (n + 1)) ℂ) α

/-- `leadingMonomSet n I d` is contained in `monomSet (n + 1) d`. -/
theorem leadingMonomSet_subset (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    leadingMonomSet n I d ⊆ monomSet (n + 1) d := by
  classical
  exact Finset.filter_subset _ _

/-- Membership characterization for `leadingMonomSet n I d`. -/
theorem mem_leadingMonomSet_iff {n d : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} {α : Fin (n + 1) →₀ ℕ} :
    α ∈ leadingMonomSet n I d ↔
      α ∈ monomSet (n + 1) d ∧
        ∃ f ∈ idealHomogeneousComponent n I d,
          IsLeadingMonom (f : MvPolynomial (Fin (n + 1)) ℂ) α := by
  classical
  simp [leadingMonomSet]

/-- The upper shadow of `leadingMonomSet n I d` lies in `leadingMonomSet n I (d + 1)`. -/
theorem upperShadow_leadingMonomSet_subset (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    upperShadow (leadingMonomSet n I d) ⊆ leadingMonomSet n I (d + 1) := by
  intro β hβ
  rcases mem_upperShadow_iff.mp hβ with ⟨α, hα, i, rfl⟩
  rcases mem_leadingMonomSet_iff.mp hα with ⟨hα_mem, f, hfI, hlead⟩
  refine mem_leadingMonomSet_iff.mpr
    ⟨upperShadow_subset_monomSet (leadingMonomSet_subset n I d) hβ, ?_⟩
  have hhom : (MvPolynomial.X i * (f : MvPolynomial (Fin (n + 1)) ℂ)).IsHomogeneous (d + 1) := by
    rw [add_comm d 1]
    exact (MvPolynomial.isHomogeneous_X ℂ i).mul f.2
  refine ⟨⟨MvPolynomial.X i * (f : MvPolynomial (Fin (n + 1)) ℂ), hhom⟩, ?_,
    isLeadingMonom_mul_X hlead i⟩
  rw [mem_idealHomogeneousComponent_iff]
  exact I.mul_mem_left (MvPolynomial.X i) ((mem_idealHomogeneousComponent_iff n I d f).mp hfI)

/-- The `ℂ`-dimension of `idealHomogeneousComponent n I d` equals `(leadingMonomSet n I d).card`. -/
theorem finrank_idealHomogeneousComponent_eq_card_leadingMonomSet (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    Module.finrank ℂ (idealHomogeneousComponent n I d) = (leadingMonomSet n I d).card := by
  classical
  -- Upper bound: restriction to coefficients at `leadingMonomSet n I d` is injective.
  let T : idealHomogeneousComponent n I d →ₗ[ℂ] (leadingMonomSet n I d → ℂ) :=
    { toFun := fun f α ↦ ((f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ).coeff α.1
      map_add' := fun f g ↦ by ext α; simp
      map_smul' := fun c f ↦ by ext α; simp }
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    by_contra hne
    have hpoly_ne : ((f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ) ≠ 0 := by
      intro h0
      exact hne (Subtype.ext (Subtype.ext h0))
    obtain ⟨α, hα_mem, hlead⟩ := exists_isLeadingMonom f.1.2 hpoly_ne
    have hα_in : α ∈ leadingMonomSet n I d :=
      mem_leadingMonomSet_iff.mpr ⟨hα_mem, f.1, f.2, hlead⟩
    have hTf0 : T f ⟨α, hα_in⟩ = 0 := congrFun (LinearMap.mem_ker.mp hf) ⟨α, hα_in⟩
    exact hlead.1 hTf0
  have hle : Module.finrank ℂ (idealHomogeneousComponent n I d) ≤ (leadingMonomSet n I d).card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hT_inj
    simpa [Module.finrank_pi] using h1
  -- Lower bound: pick a witness `w α ∈ I_d` with leading monomial `α` for each `α`.
  have hex : ∀ α : leadingMonomSet n I d,
      ∃ f : idealHomogeneousComponent n I d,
        IsLeadingMonom ((f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
          MvPolynomial (Fin (n + 1)) ℂ) α.1 := by
    intro α
    rcases (mem_leadingMonomSet_iff.mp α.2).2 with ⟨f, hfI, hlead⟩
    exact ⟨⟨f, hfI⟩, hlead⟩
  choose w hw using hex
  have hlin : LinearIndependent ℂ w := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra hnot
    push Not at hnot
    let s' : Finset (leadingMonomSet n I d) := s.filter fun α ↦ c α ≠ 0
    have hs'_ne : s'.Nonempty := by
      rcases hnot with ⟨α, hαs, hcα⟩
      exact ⟨α, Finset.mem_filter.mpr ⟨hαs, hcα⟩⟩
    obtain ⟨α₀, hα₀_s', hα₀_min⟩ :=
      Finset.exists_min_image s' (fun α ↦ lexRank (n + 1) d α.1) hs'_ne
    have hα₀_s : α₀ ∈ s := (Finset.mem_filter.mp hα₀_s').1
    have hcα₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_s').2
    -- Extract the `α₀.1`-coefficient of the polynomial `∑ α ∈ s, c α • w α = 0`.
    have hpoly0 : (∑ α ∈ s, c α • ((w α : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ)) = 0 := by
      have h1 := congrArg (fun x : idealHomogeneousComponent n I d ↦
        ((x : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
          MvPolynomial (Fin (n + 1)) ℂ)) hsum
      simpa using h1
    have hcoeff0 : (∑ α ∈ s, c α * (((w α : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ).coeff α₀.1)) = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ ↦ p.coeff α₀.1) hpoly0
      simpa [MvPolynomial.coeff_sum] using h
    have hsingle : (∑ α ∈ s, c α * (((w α : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ).coeff α₀.1)) =
        c α₀ * (((w α₀ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
          MvPolynomial (Fin (n + 1)) ℂ).coeff α₀.1) := by
      refine Finset.sum_eq_single α₀ (fun α hαs hne ↦ ?_) (fun hnot' ↦ absurd hα₀_s hnot')
      by_cases hcα : c α = 0
      · simp [hcα]
      · have hα_s' : α ∈ s' := Finset.mem_filter.mpr ⟨hαs, hcα⟩
        have hle_r := hα₀_min α hα_s'
        have hne_val : α.1 ≠ α₀.1 := fun h ↦ hne (Subtype.ext h)
        have hlt_lex : monomLexLt α.1 α₀.1 := by
          have hα_m := leadingMonomSet_subset n I d α.2
          have hα₀_m := leadingMonomSet_subset n I d α₀.2
          rcases monomLexLt_trichotomy α.1 α₀.1 with h | h | h
          · exact h
          · exact absurd h hne_val
          · exfalso
            have := lexRank_lt_of_monomLexLt hα_m h
            omega
        have hzero : (((w α : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
            MvPolynomial (Fin (n + 1)) ℂ).coeff α₀.1) = 0 := by
          by_contra hnz
          have hsupp : α₀.1 ∈ ((w α : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
              MvPolynomial (Fin (n + 1)) ℂ).support := MvPolynomial.mem_support_iff.mpr hnz
          rcases (hw α).2 α₀.1 hsupp with heq | hgt
          · exact hne_val heq.symm
          · exact monomLexLt_asymm hlt_lex hgt
        rw [hzero, mul_zero]
    rw [hsingle] at hcoeff0
    exact mul_ne_zero hcα₀ (hw α₀).1 hcoeff0
  have hge : (leadingMonomSet n I d).card ≤ Module.finrank ℂ (idealHomogeneousComponent n I d) := by
    have h1 := LinearIndependent.fintype_card_le_finrank hlin
    simpa [Fintype.card_coe] using h1
  exact le_antisymm hle hge

/-- Fundamental Hilbert function identity:
`hilbertFunction n I d + (leadingMonomSet n I d).card = (monomSet (n + 1) d).card`. -/
theorem hilbertFunction_add_card_leadingMonomSet (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    hilbertFunction n I d + (leadingMonomSet n I d).card = (monomSet (n + 1) d).card := by
  rw [hilbertFunction_eq_finrank, ← finrank_idealHomogeneousComponent_eq_card_leadingMonomSet n I d,
    Submodule.finrank_quotient_add_finrank,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    card_monomSet_eq_multichoose]

/-! ## Forward Direction of Theorem 1 (Macaulay's Theorem) -/

/-- For any nonzero homogeneous ideal `I ⊆ ℂ[x₀, ..., x_n]`, there exists a Gotzmann partition
`λ` with `n ≥ λ₁ ≥ ... ≥ λ_r ≥ 1` such that `HasHilbertPolynomial n I (gotzmannPoly λ)`. -/
theorem exists_gotzmann_hilbertPolynomial_of_ne_bot {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hI_hom : IsHomogeneousIdeal n I) (hI_ne : I ≠ ⊥) :
    ∃ lam : List ℕ, IsGotzmannPartitionLe n lam ∧ HasHilbertPolynomial n I (gotzmannPoly lam) := by
  -- Step 1: Find a degree `e` with a nonzero homogeneous element in `I_e`.
  have hex_e : ∃ e : ℕ, (leadingMonomSet n I e).Nonempty := by
    have hex_f : ∃ f ∈ I, f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI_ne
      rw [Submodule.eq_bot_iff]
      exact hall
    rcases hex_f with ⟨f, hfI, hf_ne⟩
    have hsum := MvPolynomial.sum_homogeneousComponent_of_totalDegree_le (m := f.totalDegree) le_rfl
    have hex_d : ∃ e ∈ Finset.range (f.totalDegree + 1),
        MvPolynomial.homogeneousComponent e f ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf_ne (hsum.symm.trans (Finset.sum_eq_zero hall))
    rcases hex_d with ⟨e, _, he_ne⟩
    have he_hom : (MvPolynomial.homogeneousComponent e f).IsHomogeneous e :=
      MvPolynomial.homogeneousComponent_isHomogeneous e f
    have he_I : MvPolynomial.homogeneousComponent e f ∈ I :=
      (isHomogeneousIdeal_iff n I).mp hI_hom f hfI e
    obtain ⟨α, hα_mem, hlead⟩ := exists_isLeadingMonom he_hom he_ne
    refine ⟨e, α, mem_leadingMonomSet_iff.mpr ⟨hα_mem,
      ⟨MvPolynomial.homogeneousComponent e f, he_hom⟩,
      (mem_idealHomogeneousComponent_iff n I e _).mpr he_I, hlead⟩⟩
  rcases hex_e with ⟨e, he_ne⟩
  -- For all `d ≥ e`, `leadingMonomSet n I d` is nonempty, so `hilbertFunction n I d < |monomSet|`.
  have hlead_ne : ∀ d ≥ e, (leadingMonomSet n I d).Nonempty := by
    intro d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction k with
    | zero => simpa using he_ne
    | succ k ih =>
      rcases ih with ⟨α, hα⟩
      refine ⟨α + Finsupp.single 0 1,
        upperShadow_leadingMonomSet_subset n I (e + k)
          (mem_upperShadow_iff.mpr ⟨α, hα, 0, rfl⟩)⟩
  have hlt_card : ∀ d ≥ e, hilbertFunction n I d < (monomSet (n + 1) d).card := by
    intro d hd
    have hsum := hilbertFunction_add_card_leadingMonomSet n I d
    have hpos := (hlead_ne d hd).card_pos
    omega
  -- Step 2: For each `k : ℕ`, let `b k` be the Gotzmann partition for degree `e + k`.
  have hex_b : ∀ k : ℕ, ∃ b : List ℕ, IsGotzmannPartitionLe n b ∧ b.length ≤ e + k ∧
      hilbertFunction n I (e + k) = gotzmannNatVal b (e + k) ∧
      (finalShadowComplement (n + 1) (e + k)
        (monomSet (n + 1) (e + k) \
          initialLexSegment (n + 1) (e + k)
            ((monomSet (n + 1) (e + k)).card - hilbertFunction n I (e + k)))).card =
        gotzmannNatVal b (e + k + 1) :=
    fun k ↦ finalLexSegment_gotzmann n (e + k) (hilbertFunction n I (e + k))
      (hlt_card (e + k) (Nat.le_add_right e k))
  choose b hb_le hb_len hb_val hb_sh using hex_b
  -- Step 3: By Macaulay's shadow theorem, `b (k + 1) ≤_lex b k` for all `k`.
  have hb_anti : ∀ k : ℕ, ¬ partitionLexLt (b k) (b (k + 1)) := by
    intro k hlt
    have hval_le : hilbertFunction n I (e + k + 1) ≤ gotzmannNatVal (b k) (e + k + 1) := by
      have hcard_eq : (leadingMonomSet n I (e + k)).card =
          (monomSet (n + 1) (e + k)).card - hilbertFunction n I (e + k) := by
        have := hilbertFunction_add_card_leadingMonomSet n I (e + k)
        omega
      have hsh_mac := macaulay_shadow_theorem (n + 1) (e + k) (leadingMonomSet n I (e + k))
        (leadingMonomSet_subset n I (e + k))
      rw [hcard_eq] at hsh_mac
      have hsh_sub : upperShadow (leadingMonomSet n I (e + k)) ⊆ leadingMonomSet n I (e + k + 1) :=
        upperShadow_leadingMonomSet_subset n I (e + k)
      have hcard_le : (upperShadow (initialLexSegment (n + 1) (e + k)
          ((monomSet (n + 1) (e + k)).card - hilbertFunction n I (e + k)))).card ≤
          (leadingMonomSet n I (e + k + 1)).card :=
        hsh_mac.trans (Finset.card_le_card hsh_sub)
      have hL_init_sub : initialLexSegment (n + 1) (e + k)
          ((monomSet (n + 1) (e + k)).card - hilbertFunction n I (e + k)) ⊆
          monomSet (n + 1) (e + k) :=
        ((isInitialLexSegment_iff _ _ _).mp (isInitialLexSegment_initialLexSegment _ _ _)).1
      have hcomp_eq : gotzmannNatVal (b k) (e + k + 1) =
          (monomSet (n + 1) (e + k + 1)).card -
            (upperShadow (initialLexSegment (n + 1) (e + k)
              ((monomSet (n + 1) (e + k)).card - hilbertFunction n I (e + k)))).card := by
        rw [← hb_sh k, card_finalShadowComplement_sdiff hL_init_sub]
      have hsum1 := hilbertFunction_add_card_leadingMonomSet n I (e + k + 1)
      omega
    have hstrict := gotzmannNatVal_strictMono_lex
      (d := e + k + 1) ((isGotzmannPartitionLe_iff n _).mp (hb_le k)).1
      ((isGotzmannPartitionLe_iff n _).mp (hb_le (k + 1))).1
      ((hb_len k).trans (Nat.le_succ _))
      (by simpa [add_assoc] using hb_len (k + 1)) hlt
    have hnext := hb_val (k + 1)
    rw [show e + (k + 1) = e + k + 1 by omega] at hnext
    omega
  -- Step 4: By well-foundedness, `b k` stabilizes at some `lam` for `k ≥ K₀`.
  obtain ⟨K₀, lam, hlam_le, hlam_eq⟩ := exists_stabilizes_of_partitionLex_antitone n b hb_le hb_anti
  refine ⟨lam, hlam_le, (hasHilbertPolynomial_iff n I (gotzmannPoly lam)).mpr
    ⟨e + K₀ + lam.length, fun d hd ↦ ?_⟩⟩
  have hdeq : d = e + (d - e) := by omega
  have hbk : b (d - e) = lam := hlam_eq (d - e) (by omega)
  have hval := hb_val (d - e)
  rw [← hdeq, hbk] at hval
  rw [eval_gotzmannPoly_natCast_eq_gotzmannNatVal
    ((isGotzmannPartitionLe_iff n lam).mp hlam_le).1 (by omega), hval]

/-! ## Converse Direction of Theorem 1: Explicit Monomial Ideal `I_λ` -/

/-- The downward-closed set of standard monomials for a Gotzmann partition `lam` in `n + 1`
variables: `α 0 < lam.length` and `α j = 0` for all `j > lam[α 0]`. -/
def gotzmannStandardSet (n : ℕ) (lam : List ℕ) : Set (Fin (n + 1) →₀ ℕ) :=
  {α | α 0 < lam.length ∧ ∀ j : Fin (n + 1), 1 ≤ j.val → lam.getD (α 0) 0 < j.val → α j = 0}

private theorem gotzmannStandardSet_downward_closed {n : ℕ} {lam : List ℕ}
    (hlam : IsGotzmannPartition lam) {α β : Fin (n + 1) →₀ ℕ}
    (hα : α ∈ gotzmannStandardSet n lam) (hle : β ≤ α) :
    β ∈ gotzmannStandardSet n lam := by
  have hlam' := (isGotzmannPartition_iff lam).mp hlam
  have hβ0 : β 0 ≤ α 0 := hle 0
  refine ⟨lt_of_le_of_lt hβ0 hα.1, fun j hj1 hjgt ↦ ?_⟩
  have hlam_ge : lam.getD (α 0) 0 ≤ lam.getD (β 0) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hα.1, List.getElem?_eq_getElem (lt_of_le_of_lt hβ0 hα.1)]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hβ0 with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hlam'.1 (β 0) (α 0) (lt_of_le_of_lt hβ0 hα.1) hα.1 hlt
  have hαj : α j = 0 := hα.2 j hj1 (lt_of_le_of_lt hlam_ge hjgt)
  have hβj : β j ≤ α j := hle j
  omega

/-- The explicit monomial ideal `I_λ ⊆ ℂ[x₀, ..., x_n]` whose standard monomials are
`gotzmannStandardSet n lam` (giving Hilbert polynomial `gotzmannPoly lam`). -/
noncomputable def gotzmannIdeal (n : ℕ) (lam : List ℕ) (hlam : IsGotzmannPartition lam) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {f | ∀ α ∈ f.support, α ∉ gotzmannStandardSet n lam}
  add_mem' {f g} hf hg α hα := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
    · exact hf α h
    · exact hg α h
  zero_mem' α hα := by simp at hα
  smul_mem' g {f} hf α hα := by
    have hcoeff : (g * f).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_mul] at hcoeff
    have hex : ∃ p ∈ Finset.antidiagonal α, g.coeff p.1 * f.coeff p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcoeff (Finset.sum_eq_zero hall)
    rcases hex with ⟨⟨β, γ⟩, hp, hne⟩
    have hγ_supp : γ ∈ f.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hα_eq : β + γ = α := Finset.mem_antidiagonal.mp hp
    intro hα_std
    exact hf γ hγ_supp (gotzmannStandardSet_downward_closed hlam hα_std (hα_eq ▸ le_add_self))

/-- `gotzmannIdeal n lam hlam` is a homogeneous ideal. -/
theorem isHomogeneousIdeal_gotzmannIdeal {n : ℕ} {lam : List ℕ}
    (hlam : IsGotzmannPartition lam) :
    IsHomogeneousIdeal n (gotzmannIdeal n lam hlam) := by
  rw [isHomogeneousIdeal_iff]
  intro f hf d α hα
  have hcoeff : (MvPolynomial.homogeneousComponent d f).coeff α ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hα
  rw [MvPolynomial.coeff_homogeneousComponent] at hcoeff
  have hfα : f.coeff α ≠ 0 := by
    intro h0; simp [h0] at hcoeff
  exact hf α (MvPolynomial.mem_support_iff.mpr hfα)

/-- `gotzmannIdeal n lam hlam` is nonzero (`x₀^{|lam|} ∈ gotzmannIdeal`). -/
theorem gotzmannIdeal_ne_bot {n : ℕ} {lam : List ℕ} (hlam : IsGotzmannPartition lam) :
    gotzmannIdeal n lam hlam ≠ ⊥ := by
  intro hbot
  have hmem : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ lam.length ∈
      gotzmannIdeal n lam hlam := by
    intro α hα
    have hpow : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ lam.length =
        MvPolynomial.monomial (Finsupp.single 0 lam.length) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hpow, MvPolynomial.support_monomial] at hα
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hα
    subst hα
    intro hstd
    have := hstd.1
    simp at this
  rw [hbot, Submodule.mem_bot] at hmem
  have hne : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ lam.length ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
  exact hne hmem

/-- `gotzmannIdeal n lam hlam` has Hilbert polynomial `gotzmannPoly lam`. -/
theorem hasHilbertPolynomial_gotzmannIdeal {n : ℕ} {lam : List ℕ}
    (hlam : IsGotzmannPartitionLe n lam) :
    HasHilbertPolynomial n (gotzmannIdeal n lam ((isGotzmannPartitionLe_iff n lam).mp hlam).1)
      (gotzmannPoly lam) := by
  classical
  have hlam' := (isGotzmannPartitionLe_iff n lam).mp hlam
  have hlamG := hlam'.1
  let I := gotzmannIdeal n lam hlamG
  -- Identify `leadingMonomSet n I d` with non-standard monomials of degree `d`.
  have hlead_eq : ∀ d : ℕ, leadingMonomSet n I d =
      (monomSet (n + 1) d).filter fun α ↦ α ∉ gotzmannStandardSet n lam := by
    intro d
    ext α
    rw [mem_leadingMonomSet_iff, Finset.mem_filter]
    constructor
    · rintro ⟨hα, f, hfI, hlead⟩
      refine ⟨hα, ?_⟩
      exact ((mem_idealHomogeneousComponent_iff n I d f).mp hfI) α
        (MvPolynomial.mem_support_iff.mpr hlead.1)
    · rintro ⟨hα, hnot⟩
      refine ⟨hα, ?_⟩
      have hhom : (MvPolynomial.monomial α (1 : ℂ)).IsHomogeneous d := by
        intro β hβ
        rw [MvPolynomial.coeff_monomial] at hβ
        have hβα : α = β := by by_contra hne; simp [hne] at hβ
        rw [← hβα]
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using mem_monomSet_iff.mp hα
      refine ⟨⟨MvPolynomial.monomial α 1, hhom⟩, ?_, ?_⟩
      · rw [mem_idealHomogeneousComponent_iff]
        intro β hβ
        rw [MvPolynomial.support_monomial] at hβ
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hβ
        rwa [hβ]
      · refine ⟨by simp, fun β hβ ↦ ?_⟩
        rw [MvPolynomial.support_monomial] at hβ
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hβ
        exact Or.inl hβ
  -- Hence `hilbertFunction n I d` equals the cardinality of standard monomials of degree `d`.
  have hhilb_eq : ∀ d : ℕ, hilbertFunction n I d =
      ((monomSet (n + 1) d).filter fun α ↦ α ∈ gotzmannStandardSet n lam).card := by
    intro d
    have hsum := hilbertFunction_add_card_leadingMonomSet n I d
    rw [hlead_eq d] at hsum
    have hpart := Finset.card_filter_add_card_filter_not (s := monomSet (n + 1) d)
      (p := fun α ↦ α ∈ gotzmannStandardSet n lam)
    omega
  -- For `d ≥ lam.length`, count standard monomials of degree `d` by slicing on `i = α 0`.
  rw [hasHilbertPolynomial_iff]
  refine ⟨lam.length, fun d hd ↦ ?_⟩
  rw [eval_gotzmannPoly_natCast_eq_gotzmannNatVal hlamG hd, hhilb_eq d]
  congr 1
  symm
  let stdD : Finset (Fin (n + 1) →₀ ℕ) :=
    (monomSet (n + 1) d).filter fun α ↦ α ∈ gotzmannStandardSet n lam
  have hpart : stdD = Finset.univ.biUnion fun i : Fin lam.length ↦
      stdD.filter fun α ↦ α 0 = i.val := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · intro hα
      exact ⟨⟨α 0, (Finset.mem_filter.mp hα).2.1⟩, hα, rfl⟩
    · rintro ⟨_, hα, _⟩; exact hα
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin lam.length)) : Set (Fin lam.length))
      (fun i : Fin lam.length ↦ stdD.filter fun α ↦ α 0 = i.val) := by
    intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    exact hne (Fin.ext (by omega))
  change stdD.card = gotzmannNatVal lam d
  rw [hpart, Finset.card_biUnion hdisj, gotzmannNatVal_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Biject `{α ∈ stdD | α 0 = i}` with `monomSet (lam.get i) (d - i.val)`.
  have hlam_i_pos : 1 ≤ lam.get i := ((isGotzmannPartition_iff lam).mp hlamG).2 _ (List.get_mem _ _)
  have hlam_i_le : lam.get i ≤ n := hlam'.2 _ (List.get_mem _ _)
  let emb : (Fin (lam.get i) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun β ↦
    Finsupp.equivFunOnFinite.symm fun j : Fin (n + 1) ↦
      if j.val = 0 then i.val
      else if hj : j.val - 1 < lam.get i then β ⟨j.val - 1, hj⟩
      else 0
  have hemb_card : (stdD.filter fun α ↦ α 0 = i.val).card =
      (monomSet (lam.get i) (d - i.val)).card := by
    refine Finset.card_bij (fun α _ ↦
        Finsupp.equivFunOnFinite.symm fun r : Fin (lam.get i) ↦
          α ⟨r.val + 1, by omega⟩) ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter] at hα
      rcases Finset.mem_filter.mp hα.1 with ⟨hα_m, hα_std⟩
      have hα0 : α 0 = i.val := hα.2
      rw [mem_monomSet_iff] at hα_m ⊢
      have hsplit : ∑ j : Fin (n + 1), α j =
          α 0 + ∑ r : Fin (lam.get i), α ⟨r.val + 1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        have hsub_sum : ∑ j : Fin n, α j.succ =
            (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j.val < lam.get i), α j.succ) +
            (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ j.val < lam.get i), α j.succ) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsub_sum]
        have hzero_hi : ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ j.val < lam.get i),
            α j.succ = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hge : lam.get i ≤ j.val := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
          have hgetD : lam.getD (α 0) 0 = lam.get i := by
            rw [hα0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
            simp [List.get_eq_getElem]
          exact hα_std.2 j.succ (by simp) (by rw [hgetD]; simp; omega)
        rw [hzero_hi, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (lam.get i) → ℕ) h)
        · intro r _
          exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hlam_i_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
        · intro j _; rfl
      change ∑ r : Fin (lam.get i), α ⟨r.val + 1, by omega⟩ = d - i.val
      omega
    · intro α₁ hα₁ α₂ hα₂ heq
      rw [Finset.mem_filter] at hα₁ hα₂
      have hα₁_std := (Finset.mem_filter.mp hα₁.1).2
      have hα₂_std := (Finset.mem_filter.mp hα₂.1).2
      ext j
      by_cases hj0 : j.val = 0
      · have hj' : j = 0 := Fin.ext hj0
        subst hj'; rw [hα₁.2, hα₂.2]
      · by_cases hjlt : j.val ≤ lam.get i
        · have h1 := congrArg (fun f : Fin (lam.get i) →₀ ℕ ↦ f ⟨j.val - 1, by omega⟩) heq
          have hj_eq : (⟨(j.val - 1) + 1, by omega⟩ : Fin (n + 1)) = j :=
            Fin.ext (by dsimp; omega)
          simpa [hj_eq] using h1
        · have hgetD₁ : lam.getD (α₁ 0) 0 = lam.get i := by
            rw [hα₁.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
            simp [List.get_eq_getElem]
          have hgetD₂ : lam.getD (α₂ 0) 0 = lam.get i := by
            rw [hα₂.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
            simp [List.get_eq_getElem]
          rw [hα₁_std.2 j (by omega) (by omega), hα₂_std.2 j (by omega) (by omega)]
    · intro β hβ
      refine ⟨emb β, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hemb0 : emb β 0 = i.val := by simp [emb]
        refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hemb0⟩
        · rw [mem_monomSet_iff, Fin.sum_univ_succ]
          have hβ_sum : ∑ r : Fin (lam.get i), β r = d - i.val := mem_monomSet_iff.mp hβ
          have hrest : ∑ j : Fin n, emb β j.succ = ∑ r : Fin (lam.get i), β r := by
            have hsub_sum : ∑ j : Fin n, emb β j.succ =
                (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j.val < lam.get i),
                  emb β j.succ) +
                (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ j.val < lam.get i),
                  emb β j.succ) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            rw [hsub_sum]
            have hzero_hi :
                ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ j.val < lam.get i),
                  emb β j.succ = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hge : ¬ j.val < lam.get i := (Finset.mem_filter.mp hj).2
              change (if j.succ.val = 0 then i.val
                else if hj' : j.succ.val - 1 < lam.get i then β ⟨j.succ.val - 1, hj'⟩ else 0) = 0
              simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                hge, ↓reduceDIte]
            rw [hzero_hi, add_zero]
            refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (lam.get i) → ℕ) h)
            · intro r _
              exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hlam_i_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
            · intro j hj
              have hjlt : j.val < lam.get i := (Finset.mem_filter.mp hj).2
              change (if j.succ.val = 0 then i.val
                else if hj' : j.succ.val - 1 < lam.get i then β ⟨j.succ.val - 1, hj'⟩ else 0) = _
              simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                hjlt, ↓reduceDIte]
          rw [hemb0, hrest, hβ_sum]
          omega
        · refine ⟨by rw [hemb0]; exact i.isLt, fun j hj1 hjgt ↦ ?_⟩
          have hgetD : lam.getD (emb β 0) 0 = lam.get i := by
            rw [hemb0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
            simp [List.get_eq_getElem]
          have hnot : ¬ j.val - 1 < lam.get i := by omega
          change (if j.val = 0 then i.val
            else if hj' : j.val - 1 < lam.get i then β ⟨j.val - 1, hj'⟩ else 0) = 0
          simp only [show j.val ≠ 0 by omega, ↓reduceIte, hnot, ↓reduceDIte]
      · ext r
        simp [emb]
  rw [hemb_card, card_monomSet_eq_multichoose, Nat.multichoose_eq]
  rw [show lam.get i + (d - i.val) - 1 = d + lam.get i - (i.val + 1) by omega]
  rw [← Nat.choose_symm (show d - i.val ≤ d + lam.get i - (i.val + 1) by omega)]
  congr 1; omega

/-! ## Theorem 1 (`main.tex:46-48`) and Zero-Ideal Clarification -/

/-- **Theorem 1** (`main.tex:46-48`, Macaulay 1927): for `R = ℂ[x₀, ..., x_n]` and `p ∈ ℚ[X]`,
there exists a nonzero homogeneous ideal `I ⊆ R` whose quotient `R / I` has Hilbert polynomial `p`
if and only if `p = ∑_{i=1}^r choose (x + λ_i - i) (λ_i - 1)` for some integer partition
`λ = (λ₁, ..., λ_r)` with `n ≥ λ₁ ≥ ... ≥ λ_r ≥ 1`. -/
theorem macaulay_hilbertPolynomial_iff (n : ℕ) (p : ℚ[X]) :
    (∃ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
        IsHomogeneousIdeal n I ∧ I ≠ ⊥ ∧ HasHilbertPolynomial n I p) ↔
      ∃ lam : List ℕ, IsGotzmannPartitionLe n lam ∧ p = gotzmannPoly lam := by
  constructor
  · rintro ⟨I, hI_hom, hI_ne, hIp⟩
    obtain ⟨lam, hlam_le, hI_gotz⟩ := exists_gotzmann_hilbertPolynomial_of_ne_bot hI_hom hI_ne
    exact ⟨lam, hlam_le, hIp.unique hI_gotz⟩
  · rintro ⟨lam, hlam_le, rfl⟩
    have hlamG := ((isGotzmannPartitionLe_iff n lam).mp hlam_le).1
    exact ⟨gotzmannIdeal n lam hlamG, isHomogeneousIdeal_gotzmannIdeal hlamG,
      gotzmannIdeal_ne_bot hlamG, hasHilbertPolynomial_gotzmannIdeal hlam_le⟩

/-- The zero ideal `⊥ ⊆ ℂ[x₀, ..., x_n]` is homogeneous and has Hilbert polynomial
`choose (x + n) n = gotzmannPoly [n + 1]`. -/
theorem zeroIdeal_hilbertPolynomial (n : ℕ) :
    IsHomogeneousIdeal n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) ∧
      HasHilbertPolynomial n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (gotzmannPoly [n + 1]) := by
  refine ⟨(isHomogeneousIdeal_iff n ⊥).mpr fun f hf d ↦ by
    rw [Submodule.mem_bot] at hf ⊢
    simp [hf], (hasHilbertPolynomial_iff n ⊥ (gotzmannPoly [n + 1])).mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have hlead0 : leadingMonomSet n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) d = ∅ := by
    ext α
    rw [mem_leadingMonomSet_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _ ⟨f, hfI, hlead⟩
    have hf0 : (f : MvPolynomial (Fin (n + 1)) ℂ) = 0 := by
      rw [mem_idealHomogeneousComponent_iff, Submodule.mem_bot] at hfI
      exact hfI
    exact hlead.1 (by simp [hf0])
  have hhilb : hilbertFunction n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) d =
      (d + n).choose n := by
    have hsum := hilbertFunction_add_card_leadingMonomSet n ⊥ d
    rw [hlead0, Finset.card_empty, add_zero, card_monomSet_succ] at hsum
    exact hsum
  rw [hhilb, gotzmannPoly_singleton, eval_gotzmannTerm_natCast (by omega) (by omega)]
  simp

/-- **Clarification witness for Theorem 1 (`I = ⊥`)**: the zero ideal's Hilbert polynomial
`gotzmannPoly [n + 1]` cannot be represented as `gotzmannPoly λ` with `λ₁ ≤ n`. -/
theorem zeroIdeal_hilbertPolynomial_not_gotzmannLe (n : ℕ) :
    ¬ ∃ lam : List ℕ, IsGotzmannPartitionLe n lam ∧ gotzmannPoly [n + 1] = gotzmannPoly lam := by
  rintro ⟨lam, hlam_le, heq⟩
  have h1 : IsGotzmannPartition [n + 1] :=
    isGotzmannPartition_cons.mpr ⟨by omega, by simp, isGotzmannPartition_nil⟩
  have hlam' := (isGotzmannPartitionLe_iff n lam).mp hlam_le
  have hlist_eq : [n + 1] = lam := gotzmannPoly_injective h1 hlam'.1 heq
  have hle := hlam'.2 (n + 1) (by rw [← hlist_eq]; exact List.mem_cons_self ..)
  omega

/-- Full classification of Hilbert polynomials of all homogeneous ideals (including `I = ⊥`)
in `ℂ[x₀, ..., x_n]`. -/
theorem macaulay_hilbertPolynomial_all_ideals_iff (n : ℕ) (p : ℚ[X]) :
    (∃ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
        IsHomogeneousIdeal n I ∧ HasHilbertPolynomial n I p) ↔
      p = gotzmannPoly [n + 1] ∨
        ∃ lam : List ℕ, IsGotzmannPartitionLe n lam ∧ p = gotzmannPoly lam := by
  constructor
  · rintro ⟨I, hI_hom, hIp⟩
    by_cases hI : I = ⊥
    · subst hI
      exact Or.inl (hIp.unique (zeroIdeal_hilbertPolynomial n).2)
    · exact Or.inr ((macaulay_hilbertPolynomial_iff n p).mp ⟨I, hI_hom, hI, hIp⟩)
  · rintro (rfl | h)
    · exact ⟨⊥, (zeroIdeal_hilbertPolynomial n).1, (zeroIdeal_hilbertPolynomial n).2⟩
    · rcases (macaulay_hilbertPolynomial_iff n p).mpr h with ⟨I, hI_hom, _, hIp⟩
      exact ⟨I, hI_hom, hIp⟩

end Papers.arxiv_2405_12886
