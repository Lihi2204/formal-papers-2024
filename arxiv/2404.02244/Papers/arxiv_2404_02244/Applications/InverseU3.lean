module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Papers.arxiv_2404_02244.Applications.CombinatorialPFR
public import Papers.arxiv_2404_02244.Applications.QuadraticPhase
public import Papers.arxiv_2404_02244.Applications.SkewKernelSymmetry

/-!
# Polynomial Gowers $U^3$ Inverse Theorem in Odd Prime Characteristic

Formalization of `Corollary \label{inverse-cor}` and Appendix C of
`arXiv:2404.02244`: deduction of the polynomial Gowers $U^3(\mathbb{F}_p^n)$ inverse theorem in
odd prime characteristic `p` from the combinatorial Marton conjecture in bounded-torsion abelian
groups under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2404_02244.CombinatorialPFRBoundedTorsion`: uniform-constant statement of
  `Theorem \label{mainthm}` across bounded-torsion abelian groups (`G : Type u`, `m ≥ 2`).
- `Papers.arxiv_2404_02244.gowers_u3_inverse_odd_prime_of_cov_bound`: explicit-constant
  polynomial Gowers $U^3(\mathbb{F}_p^n)$ inverse theorem from a uniform subgroup-covering bound.
- `Papers.arxiv_2404_02244.gowers_u3_inverse_odd_prime_of_combinatorial`: uniform-constant
  `Corollary \label{inverse-cor}` from `CombinatorialPFRBoundedTorsion`
  (Appendix C `\label{u3-app}`).

## Source correspondence
- `main.tex`: `Corollary \label{inverse-cor}` and Appendix C.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02244

section PopularPhaseGraph

/-- Extracting a dense popular-frequency set `H'` and frequency map `ξ : V → V` from a lower
bound `AddCommGroup.gowersNorm 3 f ≥ η` on a `1`-bounded function `f : (Fin n → ZMod p) → ℂ`. -/
theorem exists_popular_phase_graph_of_gowersNorm_three {p n : ℕ} [Fact (Nat.Prime p)]
    {f : (Fin n → ZMod p) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hfU3 : η ≤ AddCommGroup.gowersNorm 3 f) :
    ∃ (H' : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)),
      H'.Nonempty ∧
      ((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) ≤ (H'.card : ℝ) ∧
      (∀ h ∈ H', η ^ 4 / 2 ≤
        ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
          f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))‖) ∧
      (∀ h ξ' : Fin n → ZMod p,
        ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
          f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ' ⬝ᵥ x))‖ ≤ 1) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hcardV : Fintype.card (Fin n → ZMod p) = p ^ n := by
    simp [ZMod.card, Fintype.card_fin]
  let corr : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun h ξ' ↦
    ((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ' ⬝ᵥ x))
  let charOf : (Fin n → ZMod p) → AddChar (Fin n → ZMod p) ℂ := fun ξ' ↦
    { toFun := fun x ↦ ZMod.stdAddChar (ξ' ⬝ᵥ x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by rw [dotProduct_add, AddChar.map_add_eq_mul] }
  have hcoeff_eq (h ξ' : Fin n → ZMod p) :
      AddChar.charFourierCoeff (AddCommGroup.mulDeriv h f) (charOf ξ') = corr h ξ' := by
    rw [AddChar.charFourierCoeff_apply, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
      Finset.card_univ, hcardV, Nat.cast_pow]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddCommGroup.mulDeriv_apply]
    congr 1
    rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
    simp [charOf, dotProduct_neg]
  have hderiv_bound (h x : Fin n → ZMod p) :
      ‖AddCommGroup.mulDeriv h f x‖ ≤ 1 := by
    rw [AddCommGroup.mulDeriv_apply, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hcorr_le_one (h ξ' : Fin n → ZMod p) : ‖corr h ξ'‖ ≤ 1 := by
    rw [← hcoeff_eq h ξ']
    exact (AddChar.norm_charFourierCoeff_le_gowersNorm_two _ _).trans
      (AddCommGroup.gowersNorm_le_one_of_norm_le_one (by decide : 1 ≤ 2) (hderiv_bound h))
  let H' : Finset (Fin n → ZMod p) :=
    Finset.univ.filter fun h ↦ ∃ ξ' : Fin n → ZMod p, η ^ 4 / 2 ≤ ‖corr h ξ'‖
  have hU2_not_mem (h : Fin n → ZMod p) (hh : h ∉ H') :
      (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 ≤ η ^ 8 / 4 := by
    have hall : ∀ ξ' : Fin n → ZMod p, ‖corr h ξ'‖ < η ^ 4 / 2 := by
      intro ξ'
      by_contra! hle
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ⟨ξ', hle⟩⟩)
    obtain ⟨χ_max, _, hχ_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun χ : AddChar (Fin n → ZMod p) ℂ ↦
        ‖AddChar.charFourierCoeff (AddCommGroup.mulDeriv h f) χ‖ ^ 2)
    obtain ⟨ξ_max, hξ_max⟩ := exists_dotProduct_eq_addChar χ_max
    have hχ_eq : AddChar.charFourierCoeff (AddCommGroup.mulDeriv h f) χ_max = corr h ξ_max := by
      rw [← hcoeff_eq h ξ_max, AddChar.charFourierCoeff_apply, AddChar.charFourierCoeff_apply]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      have hx : χ_max x = charOf ξ_max x := hξ_max x
      rw [hx]
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty
        (fun χ : AddChar (Fin n → ZMod p) ℂ ↦
          ‖AddChar.charFourierCoeff (AddCommGroup.mulDeriv h f) χ‖ ^ 2)) ≤ (η ^ 4 / 2) ^ 2 := by
      rw [hχ_max, hχ_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hall ξ_max).le 2
    have hexp_le : (𝔼 x : Fin n → ZMod p, ‖AddCommGroup.mulDeriv h f x‖ ^ 2) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun x _ ↦
        pow_le_one₀ (norm_nonneg _) (hderiv_bound h x)
    calc (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4
        ≤ (Finset.univ.sup' Finset.univ_nonempty
            (fun χ : AddChar (Fin n → ZMod p) ℂ ↦
              ‖AddChar.charFourierCoeff (AddCommGroup.mulDeriv h f) χ‖ ^ 2)) *
            (𝔼 x : Fin n → ZMod p, ‖AddCommGroup.mulDeriv h f x‖ ^ 2) :=
          AddChar.gowersNorm_two_pow_four_le_sup_mul_expect _
      _ ≤ (η ^ 4 / 2) ^ 2 * 1 :=
          mul_le_mul hsup_le hexp_le (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = η ^ 8 / 4 := by ring
  have hU2_mem (h : Fin n → ZMod p) :
      (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 ≤ 1 := by
    have h1 := AddCommGroup.gowersNorm_le_one_of_norm_le_one (by decide : 1 ≤ 2) (hderiv_bound h)
    exact (pow_le_pow_left₀ (AddCommGroup.gowersNorm_nonneg (by decide : 1 ≤ 2) _) h1 4).trans_eq
      (one_pow 4)
  have havg_U2 : η ^ 8 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p,
        (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 := by
    have h8 : η ^ 8 ≤ (AddCommGroup.gowersNorm 3 f) ^ 8 :=
      pow_le_pow_left₀ hη0.le hfU3 8
    rw [show (8 : ℕ) = 2 ^ 3 by rfl,
      AddCommGroup.gowersNorm_pow_two_pow (by decide : 1 ≤ 3) f,
      AddCommGroup.gowersBoxDiag_succ_eq_expect_mulDeriv (by decide : 1 ≤ 2) f] at h8
    have hre : ((𝔼 h : Fin n → ZMod p,
        AddCommGroup.gowersBoxDiag 2 (AddCommGroup.mulDeriv h f)) : ℂ).re =
        𝔼 h : Fin n → ZMod p,
          (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 := by
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
        div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have h4 :=
        AddCommGroup.gowersNorm_pow_two_pow (by decide : 1 ≤ 2) (AddCommGroup.mulDeriv h f)
      simpa using h4.symm
    rw [hre, Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.card_univ, hcardV,
      Nat.cast_pow] at h8
    exact h8
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) n
  have hsum_U2 : ((p : ℝ) ^ n) * η ^ 8 ≤
      (H'.card : ℝ) + ((p : ℝ) ^ n) * (η ^ 8 / 4) := by
    have h1 : ((p : ℝ) ^ n) * η ^ 8 ≤ ∑ h : Fin n → ZMod p,
        (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left havg_U2 hp_pos.le
      have hcancel : ((p : ℝ) ^ n) * (((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p,
          (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) =
          ∑ h : Fin n → ZMod p, (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4 := by
        field_simp [hp_pos.ne']
      exact hmul.trans_eq hcancel
    have hsplit : (∑ h : Fin n → ZMod p,
          (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) =
        (∑ h ∈ H', (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) +
        (∑ h ∈ Finset.univ \ H', (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) :=
      ((Finset.sum_sdiff (Finset.filter_subset _ _)).symm).trans (add_comm _ _)
    rw [hsplit] at h1
    have hs1 : (∑ h ∈ H', (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) ≤
        (H'.card : ℝ) := by
      calc (∑ h ∈ H', (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4)
          ≤ ∑ _h ∈ H', (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ hU2_mem h
        _ = (H'.card : ℝ) := by simp
    have hs2 : (∑ h ∈ Finset.univ \ H',
          (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4) ≤
        ((p : ℝ) ^ n) * (η ^ 8 / 4) := by
      calc (∑ h ∈ Finset.univ \ H',
            (AddCommGroup.gowersNorm 2 (AddCommGroup.mulDeriv h f)) ^ 4)
          ≤ ∑ _h ∈ Finset.univ \ H', (η ^ 8 / 4) :=
            Finset.sum_le_sum fun h hh ↦ hU2_not_mem h (Finset.mem_sdiff.mp hh).2
        _ ≤ ∑ _h ∈ (Finset.univ : Finset (Fin n → ZMod p)), (η ^ 8 / 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
        _ = ((p : ℝ) ^ n) * (η ^ 8 / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcardV, Nat.cast_pow]
    linarith
  have hH'_card : ((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) ≤ (H'.card : ℝ) := by
    have hη8_pos : 0 < η ^ 8 := pow_pos hη0 8
    have hprod_pos : 0 < η ^ 8 * ((p : ℝ) ^ n) := mul_pos hη8_pos hp_pos
    linarith
  have hH'_ne : H'.Nonempty := by
    rw [← Finset.card_pos, ← @Nat.cast_pos ℝ]
    have hpos : 0 < ((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) := by positivity
    linarith
  let ξ : (Fin n → ZMod p) → (Fin n → ZMod p) := fun h ↦
    if hh : h ∈ H' then Classical.choose (Finset.mem_filter.mp hh).2 else 0
  have hξ_spec : ∀ h ∈ H', η ^ 4 / 2 ≤ ‖corr h (ξ h)‖ := by
    intro h hh
    dsimp only [ξ]
    simp only [hh, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_filter.mp hh).2
  exact ⟨H', ξ, hH'_ne, hH'_card, hξ_spec, hcorr_le_one⟩

/-- Four-fold Cauchy–Schwarz / Gowers box energy lower bound (`[Proposition 5.4]{gt-inverseu3}`):
the graph `Γ' = {(h, ξ h) | h ∈ H'}` satisfies `E[Γ'] ≥ (η ^ 48 / 256) * (#Γ') ^ 3`. -/
theorem addEnergy_popular_phase_graph_ge {p n : ℕ} [Fact (Nat.Prime p)]
    {f : (Fin n → ZMod p) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η)
    {H' : Finset (Fin n → ZMod p)} {ξ : (Fin n → ZMod p) → (Fin n → ZMod p)}
    (hH'_card : ((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) ≤ (H'.card : ℝ))
    (hξ_spec : ∀ h ∈ H', η ^ 4 / 2 ≤
      ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))‖) :
    let Γ' := H'.image (fun h ↦ (h, ξ h))
    (η ^ 48 / 256) * (Γ'.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ' Γ' : ℝ) := by
  classical
  intro Γ'
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) n
  have hcardV : Fintype.card (Fin n → ZMod p) = p ^ n := by
    simp [ZMod.card, Fintype.card_fin]
  have hΓ'_card : Γ'.card = H'.card :=
    Finset.card_image_of_injective H' fun _ _ h ↦ (Prod.mk.inj h).1
  have hH'_le_pn : (H'.card : ℝ) ≤ (p : ℝ) ^ n := by
    have h1 : H'.card ≤ Fintype.card (Fin n → ZMod p) := Finset.card_le_univ H'
    rw [hcardV] at h1
    exact_mod_cast h1
  let corr : (Fin n → ZMod p) → ℂ := fun h ↦
    ((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))
  let c : (Fin n → ZMod p) → ℂ := fun h ↦
    if h ∈ H' then starRingEnd ℂ (corr h) / (‖corr h‖ : ℂ) else 0
  have hc_norm (h : Fin n → ZMod p) : ‖c h‖ ≤ 1 := by
    dsimp only [c]
    split_ifs with hh
    · have hpos : 0 < ‖corr h‖ := lt_of_lt_of_le (by positivity) (hξ_spec h hh)
      rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hpos.le, div_self hpos.ne']
    · simp
  have hc_mul (h : Fin n → ZMod p) (hh : h ∈ H') :
      c h * corr h = (‖corr h‖ : ℂ) := by
    have hpos : 0 < ‖corr h‖ := lt_of_lt_of_le (by positivity) (hξ_spec h hh)
    have hne : (‖corr h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hc_eq : c h = starRingEnd ℂ (corr h) / (‖corr h‖ : ℂ) := by
      simp [c, hh]
    rw [hc_eq, div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ hne]
  let S : ℂ := ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
    c (y - x) * f y * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ (y - x) ⬝ᵥ x))
  have hS_lower : (η ^ 12 / 4) * ((p : ℝ) ^ n) ^ 2 ≤ ‖S‖ := by
    have hS_eq : S = (p ^ n : ℂ) * ∑ h ∈ H', (‖corr h‖ : ℂ) := by
      have hreindex : S = ∑ x : Fin n → ZMod p, ∑ h : Fin n → ZMod p,
          c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact (Fintype.sum_equiv (Equiv.addLeft x)
          (fun h ↦ c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x)))
          (fun y ↦ c (y - x) * f y * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ (y - x) ⬝ᵥ x)))
          fun h ↦ by simp [add_sub_cancel_left]).symm
      rw [hreindex, Finset.sum_comm]
      have hfilter : (∑ h : Fin n → ZMod p, ∑ x : Fin n → ZMod p,
            c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))) =
          ∑ h ∈ H', ∑ x : Fin n → ZMod p,
            c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x)) := by
        refine (Finset.sum_subset (Finset.subset_univ H') fun h _ hh ↦ ?_).symm
        simp [c, hh]
      rw [hfilter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hp_neC : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
      have hterm : (∑ x : Fin n → ZMod p,
            c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))) =
          (p ^ n : ℂ) * (c h * corr h) := by
        dsimp only [corr]
        have h1 : (∑ x : Fin n → ZMod p,
              c h * f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))) =
            c h * ∑ x : Fin n → ZMod p,
              f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]
        calc c h * ∑ x : Fin n → ZMod p,
              f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))
            = ((p ^ n : ℂ) * ((p ^ n : ℂ)⁻¹)) * (c h * ∑ x : Fin n → ZMod p,
                f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x))) := by
                rw [mul_inv_cancel₀ hp_neC, one_mul]
          _ = (p ^ n : ℂ) * (c h * (((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
                f (x + h) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ h ⬝ᵥ x)))) := by ring
      rw [hterm, hc_mul h hh]
    rw [hS_eq, ← Complex.ofReal_sum, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    have hsum_ge : (H'.card : ℝ) * (η ^ 4 / 2) ≤ ∑ h ∈ H', ‖corr h‖ := by
      calc (H'.card : ℝ) * (η ^ 4 / 2)
          = ∑ _h ∈ H', (η ^ 4 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ H', ‖corr h‖ := Finset.sum_le_sum fun h hh ↦ hξ_spec h hh
    calc (η ^ 12 / 4) * ((p : ℝ) ^ n) ^ 2
        = ((p : ℝ) ^ n) * (((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) * (η ^ 4 / 2)) := by ring
      _ ≤ ((p : ℝ) ^ n) * ((H'.card : ℝ) * (η ^ 4 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hH'_card (by positivity)) hp_pos.le
      _ ≤ ((p : ℝ) ^ n) * ∑ h ∈ H', ‖corr h‖ :=
          mul_le_mul_of_nonneg_left hsum_ge hp_pos.le
  -- First Cauchy–Schwarz over `y`
  let g : (Fin n → ZMod p) → ℂ := fun y ↦
    ∑ x : Fin n → ZMod p, c (y - x) * starRingEnd ℂ (f x) * ZMod.stdAddChar (-(ξ (y - x) ⬝ᵥ x))
  have hCS1 : ‖S‖ ^ 2 ≤ ((p : ℝ) ^ n) * ∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 := by
    have hS_fg : S = ∑ y : Fin n → ZMod p, f y * g y := by
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [g]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htri : ‖S‖ ≤ ∑ y : Fin n → ZMod p, ‖f y‖ * ‖g y‖ := by
      rw [hS_fg]
      exact (norm_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun y _ ↦ (norm_mul _ _).le)
    have hcs := (pow_le_pow_left₀ (norm_nonneg S) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y ↦ ‖f y‖) (fun y ↦ ‖g y‖))
    have hf_sq : (∑ y : Fin n → ZMod p, ‖f y‖ ^ 2) ≤ (p : ℝ) ^ n := by
      calc (∑ y : Fin n → ZMod p, ‖f y‖ ^ 2)
          ≤ ∑ _y : Fin n → ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum fun y _ ↦ pow_le_one₀ (norm_nonneg _) (hf y)
        _ = (p : ℝ) ^ n := by rw [Finset.sum_const, nsmul_one, Finset.card_univ, hcardV,
            Nat.cast_pow]
    exact hcs.trans (mul_le_mul_of_nonneg_right hf_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  -- Second Cauchy–Schwarz over `(x₁, x₂)`
  let K : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun x₁ x₂ ↦
    ∑ y : Fin n → ZMod p, c (y - x₁) * starRingEnd ℂ (c (y - x₂)) *
      ZMod.stdAddChar (-(ξ (y - x₁) ⬝ᵥ x₁) + (ξ (y - x₂) ⬝ᵥ x₂))
  have hCS2 : (∑ y : Fin n → ZMod p, ‖g y‖ ^ 2) ^ 2 ≤
      ((p : ℝ) ^ n) ^ 2 * ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ‖K x₁ x₂‖ ^ 2 := by
    have hexp : (∑ y : Fin n → ZMod p, ‖g y‖ ^ 2) ≤
        ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ‖f x₁‖ * ‖f x₂‖ * ‖K x₁ x₂‖ := by
      have hC : ((∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 : ℝ) : ℂ) =
          ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p,
            (starRingEnd ℂ (f x₁) * f x₂) * K x₁ x₂ := by
        simp only [Complex.ofReal_sum, Complex.ofReal_pow]
        simp_rw [← Complex.mul_conj']
        have hy (y : Fin n → ZMod p) : g y * starRingEnd ℂ (g y) =
            ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p,
              (starRingEnd ℂ (f x₁) * f x₂) *
                (c (y - x₁) * starRingEnd ℂ (c (y - x₂)) *
                  ZMod.stdAddChar (-(ξ (y - x₁) ⬝ᵥ x₁) + (ξ (y - x₂) ⬝ᵥ x₂))) := by
          dsimp only [g]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
            AddChar.map_add_eq_mul]
          ring
        simp_rw [hy]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        dsimp only [K]
        rw [Finset.mul_sum]
      have hre := congr_arg Complex.re hC
      rw [Complex.ofReal_re] at hre
      rw [hre, Complex.re_sum]
      refine Finset.sum_le_sum fun x₁ _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun x₂ _ ↦ (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
    rw [← Finset.sum_product'] at hexp ⊢
    have hcs := (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hexp 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
        (fun q : (Fin n → ZMod p) × (Fin n → ZMod p) ↦ ‖f q.1‖ * ‖f q.2‖)
        (fun q : (Fin n → ZMod p) × (Fin n → ZMod p) ↦ ‖K q.1 q.2‖))
    have hf2 : (∑ q ∈ (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Finset.univ,
          (‖f q.1‖ * ‖f q.2‖) ^ 2) ≤ ((p : ℝ) ^ n) ^ 2 := by
      calc (∑ q ∈ (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Finset.univ,
            (‖f q.1‖ * ‖f q.2‖) ^ 2)
          ≤ ∑ _q ∈ (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Finset.univ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have h1 : ‖f q.1‖ * ‖f q.2‖ ≤ 1 :=
              (mul_le_mul (hf q.1) (hf q.2) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            exact pow_le_one₀ (by positivity) h1
        _ = ((p : ℝ) ^ n) ^ 2 := by
            rw [Finset.sum_const, nsmul_one, Finset.card_product, Finset.card_univ, hcardV,
              Nat.cast_mul, Nat.cast_pow, sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hf2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  -- Quadruple counting via orthogonality in `x₁`
  have hquad_energy : (∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ‖K x₁ x₂‖ ^ 2) ≤
      ((p : ℝ) ^ n) * (Finset.addEnergy Γ' Γ' : ℝ) := by
    let V := Fin n → ZMod p
    let term4 : V → V → V → V → ℂ := fun x₁ a₁ b₁ a₂ ↦
      let b₂ := a₂ - a₁ + b₁
      c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
        ZMod.stdAddChar (((ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂) ⬝ᵥ x₁) +
          ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))
    have hK_reidx : ((∑ x₁ : V, ∑ x₂ : V, ‖K x₁ x₂‖ ^ 2 : ℝ) : ℂ) =
        ∑ a₁ : V, ∑ b₁ : V, ∑ a₂ : V, ∑ x₁ : V, term4 x₁ a₁ b₁ a₂ := by
      have h1 : ((∑ x₁ : V, ∑ x₂ : V, ‖K x₁ x₂‖ ^ 2 : ℝ) : ℂ) =
          ∑ x₁ : V, ∑ x₂ : V, ∑ y : V, ∑ y' : V,
            term4 x₁ (y - x₁) (y - x₂) (y' - x₁) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_pow]
        simp_rw [← Complex.mul_conj']
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
        dsimp only [K]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
          ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
        dsimp only [term4]
        have hb₂ : (y' - x₁) - (y - x₁) + (y - x₂) = y' - x₂ := by abel
        have hexp : -(ξ (y - x₁) ⬝ᵥ x₁) + (ξ (y - x₂) ⬝ᵥ x₂) +
            -(-(ξ (y' - x₁) ⬝ᵥ x₁) + (ξ (y' - x₂) ⬝ᵥ x₂)) =
            ((ξ (y' - x₁) + ξ (y - x₂) - ξ (y - x₁) - ξ (y' - x₂)) ⬝ᵥ x₁) +
              ((ξ (y - x₂) - ξ (y' - x₂)) ⬝ᵥ ((y - x₁) - (y - x₂))) := by
          have hdiff : (y - x₁) - (y - x₂) = x₂ - x₁ := by abel
          rw [hdiff, sub_dotProduct, sub_dotProduct, sub_dotProduct, add_dotProduct,
            dotProduct_sub, dotProduct_sub]
          ring
        rw [hb₂]
        calc c (y - x₁) * starRingEnd ℂ (c (y - x₂)) *
              ZMod.stdAddChar (-(ξ (y - x₁) ⬝ᵥ x₁) + ξ (y - x₂) ⬝ᵥ x₂) *
              (starRingEnd ℂ (c (y' - x₁)) * c (y' - x₂) *
                ZMod.stdAddChar (-(-(ξ (y' - x₁) ⬝ᵥ x₁) + ξ (y' - x₂) ⬝ᵥ x₂)))
            = c (y - x₁) * starRingEnd ℂ (c (y - x₂)) *
                starRingEnd ℂ (c (y' - x₁)) * c (y' - x₂) *
                (ZMod.stdAddChar (-(ξ (y - x₁) ⬝ᵥ x₁) + ξ (y - x₂) ⬝ᵥ x₂) *
                  ZMod.stdAddChar (-(-(ξ (y' - x₁) ⬝ᵥ x₁) + ξ (y' - x₂) ⬝ᵥ x₂))) := by ring
          _ = c (y - x₁) * starRingEnd ℂ (c (y - x₂)) *
                starRingEnd ℂ (c (y' - x₁)) * c (y' - x₂) *
                ZMod.stdAddChar
                  (((ξ (y' - x₁) + ξ (y - x₂) - ξ (y - x₁) - ξ (y' - x₂)) ⬝ᵥ x₁) +
                    ((ξ (y - x₂) - ξ (y' - x₂)) ⬝ᵥ ((y - x₁) - (y - x₂)))) := by
              rw [← AddChar.map_add_eq_mul, hexp]
      rw [h1]
      let e : (V × V × V × V) ≃ (V × V × V × V) :=
        { toFun := fun q ↦
            (q.2.2.2, q.2.2.2 + q.1 - q.2.1, q.2.2.2 + q.1, q.2.2.2 + q.2.2.1)
          invFun := fun r ↦
            (r.2.2.1 - r.1, r.2.2.1 - r.2.1, r.2.2.2 - r.1, r.1)
          left_inv := fun q ↦ by
            rcases q with ⟨a₁, b₁, a₂, x₁⟩
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> (dsimp only; abel)
          right_inv := fun r ↦ by
            rcases r with ⟨x₁, x₂, y, y'⟩
            refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; abel) }
      have hflat1 : (∑ x₁ : V, ∑ x₂ : V, ∑ y : V, ∑ y' : V,
            term4 x₁ (y - x₁) (y - x₂) (y' - x₁)) =
          ∑ r : V × V × V × V, term4 r.1 (r.2.2.1 - r.1) (r.2.2.1 - r.2.1) (r.2.2.2 - r.1) := by
        simp_rw [← Finset.sum_product', Finset.univ_product_univ]
      have hflat2 : (∑ a₁ : V, ∑ b₁ : V, ∑ a₂ : V, ∑ x₁ : V, term4 x₁ a₁ b₁ a₂) =
          ∑ q : V × V × V × V, term4 q.2.2.2 q.1 q.2.1 q.2.2.1 := by
        simp_rw [← Finset.sum_product', Finset.univ_product_univ]
      rw [hflat1, hflat2]
      refine (Fintype.sum_equiv e
        (fun q ↦ term4 q.2.2.2 q.1 q.2.1 q.2.2.1)
        (fun r ↦ term4 r.1 (r.2.2.1 - r.1) (r.2.2.1 - r.2.1) (r.2.2.2 - r.1))
        fun q ↦ ?_).symm
      rcases q with ⟨a₁, b₁, a₂, x₁⟩
      simp only [e, Equiv.coe_fn_mk]
      congr 1 <;> abel
    have hinner_x₁ (a₁ b₁ a₂ : V) :
        (∑ x₁ : V, term4 x₁ a₁ b₁ a₂) =
          let b₂ := a₂ - a₁ + b₁
          if ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁ then
            (p ^ n : ℂ) * (c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
              ZMod.stdAddChar ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))
          else 0 := by
      dsimp only [term4]
      let b₂ := a₂ - a₁ + b₁
      have hfactor : (∑ x₁ : V,
            c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
              ZMod.stdAddChar (((ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂) ⬝ᵥ x₁) +
                ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))) =
          (c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
            ZMod.stdAddChar ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁))) *
          ∑ x₁ : V, ZMod.stdAddChar ((ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂) ⬝ᵥ x₁) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [AddChar.map_add_eq_mul]
        ring
      rw [hfactor, ZMod.sum_stdAddChar_dotProduct]
      have hiff : ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂ = 0 ↔ ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁ :=
        ⟨fun h1 ↦ by
            calc ξ a₁ + ξ b₂ = (ξ a₂ + ξ b₁) - (ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂) := by abel
              _ = ξ a₂ + ξ b₁ := by rw [h1, sub_zero],
          fun h1 ↦ by rw [← h1]; abel⟩
      by_cases hξ_eq : ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁
      · have h0 : ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂ = 0 := hiff.mpr hξ_eq
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hξ_eq hn)]
        ring
      · have h0 : ξ a₂ + ξ b₁ - ξ a₁ - ξ b₂ ≠ 0 := mt hiff.mp hξ_eq
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hξ_eq), mul_zero]
    let Q_good : Finset (V × V × V) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun t : V × V × V ↦
        let a₁ := t.1
        let b₁ := t.2.1
        let a₂ := t.2.2
        let b₂ := a₂ - a₁ + b₁
        a₁ ∈ H' ∧ b₁ ∈ H' ∧ a₂ ∈ H' ∧ b₂ ∈ H' ∧ ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁
    have hre := congr_arg Complex.re hK_reidx
    rw [Complex.ofReal_re] at hre
    rw [hre]
    simp_rw [hinner_x₁]
    have hsum_Q : (∑ a₁ : V, ∑ b₁ : V, ∑ a₂ : V,
          (let b₂ := a₂ - a₁ + b₁
           if ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁ then
             (p ^ n : ℂ) * (c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
               ZMod.stdAddChar ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))
           else 0)).re ≤ ((p : ℝ) ^ n) * (Q_good.card : ℝ) := by
      have hflat : (∑ a₁ : V, ∑ b₁ : V, ∑ a₂ : V,
            (let b₂ := a₂ - a₁ + b₁
             if ξ a₁ + ξ b₂ = ξ a₂ + ξ b₁ then
               (p ^ n : ℂ) * (c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
                 ZMod.stdAddChar ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))
             else 0)) =
          ∑ t ∈ Q_good,
            (let a₁ := t.1
             let b₁ := t.2.1
             let a₂ := t.2.2
             let b₂ := a₂ - a₁ + b₁
             (p ^ n : ℂ) * (c a₁ * starRingEnd ℂ (c b₁) * starRingEnd ℂ (c a₂) * c b₂ *
               ZMod.stdAddChar ((ξ b₁ - ξ b₂) ⬝ᵥ (a₁ - b₁)))) := by
        simp_rw [← Finset.sum_product', Finset.univ_product_univ]
        conv_lhs => rw [← Finset.sum_filter]
        have hsub_Q : Q_good ⊆
            (Finset.univ : Finset (V × V × V)).filter
              (fun t ↦ ξ t.1 + ξ (t.2.2 - t.1 + t.2.1) = ξ t.2.2 + ξ t.2.1) := by
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨Finset.mem_univ t, ht.2.2.2.2.2⟩
        refine (Finset.sum_subset hsub_Q fun t ht hnotQ ↦ ?_).symm
        rw [Finset.mem_filter] at ht
        by_cases ha₁ : t.1 ∈ H'
        · by_cases hb₁ : t.2.1 ∈ H'
          · by_cases ha₂ : t.2.2 ∈ H'
            · by_cases hb₂ : t.2.2 - t.1 + t.2.1 ∈ H'
              · exfalso
                apply hnotQ
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ t, ha₁, hb₁, ha₂, hb₂, ht.2⟩
              · have hc0 : c (t.2.2 - t.1 + t.2.1) = 0 := by simp [c, hb₂]
                rw [hc0]
                ring
            · have hc0 : c t.2.2 = 0 := by simp [c, ha₂]
              rw [hc0, RingHom.map_zero]
              ring
          · have hc0 : c t.2.1 = 0 := by simp [c, hb₁]
            rw [hc0, RingHom.map_zero]
            ring
        · have hc0 : c t.1 = 0 := by simp [c, ha₁]
          rw [hc0]
          ring
      rw [hflat, Complex.re_sum]
      calc ∑ t ∈ Q_good,
            ((p ^ n : ℂ) * (c t.1 * starRingEnd ℂ (c t.2.1) * starRingEnd ℂ (c t.2.2) *
              c (t.2.2 - t.1 + t.2.1) *
              ZMod.stdAddChar ((ξ t.2.1 - ξ (t.2.2 - t.1 + t.2.1)) ⬝ᵥ (t.1 - t.2.1)))).re
          ≤ ∑ _t ∈ Q_good, ((p : ℝ) ^ n) := by
            refine Finset.sum_le_sum fun t _ ↦ (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, Complex.norm_conj, AddChar.norm_apply, mul_one]
            have hprod_le : ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ * ‖c (t.2.2 - t.1 + t.2.1)‖ ≤ 1 := by
              have h1 : ‖c t.1‖ * ‖c t.2.1‖ ≤ 1 :=
                (mul_le_mul (hc_norm t.1) (hc_norm t.2.1) (norm_nonneg _) zero_le_one).trans_eq
                  (mul_one 1)
              have h2 : ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ ≤ 1 :=
                (mul_le_mul h1 (hc_norm t.2.2) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
              exact (mul_le_mul h2 (hc_norm _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul_of_nonneg_left hprod_le hp_pos.le).trans_eq (mul_one _)
        _ = ((p : ℝ) ^ n) * (Q_good.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hQ_le_energy : Q_good.card ≤ Finset.addEnergy Γ' Γ' := by
      rw [Finset.addEnergy]
      refine Finset.card_le_card_of_injOn
        (fun t : V × V × V ↦
          (((t.1, ξ t.1), (t.2.2, ξ t.2.2)),
           ((t.2.2 - t.1 + t.2.1, ξ (t.2.2 - t.1 + t.2.1)), (t.2.1, ξ t.2.1)))) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        obtain ⟨_, ha₁, hb₁, ha₂, hb₂, hξ_eq⟩ := ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product]
        refine ⟨⟨⟨Finset.mem_image_of_mem _ ha₁, Finset.mem_image_of_mem _ ha₂⟩,
          Finset.mem_image_of_mem _ hb₂, Finset.mem_image_of_mem _ hb₁⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          abel
        · simp only [Prod.snd_add]
          exact hξ_eq
      · intro t₁ _ t₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1.1 (Prod.ext h.2.2.1 h.1.2.1)
    exact hsum_Q.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hQ_le_energy) hp_pos.le)
  have hS4 : ‖S‖ ^ 4 ≤ ((p : ℝ) ^ n) ^ 5 * (Finset.addEnergy Γ' Γ' : ℝ) := by
    have h1 := pow_le_pow_left₀ (sq_nonneg ‖S‖) hCS1 2
    rw [← pow_mul, mul_pow] at h1
    have h2 : ((p : ℝ) ^ n) ^ 2 * (∑ y : Fin n → ZMod p, ‖g y‖ ^ 2) ^ 2 ≤
        ((p : ℝ) ^ n) ^ 4 * ((p : ℝ) ^ n * (Finset.addEnergy Γ' Γ' : ℝ)) := by
      have hcs2' := hCS2.trans (mul_le_mul_of_nonneg_left hquad_energy (sq_nonneg _))
      calc ((p : ℝ) ^ n) ^ 2 * (∑ y : Fin n → ZMod p, ‖g y‖ ^ 2) ^ 2
          ≤ ((p : ℝ) ^ n) ^ 2 * (((p : ℝ) ^ n) ^ 2 *
              (((p : ℝ) ^ n) * (Finset.addEnergy Γ' Γ' : ℝ))) :=
            mul_le_mul_of_nonneg_left hcs2' (sq_nonneg _)
        _ = ((p : ℝ) ^ n) ^ 4 * ((p : ℝ) ^ n * (Finset.addEnergy Γ' Γ' : ℝ)) := by ring
    exact h1.trans (h2.trans_eq (by ring))
  have hS_pow4 : (η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 8 ≤ ‖S‖ ^ 4 := by
    have h4 := pow_le_pow_left₀ (by positivity) hS_lower 4
    have hident : ((η ^ 12 / 4) * ((p : ℝ) ^ n) ^ 2) ^ 4 =
        (η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 8 := by ring
    rwa [hident] at h4
  have hE_pn : (η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 3 ≤ (Finset.addEnergy Γ' Γ' : ℝ) := by
    have h5 : ((p : ℝ) ^ n) ^ 5 * ((η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 3) ≤
        ((p : ℝ) ^ n) ^ 5 * (Finset.addEnergy Γ' Γ' : ℝ) := by
      have hmul_eq : ((p : ℝ) ^ n) ^ 5 * ((η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 3) =
          (η ^ 48 / 256) * ((p : ℝ) ^ n) ^ 8 := by ring
      rw [hmul_eq]
      exact hS_pow4.trans hS4
    exact le_of_mul_le_mul_left h5 (pow_pos hp_pos 5)
  have hΓ'_le_pn : (Γ'.card : ℝ) ^ 3 ≤ ((p : ℝ) ^ n) ^ 3 := by
    rw [hΓ'_card]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH'_le_pn 3
  exact (mul_le_mul_of_nonneg_left hΓ'_le_pn (by positivity)).trans hE_pn

end PopularPhaseGraph

section CombinatorialPFRStatement

/-- Uniform-constant statement of `Theorem \label{mainthm}` (combinatorial Marton conjecture in
bounded-torsion abelian groups): there exist absolute constants `C_cov C_len C_len_exp > 0` such
that for every abelian group `G : Type u` of torsion `m ≥ 2` and every nonempty finite subset
`A ⊆ G` with `#(A + A) ≤ K * #A`, `A` is covered by at most `(2 * K) ^ (C_cov * m^3)` translates
of a finite subgroup `H ≤ G` with `Nat.card H ≤ #A` and `H ⊆ ℓ A - ℓ A` for some
`ℓ ≤ C_len * (2 + m * Real.log K) ^ (C_len_exp * m^3 * Real.log m)`. -/
def CombinatorialPFRBoundedTorsion.{u} : Prop :=
  ∃ C_cov C_len C_len_exp : ℝ, 0 < C_cov ∧ 0 < C_len ∧ 0 < C_len_exp ∧
    ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {m : ℕ},
      2 ≤ m → (∀ g : G, m • g = 0) →
      ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
        ((A + A).card : ℝ) ≤ K * A.card →
        ∃ (H' : AddSubgroup G) (_ : Finite H') (T : Finset G) (ℓ' : ℕ),
          (A : Set G) ⊆ (T : Set G) + (H' : Set G) ∧
          (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (m : ℝ) ^ 3) ∧
          Nat.card H' ≤ A.card ∧
          (H' : Set G) ⊆ iterSumSet ℓ' (A : Set G) - iterSumSet ℓ' (A : Set G) ∧
          (ℓ' : ℝ) ≤
            C_len * (2 + (m : ℝ) * Real.log K) ^ (C_len_exp * (m : ℝ) ^ 3 * Real.log m)

/-- Definitional unfolding of `CombinatorialPFRBoundedTorsion`. -/
theorem combinatorialPFRBoundedTorsion_def.{u} :
    CombinatorialPFRBoundedTorsion.{u} ↔
      ∃ C_cov C_len C_len_exp : ℝ, 0 < C_cov ∧ 0 < C_len ∧ 0 < C_len_exp ∧
        ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {m : ℕ},
          2 ≤ m → (∀ g : G, m • g = 0) →
          ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
            ((A + A).card : ℝ) ≤ K * A.card →
            ∃ (H' : AddSubgroup G) (_ : Finite H') (T : Finset G) (ℓ' : ℕ),
              (A : Set G) ⊆ (T : Set G) + (H' : Set G) ∧
              (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (m : ℝ) ^ 3) ∧
              Nat.card H' ≤ A.card ∧
              (H' : Set G) ⊆ iterSumSet ℓ' (A : Set G) - iterSumSet ℓ' (A : Set G) ∧
              (ℓ' : ℝ) ≤
                C_len * (2 + (m : ℝ) * Real.log K) ^ (C_len_exp * (m : ℝ) ^ 3 * Real.log m) :=
  Iff.rfl

end CombinatorialPFRStatement

section GowersU3Inverse

/-- Extracting a linear-phase subset `H''₀ ⊆ H'` of explicit density from a uniform subgroup
covering bound on `(Fin n → ZMod p) × (Fin n → ZMod p)` (Steps 1 and 2 of Appendix C
`\label{u3-app}`). -/
theorem exists_linear_phase_subset_of_cov_bound
    {p n : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    {C_cov : ℝ} (hC_cov : 0 < C_cov)
    (hCov : ∀ (A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))), A.Nonempty →
      ∀ (K : ℝ), ((A + A).card : ℝ) ≤ K * A.card →
        ∃ (H' : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
          (T : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))),
          (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) ⊆ (T : Set _) + (H' : Set _) ∧
          (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (p : ℝ) ^ 3) ∧
          Nat.card H' ≤ A.card)
    {f : (Fin n → ZMod p) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hfU3 : η ≤ AddCommGroup.gowersNorm 3 f) :
    ∃ (H' H''₀ : Finset (Fin n → ZMod p))
      (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
      (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (ξ₀ : Fin n → ZMod p),
      H''₀ ⊆ H' ∧
      (∀ h ∈ H', η ^ 4 / 2 ≤
        ‖((p ^ n : ℂ)⁻¹) *
          ∑ x : Fin n → ZMod p,
            f (x + h) * starRingEnd ℂ (f x) *
              (ZMod.stdAddChar (-(ξ h ⬝ᵥ x)) : ℂ)‖) ∧
      (∀ h ∈ H''₀, ξ h = (2 : ZMod p) • M h + ξ₀) ∧
      (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) ≤
        (H''₀.card : ℝ) := by
  classical
  let V := Fin n → ZMod p
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_three_le : 3 ≤ p := by
    have h2 := hp_prime.two_le
    rcases hp with ⟨k, rfl⟩
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hinvη_ge_two : 2 ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hη0]
    linarith
  have hcardV : Fintype.card V = p ^ n := by
    simp [V, ZMod.card, Fintype.card_fin]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hval : ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val := congr_arg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hp_three_le] at hval
    omega
  -- Step 1: Popular frequency graph `Γ'` and Balog–Szemerédi–Gowers subset `Γ''`
  obtain ⟨H', ξ, hH'_ne, hH'_card, hξ_spec, _⟩ :=
    exists_popular_phase_graph_of_gowersNorm_three hf hη0 hfU3
  let Γ' : Finset (V × V) := H'.image (fun h ↦ (h, ξ h))
  have hΓ'_ne : Γ'.Nonempty := hH'_ne.image _
  have hΓ'_card : Γ'.card = H'.card :=
    Finset.card_image_of_injective H' fun _ _ h ↦ (Prod.mk.inj h).1
  have hΓ'_card_ge : ((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n) ≤ (Γ'.card : ℝ) := by
    rw [hΓ'_card]
    exact hH'_card
  have hΓ'_card_le : (Γ'.card : ℝ) ≤ (p : ℝ) ^ n := by
    rw [hΓ'_card]
    have h1 : H'.card ≤ Fintype.card V := Finset.card_le_univ H'
    rw [hcardV] at h1
    exact_mod_cast h1
  let c₀ : ℝ := η ^ 48 / 256
  have hc₀_pos : 0 < c₀ := by positivity
  have hE_Γ' : c₀ * (Γ'.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ' Γ' : ℝ) :=
    addEnergy_popular_phase_graph_ge hf hη0 hH'_card hξ_spec
  obtain ⟨Γ'', hΓ''_sub, hΓ''_ne, hΓ''_card_ge, _, hΓ''_sum⟩ :=
    Finset.balog_szemeredi_gowers_self_add hΓ'_ne hc₀_pos hE_Γ'
  have hΓ''_card_low : (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) ≤ (Γ''.card : ℝ) := by
    have h1 : (c₀ / 8) * (((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n)) ≤ (Γ''.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hΓ'_card_ge (by positivity)).trans hΓ''_card_ge
    have hid : (c₀ / 8) * (((1 / 2 : ℝ) * η ^ 8) * ((p : ℝ) ^ n)) =
        (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) := by
      dsimp only [c₀]
      ring
    rwa [hid] at h1
  have hΓ''_card_high : (Γ''.card : ℝ) ≤ (p : ℝ) ^ n :=
    (by exact_mod_cast Finset.card_le_card hΓ''_sub : (Γ''.card : ℝ) ≤ (Γ'.card : ℝ)).trans
      hΓ'_card_le
  let K : ℝ := 2 ^ 204 * (η ^ 960)⁻¹
  have hK_pos : 0 < K := by positivity
  have hΓ''_double : ((Γ'' + Γ'').card : ℝ) ≤ K * (Γ''.card : ℝ) := by
    have hΓ'_le : (Γ'.card : ℝ) ≤ (8 / c₀) * (Γ''.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
      linarith
    calc ((Γ'' + Γ'').card : ℝ)
        ≤ 2 ^ 41 / c₀ ^ 19 * (Γ'.card : ℝ) := hΓ''_sum
      _ ≤ 2 ^ 41 / c₀ ^ 19 * ((8 / c₀) * (Γ''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hΓ'_le (by positivity)
      _ = K * (Γ''.card : ℝ) := by
          dsimp only [K, c₀]
          field_simp
          ring
  have h2K_le : 2 * K ≤ η ^ (-1165 : ℝ) := by
    have h2_205 : (2 : ℝ) ^ 205 ≤ (η⁻¹) ^ 205 :=
      pow_le_pow_left₀ (by positivity) hinvη_ge_two 205
    have hpow_eq : (η⁻¹) ^ 205 * (η⁻¹) ^ 960 = (η⁻¹) ^ (1165 : ℕ) := by ring
    have hrpow_eq : (η⁻¹) ^ (1165 : ℕ) = η ^ (-1165 : ℝ) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hη0.le, ← Real.rpow_neg hη0.le]
      norm_num
    calc 2 * K
        = (2 : ℝ) ^ 205 * (η⁻¹) ^ 960 := by
            dsimp only [K]
            rw [inv_pow]
            ring
      _ ≤ (η⁻¹) ^ 205 * (η⁻¹) ^ 960 :=
          mul_le_mul_of_nonneg_right h2_205 (by positivity)
      _ = η ^ (-1165 : ℝ) := hpow_eq.trans hrpow_eq
  -- Step 2: Apply subgroup covering bound on `V × V` and decompose subgroup `H`
  obtain ⟨H, T, hΓ''_cov, hT_card, hH_card_le⟩ :=
    hCov Γ'' hΓ''_ne K hΓ''_double
  have hT_card_bound : (T.card : ℝ) ≤ η ^ (-1165 * C_cov * (p : ℝ) ^ 3) := by
    have hp3_nonneg : 0 ≤ C_cov * (p : ℝ) ^ 3 := by positivity
    calc (T.card : ℝ)
        ≤ (2 * K) ^ (C_cov * (p : ℝ) ^ 3) := hT_card
      _ ≤ (η ^ (-1165 : ℝ)) ^ (C_cov * (p : ℝ) ^ 3) :=
          Real.rpow_le_rpow (by positivity) h2K_le hp3_nonneg
      _ = η ^ (-1165 * C_cov * (p : ℝ) ^ 3) := by
          rw [← Real.rpow_mul hη0.le]
          ring_nf
  let H₀ : AddSubgroup V := fstProjAddSubgroup H
  let H₁ : AddSubgroup V := sndKerAddSubgroup H
  have hH_fact : Nat.card H = Nat.card H₀ * Nat.card H₁ :=
    card_eq_card_fstProj_mul_card_sndKer H
  let H'' : Finset V := Γ''.image Prod.fst
  have hH''_ne : H''.Nonempty := hΓ''_ne.image _
  have hH''_card : H''.card = Γ''.card := by
    refine Finset.card_image_of_injOn fun u hu v hv huv ↦ ?_
    have hu' := Finset.mem_image.mp (hΓ''_sub hu)
    have hv' := Finset.mem_image.mp (hΓ''_sub hv)
    obtain ⟨a, _, rfl⟩ := hu'
    obtain ⟨b, _, rfl⟩ := hv'
    dsimp only at huv
    subst huv
    rfl
  let H₀fin : Finset V := (Set.toFinite (H₀ : Set V)).toFinset
  have hH₀fin_card : H₀fin.card = Nat.card H₀ := by
    have hf : H₀fin = Finset.univ.filter (fun x : V ↦ x ∈ H₀) := by ext x; simp [H₀fin]
    rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hH''_cov : H'' ⊆ T.biUnion (fun t ↦ H₀fin.image (fun x ↦ t.1 + x)) := by
    intro h hh
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh
    have hu_cov : u ∈ (T : Set (V × V)) + (H : Set (V × V)) := hΓ''_cov hu
    obtain ⟨t, ht, w, hw, htw⟩ := hu_cov
    rw [Finset.mem_biUnion]
    refine ⟨t, ht, Finset.mem_image.mpr ⟨w.1, ?_, ?_⟩⟩
    · rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_fstProjAddSubgroup_iff]
      exact ⟨w.2, hw⟩
    · exact congr_arg Prod.fst htw
  have hH''_le_TH₀ : (H''.card : ℝ) ≤ (T.card : ℝ) * (Nat.card H₀ : ℝ) := by
    have h1 : H''.card ≤ T.card * H₀fin.card :=
      (Finset.card_le_card hH''_cov).trans
        ((Finset.card_biUnion_le).trans (by
          calc ∑ t ∈ T, (H₀fin.image (fun x ↦ t.1 + x)).card
              ≤ ∑ _t ∈ T, H₀fin.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
            _ = T.card * H₀fin.card := by rw [Finset.sum_const, smul_eq_mul]))
    rw [hH₀fin_card] at h1
    exact_mod_cast h1
  have hH₀_card_ge : (1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) ≤
      (Nat.card H₀ : ℝ) := by
    have h1 : (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) ≤
        η ^ (-1165 * C_cov * (p : ℝ) ^ 3) * (Nat.card H₀ : ℝ) := by
      have hlow : (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) ≤ (H''.card : ℝ) := by
        rw [hH''_card]
        exact hΓ''_card_low
      exact hlow.trans (hH''_le_TH₀.trans
        (mul_le_mul_of_nonneg_right hT_card_bound (Nat.cast_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left h1
      (Real.rpow_pos_of_pos hη0 (1165 * C_cov * (p : ℝ) ^ 3)).le
    have hcancel_lhs : η ^ (1165 * C_cov * (p : ℝ) ^ 3) *
        ((1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n)) =
        (1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) := by
      have h56 : η ^ (56 : ℕ) = η ^ (56 : ℝ) := (Real.rpow_natCast η 56).symm
      rw [h56]
      calc η ^ (1165 * C_cov * (p : ℝ) ^ 3) * ((1 / 4096 : ℝ) * η ^ (56 : ℝ) * ((p : ℝ) ^ n))
          = (1 / 4096 : ℝ) * (η ^ (1165 * C_cov * (p : ℝ) ^ 3) * η ^ (56 : ℝ)) *
              ((p : ℝ) ^ n) := by ring
        _ = (1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) := by
            rw [← Real.rpow_add hη0]
            ring_nf
    have hcancel_rhs : η ^ (1165 * C_cov * (p : ℝ) ^ 3) *
        (η ^ (-1165 * C_cov * (p : ℝ) ^ 3) * (Nat.card H₀ : ℝ)) = (Nat.card H₀ : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hη0]
      have hzero : 1165 * C_cov * (p : ℝ) ^ 3 + -1165 * C_cov * (p : ℝ) ^ 3 = 0 := by ring
      rw [hzero, Real.rpow_zero, one_mul]
    rwa [hcancel_lhs, hcancel_rhs] at hmul
  have hH₁_card_le : (Nat.card H₁ : ℝ) ≤ 4096 * η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3)) := by
    have hprod_le : (Nat.card H₀ : ℝ) * (Nat.card H₁ : ℝ) ≤ (p : ℝ) ^ n := by
      have h1 : (Nat.card H : ℝ) ≤ (Γ''.card : ℝ) := by exact_mod_cast hH_card_le
      rw [hH_fact, Nat.cast_mul] at h1
      exact h1.trans hΓ''_card_high
    have hlow_prod : ((1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n)) *
        (Nat.card H₁ : ℝ) ≤ (p : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_right hH₀_card_ge (Nat.cast_nonneg _)).trans hprod_le
    have h1 :
        ((1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3)) * (Nat.card H₁ : ℝ) ≤ 1 := by
      have h2 : ((1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) * (Nat.card H₁ : ℝ)) *
          ((p : ℝ) ^ n) ≤ 1 * ((p : ℝ) ^ n) := by
        linarith
      exact le_of_mul_le_mul_right h2 hpn_pos
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_pos (by norm_num : (0 : ℝ) < 4096)
        (Real.rpow_pos_of_pos hη0 (-(56 + 1165 * C_cov * (p : ℝ) ^ 3)))).le
    have hcancel : (4096 * η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3))) *
        (((1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3)) * (Nat.card H₁ : ℝ)) =
        (Nat.card H₁ : ℝ) := by
      have hr : η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3)) *
          η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3) = 1 := by
        rw [← Real.rpow_add hη0, neg_add_cancel, Real.rpow_zero]
      calc (4096 * η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3))) *
            (((1 / 4096 : ℝ) * η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3)) * (Nat.card H₁ : ℝ))
          = (4096 * (1 / 4096 : ℝ)) * (η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3)) *
              η ^ (56 + 1165 * C_cov * (p : ℝ) ^ 3)) * (Nat.card H₁ : ℝ) := by ring
        _ = (Nat.card H₁ : ℝ) := by rw [hr]; ring
    rwa [hcancel, mul_one] at hmul
  -- Linear section `M₀` and `M = 2⁻¹ • M₀`, then pigeonhole for `ξ₀`
  obtain ⟨M₀, hM₀⟩ := exists_linearMap_sub_mem_sndKer H
  let M : V →ₗ[ZMod p] V := (2 : ZMod p)⁻¹ • M₀
  have h2M : (2 : ZMod p) • M = M₀ := by
    dsimp only [M]
    rw [smul_smul, mul_inv_cancel₀ h2_ne, one_smul]
  have h2Mx (x : V) : (2 : ZMod p) • M x = M₀ x := by
    rw [← LinearMap.smul_apply, h2M]
  let H₁fin : Finset V := (Set.toFinite (H₁ : Set V)).toFinset
  have hH₁fin_card : H₁fin.card = Nat.card H₁ := by
    have hf : H₁fin = Finset.univ.filter (fun y : V ↦ y ∈ H₁) := by ext y; simp [H₁fin]
    rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let S_ξ : Finset V := T.image (fun t ↦ t.2 - M₀ t.1) + H₁fin
  have hS_ξ_card : (S_ξ.card : ℝ) ≤ (T.card : ℝ) * (Nat.card H₁ : ℝ) := by
    have h1 : S_ξ.card ≤ T.card * H₁fin.card :=
      (Finset.card_add_le).trans (Nat.mul_le_mul_right _ Finset.card_image_le)
    rw [hH₁fin_card] at h1
    exact_mod_cast h1
  have hmaps_S_ξ : ∀ h ∈ H'', ξ h - (2 : ZMod p) • M h ∈ S_ξ := by
    intro h hh
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh
    have hu' := Finset.mem_image.mp (hΓ''_sub hu)
    obtain ⟨a, _, ha_eq⟩ := hu'
    have ha_fst : a = u.1 := congr_arg Prod.fst ha_eq
    have ha_snd : ξ a = u.2 := congr_arg Prod.snd ha_eq
    have hξu : ξ u.1 = u.2 := by rw [← ha_fst, ha_snd]
    obtain ⟨t, ht, w, hw, htw⟩ := hΓ''_cov hu
    have hw1 : w.2 - M₀ w.1 ∈ H₁ := hM₀ w.1 w.2 hw
    have hu1 : u.1 = t.1 + w.1 := (congr_arg Prod.fst htw).symm
    have hu2 : u.2 = t.2 + w.2 := (congr_arg Prod.snd htw).symm
    have hmem1 : t.2 - M₀ t.1 ∈ T.image (fun t ↦ t.2 - M₀ t.1) :=
      Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hmem2 : w.2 - M₀ w.1 ∈ H₁fin :=
      (Set.Finite.mem_toFinset _).mpr hw1
    have hsum_eq : (t.2 + w.2) - M₀ (t.1 + w.1) = (t.2 - M₀ t.1) + (w.2 - M₀ w.1) := by
      rw [map_add]
      abel
    rw [h2Mx, hξu, hu1, hu2, hsum_eq]
    exact Finset.add_mem_add hmem1 hmem2
  have hS_ξ_ne : S_ξ.Nonempty := by
    obtain ⟨h, hh⟩ := hH''_ne
    exact ⟨_, hmaps_S_ξ h hh⟩
  let fib : V → Finset V := fun ξ₀ ↦ H''.filter (fun h ↦ ξ h - (2 : ZMod p) • M h = ξ₀)
  have hH''_sum_fib : ∑ ξ₀ ∈ S_ξ, (fib ξ₀).card = H''.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext h
      simp only [fib, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hh, _⟩ ↦ hh, fun hh ↦ ⟨_, hmaps_S_ξ h hh, hh, rfl⟩⟩
    · intro x _ y _ hxy
      simp only [fib, Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro h ⟨_, rfl⟩ ⟨_, h2⟩
      exact hxy h2
  have hsum_fib_le : ∑ _ξ₀ ∈ S_ξ, ((H''.card : ℝ) / (S_ξ.card : ℝ)) ≤
      ∑ ξ₀ ∈ S_ξ, ((fib ξ₀).card : ℝ) := by
    have hS_pos : (0 : ℝ) < (S_ξ.card : ℝ) := Nat.cast_pos.mpr hS_ξ_ne.card_pos
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne', ← Nat.cast_sum]
    exact_mod_cast hH''_sum_fib.ge
  obtain ⟨ξ₀, _, hξ₀_fib⟩ := Finset.exists_le_of_sum_le hS_ξ_ne hsum_fib_le
  let H''₀ : Finset V := fib ξ₀
  have hH''₀_card_ge :
      (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) ≤
        (H''₀.card : ℝ) := by
    have hS_pos : (0 : ℝ) < (S_ξ.card : ℝ) := Nat.cast_pos.mpr hS_ξ_ne.card_pos
    have hS_ub : (S_ξ.card : ℝ) ≤ 4096 * η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3)) := by
      calc (S_ξ.card : ℝ)
          ≤ (T.card : ℝ) * (Nat.card H₁ : ℝ) := hS_ξ_card
        _ ≤ η ^ (-1165 * C_cov * (p : ℝ) ^ 3) *
              (4096 * η ^ (-(56 + 1165 * C_cov * (p : ℝ) ^ 3))) :=
            mul_le_mul hT_card_bound hH₁_card_le (Nat.cast_nonneg _) (by positivity)
        _ = 4096 * η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3)) := by
            rw [mul_comm (η ^ (-1165 * C_cov * (p : ℝ) ^ 3)), mul_assoc, ← Real.rpow_add hη0]
            ring_nf
    have h1 : (H''.card : ℝ) ≤ (S_ξ.card : ℝ) * (H''₀.card : ℝ) :=
      ((div_le_iff₀ hS_pos).mp hξ₀_fib).trans_eq (mul_comm _ _)
    have h2 : (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) ≤
        (4096 * η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3))) * (H''₀.card : ℝ) := by
      have hlow : (1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n) ≤ (H''.card : ℝ) := by
        rw [hH''_card]
        exact hΓ''_card_low
      exact hlow.trans (h1.trans (mul_le_mul_of_nonneg_right hS_ub (Nat.cast_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left h2
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4096)
        (Real.rpow_pos_of_pos hη0 (56 + 2330 * C_cov * (p : ℝ) ^ 3))).le
    have hcancel_lhs : ((1 / 4096 : ℝ) * η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3)) *
        ((1 / 4096 : ℝ) * η ^ 56 * ((p : ℝ) ^ n)) =
        (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) := by
      have h56 : η ^ (56 : ℕ) = η ^ (56 : ℝ) := (Real.rpow_natCast η 56).symm
      rw [h56]
      calc ((1 / 4096 : ℝ) * η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3)) *
            ((1 / 4096 : ℝ) * η ^ (56 : ℝ) * ((p : ℝ) ^ n))
          = (1 / 4096 ^ 2 : ℝ) * (η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3) * η ^ (56 : ℝ)) *
              ((p : ℝ) ^ n) := by ring
        _ = (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) := by
            rw [← Real.rpow_add hη0]
            ring_nf
    have hcancel_rhs : ((1 / 4096 : ℝ) * η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3)) *
        ((4096 * η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3))) * (H''₀.card : ℝ)) =
        (H''₀.card : ℝ) := by
      have hr : η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3) *
          η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3)) = 1 := by
        rw [← Real.rpow_add hη0, add_neg_cancel, Real.rpow_zero]
      calc ((1 / 4096 : ℝ) * η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3)) *
            ((4096 * η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3))) * (H''₀.card : ℝ))
          = ((1 / 4096 : ℝ) * 4096) * (η ^ (56 + 2330 * C_cov * (p : ℝ) ^ 3) *
              η ^ (-(56 + 2330 * C_cov * (p : ℝ) ^ 3))) * (H''₀.card : ℝ) := by ring
        _ = (H''₀.card : ℝ) := by rw [hr]; ring
    rwa [hcancel_lhs, hcancel_rhs] at hmul
  have hH''₀_sub : H''₀ ⊆ H' := by
    intro h hh
    have hh_mem := (Finset.mem_filter.mp hh).1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh_mem
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (hΓ''_sub hu)
    have ha_fst : a = u.1 := congr_arg Prod.fst ha_eq
    rwa [← ha_fst]
  have hH''₀_lin : ∀ h ∈ H''₀, ξ h = (2 : ZMod p) • M h + ξ₀ := by
    intro h hh
    have hh_eq := (Finset.mem_filter.mp hh).2
    exact (sub_eq_iff_eq_add.mp hh_eq).trans (add_comm _ _)
  exact ⟨H', H''₀, ξ, M, ξ₀, hH''₀_sub, hξ_spec, hH''₀_lin, hH''₀_card_ge⟩

/-- Extracting a linear-phase subset `H''₀ ⊆ H'` of density `≫ η^{O(p^3)}` with a uniform
constant `C_cov > 0` from `CombinatorialPFRBoundedTorsion` (Steps 1 and 2 of Appendix C
`\label{u3-app}`). -/
theorem exists_linear_phase_subset_of_gowersNorm_three
    (hComb : CombinatorialPFRBoundedTorsion.{0}) :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ {p n : ℕ} [Fact (Nat.Prime p)], Odd p →
        ∀ {f : (Fin n → ZMod p) → ℂ}, (∀ x, ‖f x‖ ≤ 1) →
          ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 → η ≤ AddCommGroup.gowersNorm 3 f →
            ∃ (H' H''₀ : Finset (Fin n → ZMod p))
              (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
              (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (ξ₀ : Fin n → ZMod p),
              H''₀ ⊆ H' ∧
              (∀ h ∈ H', η ^ 4 / 2 ≤
                ‖((p ^ n : ℂ)⁻¹) *
                  ∑ x : Fin n → ZMod p,
                    f (x + h) * starRingEnd ℂ (f x) *
                      (ZMod.stdAddChar (-(ξ h ⬝ᵥ x)) : ℂ)‖) ∧
              (∀ h ∈ H''₀, ξ h = (2 : ZMod p) • M h + ξ₀) ∧
              (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3) * ((p : ℝ) ^ n) ≤
                (H''₀.card : ℝ) := by
  obtain ⟨C_cov, _, _, hC_cov, _, _, hComb_app⟩ := hComb
  refine ⟨C_cov, hC_cov, ?_⟩
  intro p n _ hp f hf η hη0 hηhalf hfU3
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have htors : ∀ g : (Fin n → ZMod p) × (Fin n → ZMod p), p • g = 0 := fun ⟨a, b⟩ ↦ by
    ext i <;> simp [nsmul_eq_mul]
  refine exists_linear_phase_subset_of_cov_bound hp hC_cov (fun A hA K hK ↦ ?_)
    hf hη0 hηhalf hfU3
  obtain ⟨H, _, T, _, hcov, hT, hH, _, _⟩ := hComb_app hp_ge2 htors hA hK
  exact ⟨H, T, hcov, hT, hH⟩

/-- **Explicit-constant polynomial Gowers $U^3$ inverse theorem in odd prime characteristic**
(`Corollary \label{inverse-cor}`, Appendix C `\label{u3-app}`): given a subgroup-covering bound
with exponent `C_cov * p^3` on `(Fin n → ZMod p) × (Fin n → ZMod p)`, every `1`-bounded function
`f : (Fin n → ZMod p) → ℂ` with `‖f‖_{U^3} ≥ η` correlates with a quadratic phase with explicit
constants `c_corr = ((1 / 4096 ^ 2) * (1 / 2)) ^ 17` and `C_exp = 1972 + 39610 * C_cov`
depending only on `C_cov` (independent of `p, n, f, η`). -/
theorem gowers_u3_inverse_odd_prime_of_cov_bound
    {p n : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    {C_cov : ℝ} (hC_cov : 0 < C_cov)
    (hCov : ∀ (A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))), A.Nonempty →
      ∀ (K : ℝ), ((A + A).card : ℝ) ≤ K * A.card →
        ∃ (H' : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
          (T : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))),
          (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) ⊆ (T : Set _) + (H' : Set _) ∧
          (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (p : ℝ) ^ 3) ∧
          Nat.card H' ≤ A.card)
    {f : (Fin n → ZMod p) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hfU3 : η ≤ AddCommGroup.gowersNorm 3 f) :
    ∃ φ : (Fin n → ZMod p) → ZMod p, IsQuadraticPhase φ ∧
      (((1 / 4096 ^ 2 : ℝ) * (1 / 2 : ℝ)) ^ 17) *
          η ^ ((1972 + 39610 * C_cov) * (p : ℝ) ^ 3) ≤
        ‖((Fintype.card (Fin n → ZMod p) : ℂ)⁻¹) *
          ∑ x : Fin n → ZMod p, f x * (ZMod.stdAddChar (-φ x) : ℂ)‖ := by
  classical
  let V := Fin n → ZMod p
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_three_le : 3 ≤ p := by
    have h2 := hp_prime.two_le
    rcases hp with ⟨k, rfl⟩
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hη_le_one : η ≤ 1 := by linarith
  obtain ⟨H', H''₀, ξ, M, ξ₀, hH''₀_sub, hξ_spec, hH''₀_lin, hH''₀_card_ge⟩ :=
    exists_linear_phase_subset_of_cov_bound hp hC_cov hCov hf hη0 hηhalf hfU3
  -- Step 3: Symmetry argument for `L = M - transposeLinearMap M` and globalization to `V`
  let L : V →ₗ[ZMod p] V := M - transposeLinearMap M
  let Wsub : Submodule (ZMod p) V := LinearMap.ker L
  let W : AddSubgroup V := Wsub.toAddSubgroup
  have hL_skew : ∀ u v : V, L u ⬝ᵥ v = -(L v ⬝ᵥ u) := dotProduct_sub_transpose_skew M
  let F₀ : V → ℂ := fun x ↦ f x * ZMod.stdAddChar (-(x ⬝ᵥ M x))
  have hF₀_bound (x : V) : ‖F₀ x‖ ≤ 1 := by
    dsimp only [F₀]
    rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hf x
  have hH''₀_corr : ∀ h ∈ H''₀,
      η ^ 4 / 2 ≤ ‖((p ^ n : ℂ)⁻¹) * ∑ x : V,
        F₀ (x + h) * starRingEnd ℂ (F₀ x) * ZMod.stdAddChar (-((L h + ξ₀) ⬝ᵥ x))‖ := by
    intro h hh
    have hξh : ξ h = (2 : ZMod p) • M h + ξ₀ := hH''₀_lin h hh
    have h1 := hξ_spec h (hH''₀_sub hh)
    rw [hξh] at h1
    have h2 := norm_mulDeriv_quadTwist_eq M ξ₀ h f
    dsimp only at h2
    change η ^ 4 / 2 ≤ ‖((p ^ n : ℂ)⁻¹) * ∑ x : V,
      F₀ (x + h) * starRingEnd ℂ (F₀ x) *
        ZMod.stdAddChar (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x))‖
    rw [h2]
    exact h1
  have hW_lower :=
    card_ker_sub_transpose_ge hp L hL_skew ξ₀ F₀ hF₀_bound H''₀ (by positivity) hH''₀_corr
  let δ₁ : ℝ := (1 / 4096 ^ 2 : ℝ) * η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3)
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨y₀, ξ₁, hy₀_corr⟩ :=
    exists_coset_char_corr_ge_of_fiber_corr Wsub L le_rfl ξ₀ F₀ hF₀_bound H''₀
      hδ₁_pos.le (by positivity) hH''₀_card_ge hH''₀_corr
  have hy₀_corr' : δ₁ * (η ^ 4 / 2) ≤
      ‖((Nat.card W : ℂ)⁻¹) *
        ∑ w ∈ (Set.toFinite (W : Set V)).toFinset,
          (f (y₀ + w) * ZMod.stdAddChar (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + ((0 : V) ⬝ᵥ (y₀ + w))))) *
            ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ := by
    simpa only [F₀, zero_dotProduct, add_zero] using hy₀_corr
  obtain ⟨φ, hφ_quad, hφ_corr⟩ :=
    exists_quadraticPhase_corr_ge_of_coset W M y₀ 0 ξ₁ f hy₀_corr'
  -- Final exponent arithmetic: `(δ₁ * (η ^ 4 / 2)) ^ 17 ≤ (|W| / p^n) * (δ₁ * (η ^ 4 / 2))`
  have hdens_ge : δ₁ ≤ (H''₀.card : ℝ) / ((p : ℝ) ^ n) := by
    rw [le_div_iff₀ hpn_pos]
    exact hH''₀_card_ge
  have hW_dens : (δ₁ * (η ^ 4 / 2)) ^ 16 ≤ (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by
    have h1 : (δ₁ * (η ^ 4 / 2)) ^ 16 ≤
        (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * (η ^ 4 / 2)) ^ 16 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hdens_ge (by positivity)) 16
    exact h1.trans hW_lower
  let c_corr : ℝ := ((1 / 4096 ^ 2 : ℝ) * (1 / 2 : ℝ)) ^ 17
  let C_exp : ℝ := 1972 + 39610 * C_cov
  have hp3_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    exact one_le_pow₀ hp_ge_one
  have hexp_le : 1972 + 39610 * C_cov * (p : ℝ) ^ 3 ≤ C_exp * (p : ℝ) ^ 3 := by
    dsimp only [C_exp]
    rw [add_mul]
    have h1972 : (1972 : ℝ) ≤ 1972 * (p : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hp3_ge_one (by norm_num : (0 : ℝ) ≤ 1972)
      linarith
    linarith
  have hfinal : c_corr * η ^ (C_exp * (p : ℝ) ^ 3) ≤
      ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * (δ₁ * (η ^ 4 / 2)) := by
    have hpow_le : η ^ (C_exp * (p : ℝ) ^ 3) ≤ η ^ (1972 + 39610 * C_cov * (p : ℝ) ^ 3) :=
      Real.rpow_le_rpow_of_exponent_ge hη0 hη_le_one hexp_le
    have hid : (δ₁ * (η ^ 4 / 2)) ^ 17 =
        c_corr * η ^ (1972 + 39610 * C_cov * (p : ℝ) ^ 3) := by
      have h4 : η ^ (4 : ℕ) = η ^ (4 : ℝ) := (Real.rpow_natCast η 4).symm
      rw [h4]
      calc (δ₁ * (η ^ (4 : ℝ) / 2)) ^ 17
          = c_corr * ((η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3)) ^ 17 * (η ^ (4 : ℝ)) ^ 17) := by
              dsimp only [δ₁, c_corr]
              ring
        _ = c_corr * η ^ (1972 + 39610 * C_cov * (p : ℝ) ^ 3) := by
            rw [← Real.rpow_natCast (η ^ (112 + 2330 * C_cov * (p : ℝ) ^ 3)) 17,
              ← Real.rpow_mul hη0.le,
              ← Real.rpow_natCast (η ^ (4 : ℝ)) 17,
              ← Real.rpow_mul hη0.le,
              ← Real.rpow_add hη0]
            congr 2
            push_cast
            ring
    have h17 : (δ₁ * (η ^ 4 / 2)) ^ 17 ≤
        ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * (δ₁ * (η ^ 4 / 2)) := by
      calc (δ₁ * (η ^ 4 / 2)) ^ 17
          = (δ₁ * (η ^ 4 / 2)) ^ 16 * (δ₁ * (η ^ 4 / 2)) := by ring
        _ ≤ ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * (δ₁ * (η ^ 4 / 2)) :=
            mul_le_mul_of_nonneg_right hW_dens (by positivity)
    calc c_corr * η ^ (C_exp * (p : ℝ) ^ 3)
        ≤ c_corr * η ^ (1972 + 39610 * C_cov * (p : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (δ₁ * (η ^ 4 / 2)) ^ 17 := hid.symm
      _ ≤ ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * (δ₁ * (η ^ 4 / 2)) := h17
  exact ⟨φ, hφ_quad, hfinal.trans hφ_corr⟩

/-- **Polynomial Gowers $U^3$ inverse theorem in odd prime characteristic** (`Corollary
\label{inverse-cor}`, deduced from `Theorem \label{mainthm}` via Appendix C `\label{u3-app}`),
with uniform constants `c_corr` and `C_exp` independent of `p, n, f, η`. -/
theorem gowers_u3_inverse_odd_prime_of_combinatorial
    (hComb : CombinatorialPFRBoundedTorsion.{0}) :
    ∃ (c_corr C_exp : ℝ), 0 < c_corr ∧ 0 < C_exp ∧
      ∀ {p n : ℕ} [Fact (Nat.Prime p)], Odd p →
        ∀ {f : (Fin n → ZMod p) → ℂ}, (∀ x, ‖f x‖ ≤ 1) →
          ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 → η ≤ AddCommGroup.gowersNorm 3 f →
            ∃ φ : (Fin n → ZMod p) → ZMod p, IsQuadraticPhase φ ∧
              c_corr * η ^ (C_exp * (p : ℝ) ^ 3) ≤
                ‖((Fintype.card (Fin n → ZMod p) : ℂ)⁻¹) *
                  ∑ x : Fin n → ZMod p, f x * (ZMod.stdAddChar (-φ x) : ℂ)‖ := by
  obtain ⟨C_cov, _, _, hC_cov, _, _, hComb_app⟩ := hComb
  refine ⟨((1 / 4096 ^ 2 : ℝ) * (1 / 2 : ℝ)) ^ 17, 1972 + 39610 * C_cov,
    by positivity, by positivity, ?_⟩
  intro p n _ hp f hf η hη0 hηhalf hfU3
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have htors : ∀ g : (Fin n → ZMod p) × (Fin n → ZMod p), p • g = 0 := fun ⟨a, b⟩ ↦ by
    ext i <;> simp [nsmul_eq_mul]
  refine gowers_u3_inverse_odd_prime_of_cov_bound hp hC_cov (fun A hA K hK ↦ ?_)
    hf hη0 hηhalf hfU3
  obtain ⟨H, _, T, _, hcov, hT, hH, _, _⟩ := hComb_app hp_ge2 htors hA hK
  exact ⟨H, T, hcov, hT, hH⟩

end GowersU3Inverse

end Papers.arxiv_2404_02244

end
