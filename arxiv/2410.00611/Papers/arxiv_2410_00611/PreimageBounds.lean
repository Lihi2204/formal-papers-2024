module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Papers.arxiv_2410_00611.WalshImbalance

import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Preimage Cardinality Bounds, Imbalance Defect, and the Walsh Fourth Moment Identity

Second-moment preimage and collision identities, sharp lower and upper bounds on `imbalance`,
Cauchy–Schwarz bounds on preimage cardinalities in terms of `imbalanceDefect` and `imbalance`
together with their equality characterizations, bent-function specializations, an explicit
counterexample on $\mathbb{F}_2^4 \to \mathbb{F}_2^3$ when $\beta \notin \mathrm{im}(F)$, and the
Walsh fourth-moment differential identity for Lukas Kölsch and Alexandr Polujan, *The combinatorial
structure and value distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* **Second-moment & imbalance identities**: `card_vecSpace`, `card_collisions_eq_add_imbalance`,
  `sum_sq_preimageCard_eq_add_imbalance`, `sum_sq_preimageCard_vecSpace`,
  `imbalance_eq_sum_sq_sub`, `imbalance_of_isBentVectorial`,
  `sum_sq_preimageCard_of_isBentVectorial`, `imbalance_eq_zero_iff_isBalanced`,
  `isBalanced_iff_walshTransform_zero`, `imbalance_le_card_sq_sub`,
  `imbalance_eq_upper_iff_const`, `exists_nat_imbalance_of_le`.
* **Imbalance defect & Cauchy–Schwarz preimage bounds**: `imbalanceDefect_radicand_eq_sum_sq`,
  `imbalanceDefect_radicand_nonneg`, `not_isBalanced_of_imbalanceDefect_ne_zero`,
  `preimageCard_bounds_imbalanceDefect`, `preimageCard_eq_of_eq_imbalanceDefect_bound`,
  `preimageCard_mul_sub_one_eq_of_eq_imbalanceDefect_bound`, `th_cs_general_vecSpace`,
  `preimageCard_bounds_imbalance`, `preimageCard_eq_of_eq_imbalance_bound`, `prop_cs_vecSpace`,
  `sqrt_one_sub_inv_mul_imbalance_of_isBentVectorial`,
  `sqrt_one_sub_inv_mul_imbalance_vecSpace_of_isBentVectorial`,
  `isAlmostBalanced_of_card_imageFinset_eq_two`.
* **Non-image boundary counterexample**: `erratumAlmostBalancedF`,
  `erratum_almostBalanced_nonImage_counterexample`.
* **Walsh fourth moment**: `sum_pow_four_norm_walshTransform_eq_general`,
  `sum_pow_four_norm_walshTransform_eq_mul_sum_sq_diffCount`,
  `sum_pow_four_norm_walshTransform_self`, `sum_pow_four_norm_walshTransform_vecSpace`.

## Source correspondence

* Section 3 (`\label{sec:walsh}`): collision second-moment equation `\label{eq:secondmoment}`,
  Proposition `\label{prop:starting}` and bent specialization, integrality and sharp bounds on
  $\mathrm{Nb}_F$, Theorem `\label{th:cs_general}` (`\label{eq: bounds}`, `\label{eq: defect}`),
  nonnegativity remark for $\Xi(F)$, Proposition `\label{prop:cs}` and bent bound remark,
  zero-frequency Walsh characterization of balancedness, and size-$2$ image remark.
* Section 5.1 (`\label{sec 4.1}`): Walsh fourth-moment differential identity `\label{eq:interm}`.

## Formalization notes

* In Theorem `\label{th:cs_general}` ("Moreover" clause) and Definition `\label{def: AB}`, the
  published text quantifies over $\beta \in \mathbb{F}_p^m$ without repeating the hypothesis
  $|F^{-1}(\beta)| > 0$ ($\beta \in \mathrm{im}(F)$) from `\label{eq: bounds}`. When
  $\frac{p^n}{|\mathrm{im}(F)|} - \Xi(F) = 0$ and $F$ is non-surjective, any $\beta \notin
  \mathrm{im}(F)$ satisfies $|F^{-1}(\beta)| = 0 = \frac{p^n}{|\mathrm{im}(F)|} - \Xi(F)$ while
  nonempty fibers need not have equal sizes. `erratum_almostBalanced_nonImage_counterexample`
  exhibits an explicit $F : \mathbb{F}_2^4 \to \mathbb{F}_2^3$ with nonempty fiber sizes
  $(2, 2, 2, 4, 6)$ demonstrating this phenomenon; `preimageCard_eq_of_eq_imbalanceDefect_bound`
  and `IsAlmostBalanced` include $\beta \in \mathrm{im}(F)$ accordingly.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Second Moment of the Walsh Transform at Zero Frequency and Imbalance Properties -/

section SecondMomentAndImbalance

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

/-- Cardinality of `VecSpace p n` equals $p^n$. -/
lemma card_vecSpace (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype.card (VecSpace p n) = p ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

variable {p : ℕ} [Fact p.Prime]

private lemma sum_normSq_walshTransform_zero_eq_mul_collisions
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    (∑ b : W, ‖walshTransform (p := p) BV BW F b 0‖ ^ 2) =
      (Fintype.card W : ℝ) *
        ((Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card : ℝ) := by
  have hC : ((∑ b : W, ‖walshTransform (p := p) BV BW F b 0‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card W : ℂ) *
        ((Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card : ℂ) := by
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp_rw [walshTransform_def, map_zero, LinearMap.zero_apply, sub_zero, map_sum,
      starRingEnd_stdAddChar, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ y : V,
        (∑ b : W, ∑ x : V, ZMod.stdAddChar (-BW b (F y)) * ZMod.stdAddChar (BW b (F x))) =
        ∑ x : V, ∑ b : W, ZMod.stdAddChar (-BW b (F y)) * ZMod.stdAddChar (BW b (F x)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hterm : ∀ y x : V,
        (∑ b : W, ZMod.stdAddChar (-BW b (F y)) * ZMod.stdAddChar (BW b (F x))) =
        ∑ b : W, ZMod.stdAddChar (BW b (F x - F y)) := fun y x ↦ by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, (BW b).map_sub]; congr 1; ring
    simp_rw [hterm, sum_stdAddChar_pairing_right BW hBW_right, sub_eq_zero]
    rw [← Fintype.sum_prod_type' (fun y x : V ↦
      if F x = F y then (Fintype.card W : ℂ) else 0)]
    have hprod : (∑ xy : V × V, if F xy.2 = F xy.1 then (Fintype.card W : ℂ) else 0) =
        ∑ xy : V × V, if F xy.1 = F xy.2 then (Fintype.card W : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      by_cases h : F xy.1 = F xy.2 <;> simp [h, eq_comm]
    change (∑ xy : V × V, if F xy.2 = F xy.1 then (Fintype.card W : ℂ) else 0) = _
    rw [hprod, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_comm]
  exact_mod_cast hC

/-- Collision count in terms of $|V|^2 / |W|$ and `imbalance`. -/
theorem card_collisions_eq_add_imbalance
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    ((Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card : ℝ) =
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := sum_normSq_walshTransform_zero_eq_mul_collisions BV BW hBW_right F
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun b : W ↦ ‖walshTransform (p := p) BV BW F b 0‖ ^ 2) (Finset.mem_univ 0)
  rw [walshTransform_zero_zero, Complex.norm_natCast] at hsplit
  rw [← hsplit] at hmul
  rw [imbalance_def]
  field_simp [hWpos.ne']
  linarith

/-- Sum of squared preimage cardinalities equals $|V|^2 / |W|$ plus `imbalance`. -/
theorem sum_sq_preimageCard_eq_add_imbalance
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    ((∑ β : W, preimageCard F β ^ 2 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F := by
  rw [sum_sq_preimageCard_eq_card_collisions]
  exact card_collisions_eq_add_imbalance BV BW hBW_right F

/-- Specialization of `sum_sq_preimageCard_eq_add_imbalance` to `VecSpace p n → VecSpace p m`. -/
theorem sum_sq_preimageCard_vecSpace {n m : ℕ} (F : VecSpace p n → VecSpace p m) :
    ((∑ β : VecSpace p m, preimageCard F β ^ 2 : ℕ) : ℝ) =
      (p : ℝ) ^ (2 * n) / (p : ℝ) ^ m +
        imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F := by
  rw [sum_sq_preimageCard_eq_add_imbalance (vecDotPairing p n) (vecDotPairing p m)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) F,
    card_vecSpace, card_vecSpace, Nat.cast_pow, Nat.cast_pow]
  ring

/-- Variance representation of `imbalance` over all fibers $\beta \in W$:
$\mathrm{Nb}_F = \sum_{\beta \in W} (|F^{-1}(\beta)| - |V|/|W|)^2$. -/
theorem imbalance_eq_sum_sq_sub
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    imbalance (p := p) BV BW F =
      ∑ β : W, ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / (Fintype.card W : ℝ)) ^ 2 := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hsq := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F
  push_cast at hsq
  have hsum : (∑ β : W, (preimageCard F β : ℝ)) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_preimageCard F
  have hexp : ∀ β : W,
      ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / (Fintype.card W : ℝ)) ^ 2 =
        (preimageCard F β : ℝ) ^ 2 -
          2 * ((Fintype.card V : ℝ) / (Fintype.card W : ℝ)) * (preimageCard F β : ℝ) +
          ((Fintype.card V : ℝ) / (Fintype.card W : ℝ)) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ x : W, (preimageCard F x : ℝ) ^ 2 =
    (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F by linarith]
  field_simp [hWpos.ne']
  ring

/-- For a vectorial bent function $F : V \to W$, the imbalance equals
$(|W| - 1) |V| / |W|$. -/
theorem imbalance_of_isBentVectorial
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p} {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    {F : V → W} (hF : IsBentVectorial (p := p) BV BW F) :
    imbalance (p := p) BV BW F =
      ((Fintype.card W : ℝ) - 1) * (Fintype.card V : ℝ) / (Fintype.card W : ℝ) := by
  rw [imbalance_def]
  have hterm : ∀ b ∈ Finset.univ.erase (0 : W),
      ‖walshTransform (p := p) BV BW F b 0‖ ^ 2 = (Fintype.card V : ℝ) := fun b hb ↦ by
    rw [walshTransform_eq_scalarWalshTransform]
    exact (isBentScalar_iff BV _).mp
      ((isBentVectorial_iff BV BW F).mp hF b (Finset.mem_erase.mp hb).1) 0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Sum of squared preimage cardinalities for a vectorial bent function. -/
theorem sum_sq_preimageCard_of_isBentVectorial
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (hF : IsBentVectorial (p := p) BV BW F) :
    ((∑ β : W, preimageCard F β ^ 2 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) +
        ((Fintype.card W : ℝ) - 1) * (Fintype.card V : ℝ) / (Fintype.card W : ℝ) := by
  rw [sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F, imbalance_of_isBentVectorial hF]

/-- `imbalance` vanishes if and only if $F$ is balanced. -/
theorem imbalance_eq_zero_iff_isBalanced
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    imbalance (p := p) BV BW F = 0 ↔ IsBalanced F := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [imbalance_eq_sum_sq_sub BV BW hBW_right F,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), isBalanced_iff_mul]
  refine ⟨fun h β ↦ ?_, fun h β _ ↦ ?_⟩
  · have hβ := sq_eq_zero_iff.mp (h β (Finset.mem_univ β))
    have hmul : (preimageCard F β : ℝ) * (Fintype.card W : ℝ) = (Fintype.card V : ℝ) := by
      field_simp [hWpos.ne'] at hβ; linarith
    exact_mod_cast hmul
  · have hmul : (preimageCard F β : ℝ) * (Fintype.card W : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast h β
    have hsub : (preimageCard F β : ℝ) - (Fintype.card V : ℝ) / (Fintype.card W : ℝ) = 0 := by
      field_simp [hWpos.ne']; linarith
    rw [hsub, sq, zero_mul]

/-- $F$ is balanced if and only if $W_F(b, 0) = 0$ for every nonzero $b \in W$. -/
theorem isBalanced_iff_walshTransform_zero
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    IsBalanced F ↔ ∀ b : W, b ≠ 0 → walshTransform (p := p) BV BW F b 0 = 0 := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [← imbalance_eq_zero_iff_isBalanced BV BW hBW_right F, imbalance_def,
    div_eq_zero_iff, or_iff_left hWpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · have h0 := sq_eq_zero_iff.mp (h b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))
    exact norm_eq_zero.mp h0
  · rw [h b (Finset.mem_erase.mp hb).1, norm_zero, sq, zero_mul]

private lemma sum_sq_preimageCard_le_card_sq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (F : V → W) : (∑ β : W, preimageCard F β ^ 2) ≤ Fintype.card V ^ 2 := by
  rw [← sum_preimageCard F, sq]
  calc
    (∑ β : W, preimageCard F β ^ 2) ≤
        ∑ β : W, preimageCard F β * (∑ α : W, preimageCard F α) := by
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hβ)
    _ = (∑ β : W, preimageCard F β) * (∑ α : W, preimageCard F α) := (Finset.sum_mul _ _ _).symm

/-- Upper bound on `imbalance`: $\mathrm{Nb}_F \le |V|^2 - |V|^2 / |W|$. -/
theorem imbalance_le_card_sq_sub
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    imbalance (p := p) BV BW F ≤
      (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) := by
  have hsq := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F
  have hle : ((∑ β : W, preimageCard F β ^ 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast sum_sq_preimageCard_le_card_sq F
  linarith

/-- `imbalance` achieves its upper bound $|V|^2 - |V|^2 / |W|$ if and only if $F$ is constant. -/
theorem imbalance_eq_upper_iff_const
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    imbalance (p := p) BV BW F =
      (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) ↔
      ∃ c : W, ∀ x : V, F x = c := by
  have hsq := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F
  constructor
  · intro heq
    have hnat : (∑ β : W, preimageCard F β ^ 2) = Fintype.card V ^ 2 := by
      have hR : ((∑ β : W, preimageCard F β ^ 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
        linarith
      exact_mod_cast hR
    refine ⟨F 0, fun x ↦ ?_⟩
    have hc_le : preimageCard F (F 0) ≤ Fintype.card V := by
      rw [preimageCard_def]; exact Finset.card_le_univ _
    have hc_pos : 0 < preimageCard F (F 0) := by
      rw [preimageCard_def]
      exact Finset.card_pos.mpr ⟨0, (mem_preimageFinset F (F 0) 0).mpr rfl⟩
    have hc_eq : preimageCard F (F 0) = Fintype.card V := by
      by_contra hne
      have hlt : preimageCard F (F 0) < Fintype.card V := lt_of_le_of_ne hc_le hne
      have hstrict : preimageCard F (F 0) ^ 2 < preimageCard F (F 0) * Fintype.card V := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left hlt hc_pos
      have hsum_lt : (∑ β : W, preimageCard F β ^ 2) < Fintype.card V ^ 2 := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun β : W ↦ preimageCard F β ^ 2) (Finset.mem_univ (F 0))
        have h2 := Finset.add_sum_erase Finset.univ
          (fun β : W ↦ preimageCard F β * Fintype.card V) (Finset.mem_univ (F 0))
        have htot : (∑ β : W, preimageCard F β * Fintype.card V) = Fintype.card V ^ 2 := by
          rw [← Finset.sum_mul, sum_preimageCard F, sq]
        rw [htot] at h2
        have hrest : ∑ β ∈ Finset.univ.erase (F 0), preimageCard F β ^ 2 ≤
            ∑ β ∈ Finset.univ.erase (F 0), preimageCard F β * Fintype.card V := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ (by rw [preimageCard_def]; exact Finset.card_le_univ _)
        omega
      omega
    rw [preimageCard_def] at hc_eq
    have huniv : preimageFinset F (F 0) = Finset.univ :=
      Finset.eq_univ_of_card _ hc_eq
    exact (mem_preimageFinset F (F 0) x).mp (huniv ▸ Finset.mem_univ x)
  · rintro ⟨c, hc⟩
    have hpre_c : preimageCard F c = Fintype.card V := by
      rw [preimageCard_eq_card_filter]
      have hfilt : Finset.univ.filter (fun x : V ↦ F x = c) = Finset.univ := by
        ext x; simp [hc x]
      rw [hfilt, Finset.card_univ]
    have hpre_ne : ∀ β ∈ Finset.univ.erase c, preimageCard F β ^ 2 = 0 := fun β hβ ↦ by
      have hne : β ≠ c := (Finset.mem_erase.mp hβ).1
      have h0 : preimageCard F β = 0 := by
        rw [preimageCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _; rw [hc x]; exact hne.symm
      rw [h0, sq, zero_mul]
    have hsum_sq : (∑ β : W, preimageCard F β ^ 2) = Fintype.card V ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun β ↦ preimageCard F β ^ 2) (Finset.mem_univ c),
        hpre_c, Finset.sum_eq_zero hpre_ne, add_zero]
    have hR : ((∑ β : W, preimageCard F β ^ 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast hsum_sq
    linarith

/-- When $m \le 2n$, `imbalance` on `VecSpace p n → VecSpace p m` is a natural number. -/
theorem exists_nat_imbalance_of_le {n m : ℕ} (hm : m ≤ 2 * n)
    (F : VecSpace p n → VecSpace p m) :
    ∃ N : ℕ, imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F = (N : ℝ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hsq := sum_sq_preimageCard_vecSpace (p := p) F
  have hpow : (p : ℝ) ^ (2 * n) / (p : ℝ) ^ m = ((p ^ (2 * n - m) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, div_eq_iff (pow_ne_zero m hp.ne'), ← pow_add, Nat.sub_add_cancel hm]
  rw [hpow] at hsq
  have hnn := imbalance_nonneg (p := p) (vecDotPairing p n) (vecDotPairing p m) F
  have hle_R : ((p ^ (2 * n - m) : ℕ) : ℝ) ≤
      ((∑ β : VecSpace p m, preimageCard F β ^ 2 : ℕ) : ℝ) := by linarith
  have hle : p ^ (2 * n - m) ≤ ∑ β : VecSpace p m, preimageCard F β ^ 2 :=
    Nat.cast_le.mp hle_R
  refine ⟨(∑ β : VecSpace p m, preimageCard F β ^ 2) - p ^ (2 * n - m), ?_⟩
  rw [Nat.cast_sub hle]
  linarith

end SecondMomentAndImbalance

/-! ### Imbalance Defect, Cauchy–Schwarz Preimage Bounds, and Equality Characterization -/

section PreimageBoundsAndDefect

private lemma neZero_p' (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p'

variable {p : ℕ} [Fact p.Prime]

/-- Core sum-of-squares identity expressing $k \cdot \mathrm{Nb}_F - (|V|^2 / |W|)(|W| - k)$ as
$k \sum_{\beta \in \mathrm{im}(F)} (|F^{-1}(\beta)| - |V| / k)^2$ where $k = |\mathrm{im}(F)|$. -/
theorem imbalanceDefect_radicand_eq_sum_sq
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    ((imageFinset F).card : ℝ) * imbalance (p := p) BV BW F -
        ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
          ((Fintype.card W : ℝ) - ((imageFinset F).card : ℝ)) =
      ((imageFinset F).card : ℝ) *
        ∑ β ∈ imageFinset F,
          ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ)) ^ 2 := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hkpos : (0 : ℝ) < (imageFinset F).card := Nat.cast_pos.mpr (card_imageFinset_pos F)
  have hsq := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F
  rw [← sum_imageFinset_sq_preimageCard F] at hsq
  push_cast at hsq
  have hsum : (∑ β ∈ imageFinset F, (preimageCard F β : ℝ)) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_imageFinset_preimageCard F
  set k : ℝ := ((imageFinset F).card : ℝ)
  set vCard : ℝ := (Fintype.card V : ℝ)
  set wCard : ℝ := (Fintype.card W : ℝ)
  have hexp : ∀ β : W,
      ((preimageCard F β : ℝ) - vCard / k) ^ 2 =
        (preimageCard F β : ℝ) ^ 2 - 2 * (vCard / k) * (preimageCard F β : ℝ) +
          (vCard / k) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, nsmul_eq_mul]
  change k * imbalance (p := p) BV BW F - (vCard ^ 2 / wCard) * (wCard - k) =
    k * ((∑ β ∈ imageFinset F, (preimageCard F β : ℝ) ^ 2) -
      2 * (vCard / k) * vCard + k * (vCard / k) ^ 2)
  have hnb : imbalance (p := p) BV BW F =
      (∑ β ∈ imageFinset F, (preimageCard F β : ℝ) ^ 2) - vCard ^ 2 / wCard := by linarith
  rw [hnb]
  field_simp [hWpos.ne', hkpos.ne']
  ring

/-- Nonnegativity of the radicand defining `imbalanceDefect`. -/
theorem imbalanceDefect_radicand_nonneg
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    0 ≤ ((((imageFinset F).card : ℝ) - 1) *
        (((imageFinset F).card : ℝ) * imbalance (p := p) BV BW F -
          ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
            ((Fintype.card W : ℝ) - ((imageFinset F).card : ℝ)))) /
      ((imageFinset F).card : ℝ) ^ 2 := by
  rw [imbalanceDefect_radicand_eq_sum_sq BV BW hBW_right F]
  have hk1 : (1 : ℝ) ≤ (imageFinset F).card := by
    exact_mod_cast card_imageFinset_pos F
  refine div_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) ?_)) (sq_nonneg _)
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If `imbalanceDefect F ≠ 0`, then $F$ is not balanced. -/
theorem not_isBalanced_of_imbalanceDefect_ne_zero
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (hΞ : imbalanceDefect (p := p) BV BW F ≠ 0) : ¬ IsBalanced F := by
  intro hBal
  apply hΞ
  have hsurj : Function.Surjective F := hBal.surjective
  rw [imbalanceDefect_of_surjective BV BW hsurj,
    (imbalance_eq_zero_iff_isBalanced BV BW hBW_right F).mpr hBal, mul_zero, Real.sqrt_zero]

/-- General variance decomposition on any superset $s \supseteq \mathrm{im}(F)$ containing $\beta$:
when $2 \le |s|$, $(X_\beta - |V|/|s|)^2 + \frac{|s|-1}{|s|} \sum_{\alpha \in s \setminus \{\beta\}}
(X_\alpha - \frac{|V| - X_\beta}{|s|-1})^2$ equals the squared defect over $s$. -/
private lemma finset_preimage_variance_decomp
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {s : Finset W} (hs_im : imageFinset F ⊆ s) {β : W} (hβ : β ∈ s)
    (hs2 : 2 ≤ s.card) :
    ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / (s.card : ℝ)) ^ 2 +
        (((s.card : ℝ) - 1) / (s.card : ℝ)) *
          ∑ α ∈ s.erase β,
            ((preimageCard F α : ℝ) -
              ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / ((s.card : ℝ) - 1)) ^ 2 =
      ((((s.card : ℝ) - 1) *
        ((s.card : ℝ) * imbalance (p := p) BV BW F -
          ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
            ((Fintype.card W : ℝ) - (s.card : ℝ)))) /
        (s.card : ℝ) ^ 2) := by
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs2
  have hkpos : (0 : ℝ) < (s.card : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (s.card : ℝ) - 1 := by linarith
  have hsum_s : (∑ α ∈ s, (preimageCard F α : ℝ)) = (Fintype.card V : ℝ) := by
    have hnat : (∑ α ∈ s, preimageCard F α) = Fintype.card V := by
      rw [← sum_imageFinset_preimageCard F]
      exact (Finset.sum_subset hs_im fun γ _ hγ ↦
        preimageCard_eq_zero_of_notMem_imageFinset hγ).symm
    exact_mod_cast hnat
  have hsq_s : (∑ α ∈ s, (preimageCard F α : ℝ) ^ 2) =
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F := by
    have hnat : (∑ α ∈ s, preimageCard F α ^ 2) = ∑ α : W, preimageCard F α ^ 2 := by
      rw [← sum_imageFinset_sq_preimageCard F]
      refine (Finset.sum_subset hs_im fun γ _ hγ ↦ ?_).symm
      rw [preimageCard_eq_zero_of_notMem_imageFinset hγ, sq, zero_mul]
    have hR := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right F
    rw [← hnat] at hR
    push_cast at hR
    exact hR
  set k : ℝ := (s.card : ℝ)
  set vCard : ℝ := (Fintype.card V : ℝ)
  set wCard : ℝ := (Fintype.card W : ℝ)
  set nb : ℝ := imbalance (p := p) BV BW F
  set avg : ℝ := (vCard - (preimageCard F β : ℝ)) / (k - 1)
  have herase_sum : (∑ α ∈ s.erase β, (preimageCard F α : ℝ)) =
      vCard - (preimageCard F β : ℝ) := by
    have h1 := Finset.add_sum_erase s (fun α ↦ (preimageCard F α : ℝ)) hβ
    linarith
  have herase_sq : (∑ α ∈ s.erase β, (preimageCard F α : ℝ) ^ 2) =
      (vCard ^ 2 / wCard + nb) - (preimageCard F β : ℝ) ^ 2 := by
    have h1 := Finset.add_sum_erase s (fun α ↦ (preimageCard F α : ℝ) ^ 2) hβ
    linarith
  have hdev : (∑ α ∈ s.erase β, ((preimageCard F α : ℝ) - avg) ^ 2) =
      (∑ α ∈ s.erase β, (preimageCard F α : ℝ) ^ 2) - (k - 1) * avg ^ 2 := by
    have hexp : ∀ α : W, ((preimageCard F α : ℝ) - avg) ^ 2 =
        (preimageCard F α : ℝ) ^ 2 - 2 * avg * (preimageCard F α : ℝ) + avg ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, herase_sum,
      Finset.sum_const, Finset.card_erase_of_mem hβ, nsmul_eq_mul]
    have hcard_sub : ((s.card - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcard_sub]
    have havg_def : vCard - (preimageCard F β : ℝ) = (k - 1) * avg := by
      dsimp [avg]; field_simp [hk1pos.ne']
    rw [havg_def]; ring
  rw [hdev, herase_sq]
  dsimp [avg]
  field_simp [hWpos.ne', hkpos.ne', hk1pos.ne']
  ring

private lemma finset_preimage_bounds_and_eq
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {s : Finset W} (hs_im : imageFinset F ⊆ s) {β : W} (hβ : β ∈ s) :
    ((Fintype.card V : ℝ) / (s.card : ℝ) -
          Real.sqrt ((((s.card : ℝ) - 1) *
            ((s.card : ℝ) * imbalance (p := p) BV BW F -
              ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
                ((Fintype.card W : ℝ) - (s.card : ℝ)))) /
            (s.card : ℝ) ^ 2) ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (Fintype.card V : ℝ) / (s.card : ℝ) +
          Real.sqrt ((((s.card : ℝ) - 1) *
            ((s.card : ℝ) * imbalance (p := p) BV BW F -
              ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
                ((Fintype.card W : ℝ) - (s.card : ℝ)))) /
            (s.card : ℝ) ^ 2)) ∧
      (((preimageCard F β : ℝ) =
            (Fintype.card V : ℝ) / (s.card : ℝ) -
              Real.sqrt ((((s.card : ℝ) - 1) *
                ((s.card : ℝ) * imbalance (p := p) BV BW F -
                  ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
                    ((Fintype.card W : ℝ) - (s.card : ℝ)))) /
                (s.card : ℝ) ^ 2) ∨
          (preimageCard F β : ℝ) =
            (Fintype.card V : ℝ) / (s.card : ℝ) +
              Real.sqrt ((((s.card : ℝ) - 1) *
                ((s.card : ℝ) * imbalance (p := p) BV BW F -
                  ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
                    ((Fintype.card W : ℝ) - (s.card : ℝ)))) /
                (s.card : ℝ) ^ 2)) →
        ∀ α ∈ s.erase β,
          (preimageCard F α : ℝ) =
            ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / ((s.card : ℝ) - 1)) := by
  by_cases hs2 : 2 ≤ s.card
  · have hdecomp := finset_preimage_variance_decomp BV BW hBW_right F hs_im hβ hs2
    have hk2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs2
    set k : ℝ := (s.card : ℝ)
    set vCard : ℝ := (Fintype.card V : ℝ)
    set wCard : ℝ := (Fintype.card W : ℝ)
    set nb : ℝ := imbalance (p := p) BV BW F
    set xi : ℝ := Real.sqrt (((k - 1) * (k * nb - (vCard ^ 2 / wCard) * (wCard - k))) / k ^ 2)
    have hkpos : (0 : ℝ) < k := by linarith
    have hk1pos : (0 : ℝ) < k - 1 := by linarith
    have hnonneg_sum : 0 ≤ ∑ α ∈ s.erase β,
        ((preimageCard F α : ℝ) - (vCard - (preimageCard F β : ℝ)) / (k - 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrad_nn : 0 ≤ ((k - 1) * (k * nb - (vCard ^ 2 / wCard) * (wCard - k))) / k ^ 2 := by
      rw [← hdecomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hk1pos.le hkpos.le) hnonneg_sum)
    have hxi_sq : xi ^ 2 = ((k - 1) * (k * nb - (vCard ^ 2 / wCard) * (wCard - k))) / k ^ 2 :=
      Real.sq_sqrt hrad_nn
    have hxi_nn : 0 ≤ xi := Real.sqrt_nonneg _
    have hsq_le : ((preimageCard F β : ℝ) - vCard / k) ^ 2 ≤ xi ^ 2 := by
      rw [hxi_sq, ← hdecomp]
      linarith [mul_nonneg (div_nonneg hk1pos.le hkpos.le) hnonneg_sum]
    obtain ⟨hlo, hhi⟩ := abs_le_of_sq_le_sq' hsq_le hxi_nn
    refine ⟨⟨by linarith, by linarith⟩, fun heq α hα ↦ ?_⟩
    have hsq_eq : ((preimageCard F β : ℝ) - vCard / k) ^ 2 = xi ^ 2 := by
      rcases heq with h1 | h2
      · have hsub : (preimageCard F β : ℝ) - vCard / k = -xi := by linarith
        rw [hsub]; ring
      · have hsub : (preimageCard F β : ℝ) - vCard / k = xi := by linarith
        rw [hsub]
    have hterm_zero : ((k - 1) / k) * ∑ γ ∈ s.erase β,
        ((preimageCard F γ : ℝ) - (vCard - (preimageCard F β : ℝ)) / (k - 1)) ^ 2 = 0 := by
      linarith [hdecomp, hxi_sq, hsq_eq]
    have hcoeff_ne : (k - 1) / k ≠ 0 := div_ne_zero hk1pos.ne' hkpos.ne'
    have hsum_zero : ∑ γ ∈ s.erase β,
        ((preimageCard F γ : ℝ) - (vCard - (preimageCard F β : ℝ)) / (k - 1)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left hcoeff_ne
    have hα_zero := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero α hα)
    linarith
  · have hs1 : s.card = 1 := by
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨β, hβ⟩
      omega
    obtain ⟨γ, hs_eq⟩ := Finset.card_eq_one.mp hs1
    have hγβ : β = γ := Finset.mem_singleton.mp (hs_eq ▸ hβ)
    subst hγβ
    have hpre_eq : (preimageCard F β : ℝ) = (Fintype.card V : ℝ) := by
      have hnat : preimageCard F β = Fintype.card V := by
        have hsum := sum_imageFinset_preimageCard F
        have hsub : (∑ α ∈ s, preimageCard F α) = Fintype.card V := by
          rw [← hsum]
          exact (Finset.sum_subset hs_im fun γ _ hγ ↦
            preimageCard_eq_zero_of_notMem_imageFinset hγ).symm
        simpa [hs_eq] using hsub
      exact_mod_cast hnat
    refine ⟨?_, fun _ α hα ↦ ?_⟩
    · rw [hs1, Nat.cast_one, sub_self, zero_mul, zero_div, Real.sqrt_zero, hpre_eq]
      simp
    · rw [hs_eq, Finset.erase_singleton] at hα
      exact absurd hα (Finset.notMem_empty α)

/-- Cauchy–Schwarz lower and upper bounds on $|F^{-1}(\beta)|$ for every $\beta \in \mathrm{im}(F)$
in terms of $|V| / |\mathrm{im}(F)|$ and `imbalanceDefect`. -/
theorem preimageCard_bounds_imbalanceDefect
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {β : W} (hβ : β ∈ imageFinset F) :
    (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F := by
  rw [imbalanceDefect_def]
  exact (finset_preimage_bounds_and_eq BV BW hBW_right F Subset.rfl hβ).1

/-- Version of `preimageCard_bounds_imbalanceDefect` phrased under `0 < preimageCard F β`. -/
theorem preimageCard_bounds_imbalanceDefect_of_pos
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {β : W} (hβ : 0 < preimageCard F β) :
    (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F :=
  preimageCard_bounds_imbalanceDefect BV BW hBW_right F
    ((mem_imageFinset_iff_preimageCard_pos F β).mpr hβ)

/-- Equality characterization for `preimageCard_bounds_imbalanceDefect`: if $\beta \in
\mathrm{im}(F)$ attains either bound, then every other $\alpha \in \mathrm{im}(F) \setminus
\{\beta\}$ has $|F^{-1}(\alpha)| = (|V| - |F^{-1}(\beta)|) / (|\mathrm{im}(F)| - 1)$. -/
theorem preimageCard_eq_of_eq_imbalanceDefect_bound
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {β : W} (hβ : β ∈ imageFinset F)
    (heq : (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ∨
      (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F) :
    ∀ α ∈ (imageFinset F).erase β,
      (preimageCard F α : ℝ) =
        ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / (((imageFinset F).card : ℝ) - 1) := by
  rw [imbalanceDefect_def] at heq
  exact (finset_preimage_bounds_and_eq BV BW hBW_right F Subset.rfl hβ).2 heq

/-- Natural-number form of `preimageCard_eq_of_eq_imbalanceDefect_bound`. -/
theorem preimageCard_mul_sub_one_eq_of_eq_imbalanceDefect_bound
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) {β : W} (hβ : β ∈ imageFinset F)
    (heq : (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ∨
      (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F)
    {α : W} (hα : α ∈ (imageFinset F).erase β) :
    preimageCard F α * ((imageFinset F).card - 1) = Fintype.card V - preimageCard F β := by
  have hR := preimageCard_eq_of_eq_imbalanceDefect_bound BV BW hBW_right F hβ heq α hα
  have hne : α ≠ β := (Finset.mem_erase.mp hα).1
  have hα_mem : α ∈ imageFinset F := (Finset.mem_erase.mp hα).2
  have hk2 : 2 ≤ (imageFinset F).card :=
    Finset.one_lt_card.mpr ⟨α, hα_mem, β, hβ, hne⟩
  have hk1_ne : ((imageFinset F).card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (imageFinset F).card := by exact_mod_cast hk2
    linarith
  have hle_V : preimageCard F β ≤ Fintype.card V := by
    rw [preimageCard_def]; exact Finset.card_le_univ _
  have hmul_R : ((preimageCard F α * ((imageFinset F).card - 1) : ℕ) : ℝ) =
      ((Fintype.card V - preimageCard F β : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub hle_V]
    field_simp [hk1_ne] at hR
    linarith
  exact_mod_cast hmul_R

/-- Specialization of the `imbalanceDefect` preimage bounds and equality characterization to
`VecSpace p n → VecSpace p m`. -/
theorem th_cs_general_vecSpace {n m : ℕ} (F : VecSpace p n → VecSpace p m)
    {β : VecSpace p m} (hβ : β ∈ imageFinset F) :
    ((p : ℝ) ^ n / ((imageFinset F).card : ℝ) -
          imbalanceDefect (p := p) (vecDotPairing p n) (vecDotPairing p m) F ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (p : ℝ) ^ n / ((imageFinset F).card : ℝ) +
          imbalanceDefect (p := p) (vecDotPairing p n) (vecDotPairing p m) F) ∧
      (((preimageCard F β : ℝ) =
            (p : ℝ) ^ n / ((imageFinset F).card : ℝ) -
              imbalanceDefect (p := p) (vecDotPairing p n) (vecDotPairing p m) F ∨
          (preimageCard F β : ℝ) =
            (p : ℝ) ^ n / ((imageFinset F).card : ℝ) +
              imbalanceDefect (p := p) (vecDotPairing p n) (vecDotPairing p m) F) →
        ∀ α ∈ (imageFinset F).erase β,
          (preimageCard F α : ℝ) =
            ((p : ℝ) ^ n - (preimageCard F β : ℝ)) / (((imageFinset F).card : ℝ) - 1)) := by
  have hright : ∀ y : VecSpace p m, (∀ b : VecSpace p m, vecDotPairing p m b y = 0) → y = 0 :=
    fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h
  have hb := preimageCard_bounds_imbalanceDefect (vecDotPairing p n) (vecDotPairing p m) hright F hβ
  have he := preimageCard_eq_of_eq_imbalanceDefect_bound (vecDotPairing p n) (vecDotPairing p m)
    hright F hβ
  rw [card_vecSpace, Nat.cast_pow] at hb he
  exact ⟨hb, he⟩

private lemma univ_defect_eq_sqrt_imbalance
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) :
    Real.sqrt (((((Finset.univ : Finset W).card : ℝ) - 1) *
        (((Finset.univ : Finset W).card : ℝ) * imbalance (p := p) BV BW F -
          ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
            ((Fintype.card W : ℝ) - ((Finset.univ : Finset W).card : ℝ)))) /
      ((Finset.univ : Finset W).card : ℝ) ^ 2) =
    Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.card_univ]
  congr 1
  field_simp [hWpos.ne']
  ring

/-- Global Cauchy–Schwarz bounds on $|F^{-1}(\beta)|$ for every $\beta \in W$ purely in terms of
`imbalance`. -/
theorem preimageCard_bounds_imbalance
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) (β : W) :
    (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) := by
  have h := (finset_preimage_bounds_and_eq BV BW hBW_right F
    (Finset.subset_univ _) (Finset.mem_univ β)).1
  rw [univ_defect_eq_sqrt_imbalance BV BW F, Finset.card_univ] at h
  exact h

/-- Equality characterization for `preimageCard_bounds_imbalance`: if $\beta \in W$ attains either
bound, then every $\alpha \ne \beta$ satisfies
$|F^{-1}(\alpha)| = (|V| - |F^{-1}(\beta)|) / (|W| - 1)$. -/
theorem preimageCard_eq_of_eq_imbalance_bound
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (F : V → W) (β : W)
    (heq : (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) ∨
      (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F))
    {α : W} (hα : α ≠ β) :
    (preimageCard F α : ℝ) =
      ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / ((Fintype.card W : ℝ) - 1) := by
  have h := (finset_preimage_bounds_and_eq BV BW hBW_right F
    (Finset.subset_univ _) (Finset.mem_univ β)).2
  rw [univ_defect_eq_sqrt_imbalance BV BW F, Finset.card_univ] at h
  exact h heq α (Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩)

/-- Specialization of `preimageCard_bounds_imbalance` and `preimageCard_eq_of_eq_imbalance_bound`
to `VecSpace p n → VecSpace p m`. -/
theorem prop_cs_vecSpace {n m : ℕ} (F : VecSpace p n → VecSpace p m) (β : VecSpace p m) :
    ((p : ℝ) ^ n / (p : ℝ) ^ m -
          Real.sqrt ((1 - 1 / (p : ℝ) ^ m) *
            imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F) ≤
        (preimageCard F β : ℝ) ∧
      (preimageCard F β : ℝ) ≤
        (p : ℝ) ^ n / (p : ℝ) ^ m +
          Real.sqrt ((1 - 1 / (p : ℝ) ^ m) *
            imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F)) ∧
      (((preimageCard F β : ℝ) =
            (p : ℝ) ^ n / (p : ℝ) ^ m -
              Real.sqrt ((1 - 1 / (p : ℝ) ^ m) *
                imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F) ∨
          (preimageCard F β : ℝ) =
            (p : ℝ) ^ n / (p : ℝ) ^ m +
              Real.sqrt ((1 - 1 / (p : ℝ) ^ m) *
                imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F)) →
        ∀ α : VecSpace p m, α ≠ β →
          (preimageCard F α : ℝ) =
            ((p : ℝ) ^ n - (preimageCard F β : ℝ)) / ((p : ℝ) ^ m - 1)) := by
  have hright : ∀ y : VecSpace p m, (∀ b : VecSpace p m, vecDotPairing p m b y = 0) → y = 0 :=
    fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h
  have hb := preimageCard_bounds_imbalance (vecDotPairing p n) (vecDotPairing p m) hright F β
  have he := fun heq (α : VecSpace p m) (hα : α ≠ β) ↦
    preimageCard_eq_of_eq_imbalance_bound (vecDotPairing p n) (vecDotPairing p m) hright F β heq hα
  rw [card_vecSpace, card_vecSpace, Nat.cast_pow, Nat.cast_pow] at hb he
  exact ⟨hb, he⟩

/-- For a vectorial bent function $F : V \to W$ with $|V| = p^n$ and $|W| = p^m$,
$\sqrt{(1 - 1/|W|) \mathrm{Nb}_F} = p^{n/2} - p^{n/2 - m}$. -/
theorem sqrt_one_sub_inv_mul_imbalance_of_isBentVectorial
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p} {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    {n m : ℕ} (hV : Fintype.card V = p ^ n) (hW : Fintype.card W = p ^ m)
    {F : V → W} (hF : IsBentVectorial (p := p) BV BW F) :
    Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) =
      (p : ℝ) ^ ((n : ℝ) / 2) - (p : ℝ) ^ ((n : ℝ) / 2 - (m : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hp_ge1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le
  rw [imbalance_of_isBentVectorial hF, hV, hW, Nat.cast_pow, Nat.cast_pow]
  have hpm_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp_pos.ne'
  have hpn_eq : ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (p : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
  have hsub_rpow : (p : ℝ) ^ ((n : ℝ) / 2 - (m : ℝ)) =
      (p : ℝ) ^ ((n : ℝ) / 2) / (p : ℝ) ^ m := by
    rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_neg hp_pos.le, Real.rpow_natCast,
      ← div_eq_mul_inv]
  have hdiff_nn : 0 ≤ (p : ℝ) ^ ((n : ℝ) / 2) - (p : ℝ) ^ ((n : ℝ) / 2 - (m : ℝ)) := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith))
  have hrad_eq : (1 - 1 / (p : ℝ) ^ m) * (((p : ℝ) ^ m - 1) * (p : ℝ) ^ n / (p : ℝ) ^ m) =
      ((p : ℝ) ^ ((n : ℝ) / 2) - (p : ℝ) ^ ((n : ℝ) / 2 - (m : ℝ))) ^ 2 := by
    rw [hsub_rpow, ← hpn_eq]
    field_simp [hpm_ne]
  rw [hrad_eq, Real.sqrt_sq hdiff_nn]

/-- Specialization of `sqrt_one_sub_inv_mul_imbalance_of_isBentVectorial` to
`VecSpace p n → VecSpace p m`. -/
theorem sqrt_one_sub_inv_mul_imbalance_vecSpace_of_isBentVectorial
    {n m : ℕ} {F : VecSpace p n → VecSpace p m}
    (hF : IsBentVectorial (p := p) (vecDotPairing p n) (vecDotPairing p m) F) :
    Real.sqrt ((1 - 1 / (p : ℝ) ^ m) *
        imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F) =
      (p : ℝ) ^ ((n : ℝ) / 2) - (p : ℝ) ^ ((n : ℝ) / 2 - (m : ℝ)) := by
  have h := sqrt_one_sub_inv_mul_imbalance_of_isBentVectorial
    (card_vecSpace p n) (card_vecSpace p m) hF
  rwa [card_vecSpace, Nat.cast_pow] at h

/-- Every function $F : V \to W$ with $|\mathrm{im}(F)| = 2$ and $\Xi(F) \ne 0$ is automatically
almost balanced. -/
theorem isAlmostBalanced_of_card_imageFinset_eq_two
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (him : (imageFinset F).card = 2)
    (hΞ : imbalanceDefect (p := p) BV BW F ≠ 0) :
    IsAlmostBalanced (p := p) BV BW F := by
  obtain ⟨α, β, hαβ, him_eq⟩ := Finset.card_eq_two.mp him
  have hβ_mem : β ∈ imageFinset F := by rw [him_eq]; simp
  have hdecomp := finset_preimage_variance_decomp BV BW hBW_right F Subset.rfl hβ_mem
    (by omega : 2 ≤ (imageFinset F).card)
  have herase : (imageFinset F).erase β = {α} := by
    ext x
    simp only [him_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxβ, hx⟩ ↦ hx.resolve_right hxβ, fun hxa ↦ ⟨hxa ▸ hαβ, Or.inl hxa⟩⟩
  have hsum_ab : (preimageCard F α : ℝ) + (preimageCard F β : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : preimageCard F α + preimageCard F β = Fintype.card V := by
      have hs := sum_imageFinset_preimageCard F
      rwa [him_eq, Finset.sum_pair hαβ] at hs
    exact_mod_cast hnat
  have hdev0 : ∑ γ ∈ (imageFinset F).erase β,
      ((preimageCard F γ : ℝ) -
        ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) /
          (((imageFinset F).card : ℝ) - 1)) ^ 2 = 0 := by
    rw [herase, Finset.sum_singleton, him, Nat.cast_ofNat]
    have : (preimageCard F α : ℝ) - ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / (2 - 1) =
        0 := by linarith
    rw [this, sq, zero_mul]
  rw [hdev0, mul_zero, add_zero] at hdecomp
  have hΞ_sq : imbalanceDefect (p := p) BV BW F ^ 2 =
      ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ)) ^ 2 := by
    rw [imbalanceDefect_def, Real.sq_sqrt (imbalanceDefect_radicand_nonneg BV BW hBW_right F),
      ← hdecomp]
  rw [isAlmostBalanced_iff]
  refine ⟨hΞ, β, hβ_mem, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hΞ_sq.symm with hpos | hneg
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- If $\Xi(F) \ne 0$, $\beta \in \mathrm{im}(F)$, and all other image fibers have a common size
$c$, then $\beta$ itself attains one of the Cauchy–Schwarz `imbalanceDefect` bounds. -/
theorem preimageCard_eq_bound_of_const_on_erase
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) {F : V → W}
    (hΞ : imbalanceDefect (p := p) BV BW F ≠ 0) {β : W} (hβ_mem : β ∈ imageFinset F)
    {c : ℕ} (hc : ∀ γ ∈ (imageFinset F).erase β, preimageCard F γ = c) :
    (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ∨
      (preimageCard F β : ℝ) =
        (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F := by
  have him2 : 2 ≤ (imageFinset F).card := by
    have him_pos : 1 ≤ (imageFinset F).card := Finset.card_pos.mpr ⟨β, hβ_mem⟩
    by_contra hlt
    have him1 : (imageFinset F).card = 1 := by omega
    have hΞ0 : imbalanceDefect (p := p) BV BW F = 0 := by
      rw [imbalanceDefect_def, him1, Nat.cast_one, sub_self, zero_mul, zero_div, Real.sqrt_zero]
    exact hΞ hΞ0
  have hdecomp := finset_preimage_variance_decomp BV BW hBW_right F Subset.rfl hβ_mem him2
  have hsum_nat : preimageCard F β + ((imageFinset F).card - 1) * c = Fintype.card V := by
    have hs := sum_imageFinset_preimageCard F
    have hsplit := Finset.add_sum_erase (imageFinset F) (preimageCard F) hβ_mem
    have herase_sum : ∑ γ ∈ (imageFinset F).erase β, preimageCard F γ =
        ((imageFinset F).erase β).card * c := by
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    rw [herase_sum, Finset.card_erase_of_mem hβ_mem, hs] at hsplit
    exact hsplit
  have hsum_R : (preimageCard F β : ℝ) + (((imageFinset F).card : ℝ) - 1) * (c : ℝ) =
      (Fintype.card V : ℝ) := by
    have hcast : ((preimageCard F β + ((imageFinset F).card - 1) * c : ℕ) : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hsum_nat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hk1_ne : ((imageFinset F).card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (imageFinset F).card := by exact_mod_cast him2
    linarith
  have hc_eq : (c : ℝ) =
      ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) / (((imageFinset F).card : ℝ) - 1) := by
    rw [eq_div_iff hk1_ne]
    linarith
  have hdev0 : ∑ γ ∈ (imageFinset F).erase β,
      ((preimageCard F γ : ℝ) -
        ((Fintype.card V : ℝ) - (preimageCard F β : ℝ)) /
          (((imageFinset F).card : ℝ) - 1)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [hc γ hγ, hc_eq, sub_self, sq, zero_mul]
  rw [hdev0, mul_zero, add_zero] at hdecomp
  have hΞ_sq : imbalanceDefect (p := p) BV BW F ^ 2 =
      ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ)) ^ 2 := by
    rw [imbalanceDefect_def, Real.sq_sqrt (imbalanceDefect_radicand_nonneg BV BW hBW_right F),
      ← hdecomp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hΞ_sq.symm with hpos | hneg
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- Combinatorial fiber characterization of `IsAlmostBalanced` (Definition 3.7 remark):
$F : V \to W$ is almost balanced if and only if $\Xi(F) \ne 0$ and all elements of
$\mathrm{im}(F)$ except one have preimage sets of the exact same size. -/
theorem isAlmostBalanced_iff_exists_const_on_erase
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    IsAlmostBalanced (p := p) BV BW F ↔
      imbalanceDefect (p := p) BV BW F ≠ 0 ∧
        ∃ β ∈ imageFinset F, ∃ c : ℕ, ∀ γ ∈ (imageFinset F).erase β, preimageCard F γ = c := by
  constructor
  · rw [isAlmostBalanced_iff]
    rintro ⟨hΞ, β, hβ_mem, heq⟩
    have hall := preimageCard_eq_of_eq_imbalanceDefect_bound BV BW hBW_right F hβ_mem heq
    refine ⟨hΞ, β, hβ_mem, ?_⟩
    rcases ((imageFinset F).erase β).eq_empty_or_nonempty with hemp | ⟨γ₀, hγ₀⟩
    · refine ⟨0, fun γ hγ ↦ ?_⟩
      rw [hemp] at hγ
      exact absurd hγ (Finset.notMem_empty γ)
    · refine ⟨preimageCard F γ₀, fun γ hγ ↦ Nat.cast_injective (R := ℝ) ?_⟩
      exact (hall γ hγ).trans (hall γ₀ hγ₀).symm
  · rintro ⟨hΞ, β, hβ_mem, c, hc⟩
    exact (isAlmostBalanced_iff BV BW F).mpr
      ⟨hΞ, β, hβ_mem, preimageCard_eq_bound_of_const_on_erase BV BW hBW_right hΞ hβ_mem hc⟩

end PreimageBoundsAndDefect

/-! ### Explicit Counterexample for Non-Image Elements Achieving Zero Lower Bound -/

section ErratumCounterexample

/-- Explicit map $F : \mathbb{F}_2^4 \to \mathbb{F}_2^3$ whose $5$ nonempty fibers have sizes
$2, 2, 2, 4, 6$ and whose $3$ remaining codomain elements have empty preimages. -/
def erratumAlmostBalancedF (x : VecSpace 2 4) : VecSpace 2 3 :=
  if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then ![0, 0, 0]
  else if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 then ![0, 0, 1]
  else if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 then ![0, 1, 0]
  else if (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) then ![0, 1, 1]
  else ![1, 0, 0]

/-- Counterexample on $\mathbb{F}_2^4 \to \mathbb{F}_2^3$: `erratumAlmostBalancedF` has
$|\mathrm{im}(F)| = 5$, $\mathrm{Nb}_F = 32$, and $\Xi(F) = 16/5 \ne 0$, so every non-image element
$\beta \notin \mathrm{im}(F)$ achieves $|F^{-1}(\beta)| = 0 = 2^4 / |\mathrm{im}(F)| - \Xi(F)$ with
equality, yet the nonempty preimage sizes $\{2, 2, 2, 4, 6\}$ are not constant on
$\mathrm{im}(F) \setminus \{\beta\}$ and `IsAlmostBalanced` does not hold. -/
theorem erratum_almostBalanced_nonImage_counterexample :
    let F := erratumAlmostBalancedF
    (imageFinset F).card = 5 ∧
      imbalance (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F = 32 ∧
      imbalanceDefect (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F = 16 / 5 ∧
      ¬ IsAlmostBalanced (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F ∧
      ∃ β : VecSpace 2 3, β ∉ imageFinset F ∧
        (preimageCard F β : ℝ) =
          (2 ^ 4 : ℝ) / ((imageFinset F).card : ℝ) -
            imbalanceDefect (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F ∧
        ∃ α₁ ∈ (imageFinset F).erase β, ∃ α₂ ∈ (imageFinset F).erase β,
          preimageCard F α₁ ≠ preimageCard F α₂ ∧
            (preimageCard F α₁ : ℝ) ≠
              ((2 ^ 4 : ℝ) - (preimageCard F β : ℝ)) / (((imageFinset F).card : ℝ) - 1) := by
  intro F
  have him_card : (imageFinset F).card = 5 := by
    rw [imageFinset_def]; decide
  have hsum_sq : (∑ β : VecSpace 2 3, preimageCard F β ^ 2) = 64 := by
    simp only [preimageCard_eq_card_filter]; decide
  have himb : imbalance (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F = 32 := by
    have hprop := sum_sq_preimageCard_vecSpace (p := 2) F
    rw [hsum_sq] at hprop
    norm_num at hprop
    linarith
  have hdef : imbalanceDefect (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F = 16 / 5 := by
    rw [imbalanceDefect_def, him_card, himb, card_vecSpace, card_vecSpace]
    have hrad : ((((5 : ℕ) : ℝ) - 1) *
        (((5 : ℕ) : ℝ) * 32 - ((2 ^ 4 : ℕ) : ℝ) ^ 2 / ((2 ^ 3 : ℕ) : ℝ) *
          (((2 ^ 3 : ℕ) : ℝ) - ((5 : ℕ) : ℝ)))) / ((5 : ℕ) : ℝ) ^ 2 = (16 / 5 : ℝ) ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hmem_vals : ∀ γ : VecSpace 2 3, γ ∈ imageFinset F →
      preimageCard F γ = 2 ∨ preimageCard F γ = 4 ∨ preimageCard F γ = 6 := by
    simp only [mem_imageFinset, preimageCard_eq_card_filter, F]
    decide
  have hnotAB : ¬ IsAlmostBalanced (p := 2) (vecDotPairing 2 4) (vecDotPairing 2 3) F := by
    rw [isAlmostBalanced_iff, him_card, hdef, card_vecSpace]
    rintro ⟨_, γ, hγ, heq⟩
    rcases hmem_vals γ hγ with h2 | h4 | h6
    · rw [h2] at heq; norm_num at heq
    · rw [h4] at heq; norm_num at heq
    · rw [h6] at heq; norm_num at heq
  let β : VecSpace 2 3 := ![1, 1, 1]
  have hβ_notMem : β ∉ imageFinset F := by
    rw [imageFinset_def]; decide
  have hβ_zero : preimageCard F β = 0 := preimageCard_eq_zero_of_notMem_imageFinset hβ_notMem
  let α₁ : VecSpace 2 3 := ![0, 0, 0]
  let α₂ : VecSpace 2 3 := ![1, 0, 0]
  have hα₁_mem : α₁ ∈ (imageFinset F).erase β := by
    rw [Finset.mem_erase, imageFinset_def]; decide
  have hα₂_mem : α₂ ∈ (imageFinset F).erase β := by
    rw [Finset.mem_erase, imageFinset_def]; decide
  have hα₁_card : preimageCard F α₁ = 2 := by
    rw [preimageCard_eq_card_filter]; decide
  have hα₂_card : preimageCard F α₂ = 6 := by
    rw [preimageCard_eq_card_filter]; decide
  refine ⟨him_card, himb, hdef, hnotAB, β, hβ_notMem, ?_, α₁, hα₁_mem, α₂, hα₂_mem, ?_, ?_⟩
  · rw [hβ_zero, him_card, hdef]; norm_num
  · rw [hα₁_card, hα₂_card]; decide
  · rw [hα₁_card, hβ_zero, him_card]; norm_num

end ErratumCounterexample

/-! ### Walsh Fourth Moment Differential Identity -/

section WalshFourthMoment

private lemma neZero_p'' (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p''

variable {p : ℕ} [Fact p.Prime]

/-- Autocorrelation / shift-sum formula for the squared norm of a scalar Walsh transform:
$|W_f(a)|^2 = \sum_{c \in V} \left(\sum_{z \in V} \zeta_p^{f(z+c) - f(z)}\right)
\zeta_p^{-\langle a, c \rangle}$. -/
lemma normSq_scalarWalshTransform_eq_sum_shift
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) (a : V) :
    ((‖scalarWalshTransform (p := p) BV f a‖ ^ 2 : ℝ) : ℂ) =
      ∑ c : V, (∑ z : V, ZMod.stdAddChar (f (z + c) - f z)) * ZMod.stdAddChar (-BV a c) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, scalarWalshTransform_def,
    map_sum]
  simp_rw [starRingEnd_stdAddChar, Finset.sum_mul, Finset.mul_sum]
  have hinner : ∀ z : V,
      (∑ x : V, ZMod.stdAddChar (-(f z - BV a z)) * ZMod.stdAddChar (f x - BV a x)) =
      ∑ c : V, ZMod.stdAddChar (f (z + c) - f z) * ZMod.stdAddChar (-BV a c) := fun z ↦ by
    refine (Fintype.sum_bijective (fun c ↦ z + c) (AddGroup.addLeft_bijective z)
      (fun c ↦ ZMod.stdAddChar (f (z + c) - f z) * ZMod.stdAddChar (-BV a c))
      (fun x ↦ ZMod.stdAddChar (-(f z - BV a z)) * ZMod.stdAddChar (f x - BV a x))
      fun c ↦ ?_).symm
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, (BV a).map_add]
    congr 1; ring
  have hsum_eq :
      (∑ z : V, ∑ x : V, ZMod.stdAddChar (-(f z - BV a z)) * ZMod.stdAddChar (f x - BV a x)) =
      ∑ z : V, ∑ c : V, ZMod.stdAddChar (f (z + c) - f z) * ZMod.stdAddChar (-BV a c) :=
    Finset.sum_congr rfl fun z _ ↦ hinner z
  rw [hsum_eq, Finset.sum_comm]

private lemma sum_fourier_parseval_char
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0) (A : V → ℂ) :
    (∑ a : V, starRingEnd ℂ (∑ c : V, A c * ZMod.stdAddChar (-BV a c)) *
        (∑ c : V, A c * ZMod.stdAddChar (-BV a c))) =
      (Fintype.card V : ℂ) * ∑ c : V, ((‖A c‖ ^ 2 : ℝ) : ℂ) := by
  classical
  simp_rw [map_sum, map_mul, starRingEnd_stdAddChar, neg_neg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c₁ _ ↦ Finset.sum_comm)]
  have hterm : ∀ c₁ c₂ : V,
      (∑ a : V, starRingEnd ℂ (A c₁) * ZMod.stdAddChar (BV a c₁) *
        (A c₂ * ZMod.stdAddChar (-BV a c₂))) =
      (starRingEnd ℂ (A c₁) * A c₂) * ∑ a : V, ZMod.stdAddChar (BV a (c₁ - c₂)) :=
    fun c₁ c₂ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hch : ZMod.stdAddChar (BV a c₁) * ZMod.stdAddChar (-BV a c₂) =
          ZMod.stdAddChar (BV a (c₁ - c₂)) := by
        rw [← AddChar.map_add_eq_mul, (BV a).map_sub]; congr 1; ring
      calc
        starRingEnd ℂ (A c₁) * ZMod.stdAddChar (BV a c₁) *
            (A c₂ * ZMod.stdAddChar (-BV a c₂)) =
            (starRingEnd ℂ (A c₁) * A c₂) *
              (ZMod.stdAddChar (BV a c₁) * ZMod.stdAddChar (-BV a c₂)) := by ring
        _ = (starRingEnd ℂ (A c₁) * A c₂) * ZMod.stdAddChar (BV a (c₁ - c₂)) := by rw [hch]
  rw [Finset.sum_congr rfl (fun c₁ _ ↦ Finset.sum_congr rfl (fun c₂ _ ↦ hterm c₁ c₂))]
  simp_rw [sum_stdAddChar_pairing_right BV hBV_right, sub_eq_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_comm]

private lemma sum_pow_four_scalarWalshTransform_eq
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0) (f : V → ZMod p) :
    (∑ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 4) =
      (Fintype.card V : ℝ) * ∑ c : V, ‖∑ z : V, ZMod.stdAddChar (f (z + c) - f z)‖ ^ 2 := by
  have hC : ((∑ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 4 : ℝ) : ℂ) =
      ((Fintype.card V : ℝ) : ℂ) *
        ∑ c : V, ((‖∑ z : V, ZMod.stdAddChar (f (z + c) - f z)‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : ∀ a : V, ((‖scalarWalshTransform (p := p) BV f a‖ ^ 4 : ℝ) : ℂ) =
        starRingEnd ℂ (((‖scalarWalshTransform (p := p) BV f a‖ ^ 2 : ℝ) : ℂ)) *
          (((‖scalarWalshTransform (p := p) BV f a‖ ^ 2 : ℝ) : ℂ)) := fun a ↦ by
      rw [Complex.conj_ofReal]; push_cast; ring
    simp only [Complex.ofReal_sum, Complex.ofReal_natCast, h4,
      normSq_scalarWalshTransform_eq_sum_shift]
    exact sum_fourier_parseval_char BV hBV_right
      (fun c ↦ ∑ z : V, ZMod.stdAddChar (f (z + c) - f z))
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

/-- General Walsh fourth-moment identity over $b \in W \setminus \{0\}$ and $a \in V$ for arbitrary
finite $\mathbb{F}_p$-spaces $V$ and $W$:
$\sum_{b \ne 0} \sum_{a \in V} |W_F(b, a)|^4 = |V|^3 (|W| - |V|) + |V| |W| \sum_{c \ne 0, d}
|(D_c F)^{-1}(d)|^2$. -/
theorem sum_pow_four_norm_walshTransform_eq_general
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    (∑ b ∈ Finset.univ.erase (0 : W), ∑ a : V, ‖walshTransform (p := p) BV BW F b a‖ ^ 4) =
      (Fintype.card V : ℝ) ^ 3 * ((Fintype.card W : ℝ) - (Fintype.card V : ℝ)) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : W, (diffCount F c d : ℝ) ^ 2 := by
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [walshTransform_eq_scalarWalshTransform,
    sum_pow_four_scalarWalshTransform_eq BV hBV_right]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hdiff_walsh : ∀ (c : V) (b : W),
      (∑ z : V, ZMod.stdAddChar (BW b (F (z + c)) - BW b (F z))) =
      walshTransform (p := p) BV BW (fun z ↦ F (z + c) - F z) b 0 := fun c b ↦ by
    rw [walshTransform_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_zero, LinearMap.zero_apply, sub_zero, (BW b).map_sub]
  simp_rw [hdiff_walsh]
  have hb_sum : ∀ c : V,
      (∑ b ∈ Finset.univ.erase (0 : W),
        ‖walshTransform (p := p) BV BW (fun z ↦ F (z + c) - F z) b 0‖ ^ 2) =
      (Fintype.card W : ℝ) * (∑ d : W, (diffCount F c d : ℝ) ^ 2) - (Fintype.card V : ℝ) ^ 2 :=
    fun c ↦ by
      have himb_def := imbalance_def (p := p) BV BW (fun z ↦ F (z + c) - F z)
      have hprop := sum_sq_preimageCard_eq_add_imbalance BV BW hBW_right
        (fun z ↦ F (z + c) - F z)
      simp_rw [← diffCount_eq_preimageCard F c] at hprop
      push_cast at hprop
      field_simp [hWpos.ne'] at himb_def hprop
      linarith
  simp_rw [hb_sum]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c : V ↦ (Fintype.card W : ℝ) * (∑ d : W, (diffCount F c d : ℝ) ^ 2) -
      (Fintype.card V : ℝ) ^ 2)
    (Finset.mem_univ 0)
  rw [← hsplit]
  have hc0 : (∑ d : W, (diffCount F 0 d : ℝ) ^ 2) = (Fintype.card V : ℝ) ^ 2 := by
    have h0 : diffCount F 0 0 = Fintype.card V := by
      rw [diffCount_def]
      have hfilt : Finset.univ.filter (fun x : V ↦ F (x + 0) - F x = 0) = Finset.univ := by
        ext x; simp
      rw [hfilt, Finset.card_univ]
    have hne : ∀ d ∈ Finset.univ.erase (0 : W), (diffCount F 0 d : ℝ) ^ 2 = 0 := fun d hd ↦ by
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hcnt : diffCount F 0 d = 0 := by
        rw [diffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _; simp [hd0.symm]
      rw [hcnt]; norm_num
    rw [← Finset.add_sum_erase Finset.univ (fun d : W ↦ (diffCount F 0 d : ℝ) ^ 2)
      (Finset.mem_univ 0), h0, Finset.sum_eq_zero hne, add_zero]
  rw [hc0]
  have herase_sum : (∑ c ∈ Finset.univ.erase (0 : V),
      ((Fintype.card W : ℝ) * (∑ d : W, (diffCount F c d : ℝ) ^ 2) - (Fintype.card V : ℝ) ^ 2)) =
      (Fintype.card W : ℝ) * (∑ c ∈ Finset.univ.erase (0 : V), ∑ d : W, (diffCount F c d : ℝ) ^ 2) -
        ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [herase_sum]
  ring

/-- Walsh fourth-moment differential identity when $|W| = |V|$:
$\sum_{b \ne 0} \sum_{a \in V} |W_F(b, a)|^4 = |V|^2 \sum_{c \ne 0} \sum_{d \in W}
|(D_c F)^{-1}(d)|^2$. -/
theorem sum_pow_four_norm_walshTransform_eq_mul_sum_sq_diffCount
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (hcard : Fintype.card W = Fintype.card V) (F : V → W) :
    (∑ b ∈ Finset.univ.erase (0 : W), ∑ a : V, ‖walshTransform (p := p) BV BW F b a‖ ^ 4) =
      (Fintype.card V : ℝ) ^ 2 *
        ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : W, (diffCount F c d : ℝ) ^ 2 := by
  rw [sum_pow_four_norm_walshTransform_eq_general BV hBV_right BW hBW_right F, hcard]
  ring

/-- Walsh fourth-moment differential identity for a self-map $F : V \to V$ under a single
right-nondegenerate pairing `BV`. -/
theorem sum_pow_four_norm_walshTransform_self
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0) (F : V → V) :
    (∑ b ∈ Finset.univ.erase (0 : V), ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
      (Fintype.card V : ℝ) ^ 2 *
        ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, (diffCount F c d : ℝ) ^ 2 :=
  sum_pow_four_norm_walshTransform_eq_mul_sum_sq_diffCount BV hBV_right BV hBV_right rfl F

/-- Specialization of the Walsh fourth-moment differential identity to
`F : VecSpace p n → VecSpace p n`. -/
theorem sum_pow_four_norm_walshTransform_vecSpace {n : ℕ} (F : VecSpace p n → VecSpace p n) :
    (∑ b ∈ Finset.univ.erase (0 : VecSpace p n), ∑ a : VecSpace p n,
        ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p n) F b a‖ ^ 4) =
      (p : ℝ) ^ (2 * n) *
        ∑ c ∈ Finset.univ.erase (0 : VecSpace p n), ∑ d : VecSpace p n,
          (diffCount F c d : ℝ) ^ 2 := by
  rw [sum_pow_four_norm_walshTransform_self (vecDotPairing p n)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) F, card_vecSpace, Nat.cast_pow]
  ring

/-- Every scalar quadratic function $f : V \to \mathbb{F}_p$ over any prime field $\mathbb{F}_p$ is
$s$-plateaued (where $s$ is the $\mathbb{F}_p$-dimension of the bilinear radical of $f$). -/
theorem IsQuadratic.exists_isTPlateauedScalar
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {f : V → ZMod p} (hf : IsQuadratic p f) :
    ∃ s : ℕ, IsTPlateauedScalar (p := p) BV s f := by
  classical
  have haff : ∀ c : V, ∃ L : V →ₗ[ZMod p] ZMod p,
      ∀ z : V, L z = f (z + c) - f z - (f c - f 0) := fun c ↦ by
    obtain ⟨L, d, hLd⟩ := (isAffine_iff p _).mp ((isQuadratic_iff p f).mp hf c)
    have h0 := hLd 0
    simp only [zero_add, map_zero] at h0
    exact ⟨L, fun z ↦ by rw [hLd z, h0]; ring⟩
  choose φ hφ using haff
  have hsymm : ∀ c z : V, φ c z = φ z c := fun c z ↦ by
    rw [hφ c z, hφ z c, add_comm z c]
    ring
  let Φ : V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p) :=
    { toFun := φ
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun z ↦ by
        rw [hsymm (c₁ + c₂) z, map_add, hsymm z c₁, hsymm z c₂, LinearMap.add_apply]
      map_smul' := fun r c ↦ LinearMap.ext fun z ↦ by
        rw [hsymm (r • c) z, map_smul, hsymm z c, LinearMap.smul_apply]
        rfl }
  let K : Submodule (ZMod p) V := LinearMap.ker Φ
  let s : ℕ := Module.finrank (ZMod p) K
  have hcardK : Fintype.card K = p ^ s := by
    simpa [ZMod.card, s] using Module.card_eq_pow_finrank (K := ZMod p) (V := K)
  refine ⟨s, (isTPlateauedScalar_iff BV s f).mpr fun a ↦ ?_⟩
  have hval := normSq_scalarWalshTransform_eq_sum_shift (p := p) BV f a
  have hinner_c : ∀ c : V,
      (∑ z : V, ZMod.stdAddChar (f (z + c) - f z)) * ZMod.stdAddChar (-BV a c) =
      if c ∈ K then (Fintype.card V : ℂ) * ZMod.stdAddChar (f c - f 0 - BV a c) else 0 :=
    fun c ↦ by
      have hsum_z : (∑ z : V, ZMod.stdAddChar (f (z + c) - f z)) =
          ZMod.stdAddChar (f c - f 0) * ∑ z : V, ZMod.stdAddChar (Φ c z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        change f (z + c) - f z = f c - f 0 + φ c z
        rw [hφ c z]
        ring
      rw [hsum_z, sum_stdAddChar_linearMap (p := p) (Φ c)]
      by_cases hcK : c ∈ K
      · have h0 : Φ c = 0 := hcK
        simp only [h0, hcK, ↓reduceIte]
        rw [mul_comm (ZMod.stdAddChar (f c - f 0)), mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      · have hne : Φ c ≠ 0 := hcK
        simp [hcK, hne]
  let ψAdd : K →+ ZMod p :=
    { toFun := fun u ↦ f u.1 - f 0 - BV a u.1
      map_zero' := by simp
      map_add' := fun u₁ u₂ ↦ by
        have h0 : φ u₂.1 u₁.1 = 0 := congrArg (fun L : V →ₗ[ZMod p] ZMod p ↦ L u₁.1) u₂.2
        rw [hφ u₂.1 u₁.1] at h0
        simp only [Submodule.coe_add, map_add]
        linear_combination sub_eq_zero.mp h0 }
  have hnat_smul : ∀ (n : ℕ) (x : K), (n : ZMod p) • x = n • x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ih, succ_nsmul]
  let ψ : K →ₗ[ZMod p] ZMod p :=
    { toAddHom := ψAdd.toAddHom
      map_smul' := fun r u ↦ by
        have hr_u : r • u = r.val • u := by
          conv_lhs => rw [← ZMod.natCast_zmod_val r]
          exact hnat_smul r.val u
        have hr_z : r • ψAdd u = r.val • ψAdd u := by
          rw [smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
        change ψAdd (r • u) = r • ψAdd u
        rw [hr_u, map_nsmul, hr_z] }
  have hsumK : (∑ c : V, if c ∈ K then
      (Fintype.card V : ℂ) * ZMod.stdAddChar (f c - f 0 - BV a c) else 0) =
      (Fintype.card V : ℂ) * ∑ u : K, ZMod.stdAddChar (ψ u) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_bij (fun (u : K) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  simp_rw [hinner_c] at hval
  rw [hsumK, sum_stdAddChar_linearMap (p := p) ψ] at hval
  split_ifs at hval with hψ
  · exact Or.inr (Complex.ofReal_injective
      (by rw [hcardK] at hval; simpa [Nat.cast_pow] using hval))
  · exact Or.inl (Complex.ofReal_injective (by rw [mul_zero] at hval; simpa using hval))

/-- Every quadratic vectorial function $F : V \to W$ over any prime field $\mathbb{F}_p$ is
plateaued (Section 2). -/
theorem IsQuadratic.isPlateaued
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) {F : V → W} (hF : IsQuadratic p F) :
    IsPlateaued (p := p) BV BW F := by
  rw [isPlateaued_iff]
  intro b _
  refine IsQuadratic.exists_isTPlateauedScalar BV ((isQuadratic_iff p _).mpr fun c ↦ ?_)
  obtain ⟨L, d, hLd⟩ := (isAffine_iff p _).mp ((isQuadratic_iff p F).mp hF c)
  exact (isAffine_iff p _).mpr ⟨(BW b).comp L, BW b d, fun x ↦ by
    rw [← (BW b).map_sub, hLd x, map_add, LinearMap.comp_apply]⟩

/-- Walsh equivalence between planar (perfect nonlinear) functions and vectorial bent functions on
any nontrivial finite $\mathbb{F}_p$-space $V$ (Section 2). -/
theorem isPlanar_iff_isBentVectorial
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W] [Nontrivial V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    IsPlanar F ↔ IsBentVectorial (p := p) BV BW F := by
  classical
  rw [isPlanar_iff_isBalanced_diff, isBentVectorial_iff]
  have hdiff_walsh : ∀ (c : V) (b : W),
      walshTransform (p := p) BV BW (fun z ↦ F (z + c) - F z) b 0 =
        ∑ z : V, ZMod.stdAddChar (BW b (F (z + c)) - BW b (F z)) := fun c b ↦ by
    rw [walshTransform_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_zero, LinearMap.zero_apply, sub_zero, (BW b).map_sub]
  constructor
  · intro hPlan b hb
    rw [isBentScalar_iff]
    intro a
    have hshift := normSq_scalarWalshTransform_eq_sum_shift (p := p) BV (fun x ↦ BW b (F x)) a
    have herase : ∀ c ∈ Finset.univ.erase (0 : V),
        (∑ z : V, ZMod.stdAddChar (BW b (F (z + c)) - BW b (F z))) *
          ZMod.stdAddChar (-BV a c) = 0 := fun c hc ↦ by
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hbal := (isBalanced_iff_walshTransform_zero BV BW hBW_right _).mp (hPlan c hc0) b hb
      rw [← hdiff_walsh c b, hbal, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
      Finset.sum_eq_zero herase, add_zero] at hshift
    simp only [add_zero, sub_self, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, map_zero, neg_zero] at hshift
    exact Complex.ofReal_injective hshift
  · intro hBent c hc0
    rw [isBalanced_iff_walshTransform_zero BV BW hBW_right]
    intro b hb
    rw [hdiff_walsh c b]
    set A : V → ℂ := fun u ↦ ∑ z : V, ZMod.stdAddChar (BW b (F (z + u)) - BW b (F z))
    have hfour : ∀ a : V, ∑ u : V, A u * ZMod.stdAddChar (-BV a u) = (Fintype.card V : ℂ) :=
      fun a ↦ by
        have hsq := (isBentScalar_iff BV _).mp (hBent b hb) a
        have hsh := normSq_scalarWalshTransform_eq_sum_shift (p := p) BV (fun x ↦ BW b (F x)) a
        rw [hsq, Complex.ofReal_natCast] at hsh
        exact hsh.symm
    have hinv : (∑ a : V, (∑ u : V, A u * ZMod.stdAddChar (-BV a u)) * ZMod.stdAddChar (BV a c)) =
        (∑ a : V, (Fintype.card V : ℂ) * ZMod.stdAddChar (BV a c)) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hfour a]
    have hlhs : (∑ a : V, (∑ u : V, A u * ZMod.stdAddChar (-BV a u)) * ZMod.stdAddChar (BV a c)) =
        A c * (Fintype.card V : ℂ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ u : V,
          (∑ a : V, A u * ZMod.stdAddChar (-BV a u) * ZMod.stdAddChar (BV a c)) =
            A u * ∑ a : V, ZMod.stdAddChar (BV a (c - u)) := fun u ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul, (BV a).map_sub]
        congr 2
        ring
      simp_rw [hterm, sum_stdAddChar_pairing_right BV hBV_right, sub_eq_zero]
      simp [mul_ite]
    have hrhs : (∑ a : V, (Fintype.card V : ℂ) * ZMod.stdAddChar (BV a c)) = 0 := by
      rw [← Finset.mul_sum, sum_stdAddChar_pairing_right BV hBV_right c]
      simp [hc0]
    rw [hlhs, hrhs] at hinv
    have hVne : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hinv).resolve_right hVne

end WalshFourthMoment

end Papers.arxiv_2410_00611
