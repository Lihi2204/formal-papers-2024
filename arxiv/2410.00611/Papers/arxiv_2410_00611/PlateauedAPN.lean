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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2410_00611.AlmostBalancedWalsh

import Mathlib.Data.Multiset.Filter
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Combinatorial Structure of Plateaued APN Functions

Imbalance bounds, Walsh fourth-moment APN characterization, amplitude-sum and bent-component
bounds, extreme-imbalance characterizations, modulo-$4$ congruences, minimal-image value
distributions, plateaued exclusions, and extremal witnesses on $\mathbb{F}_2^2$ and
$\mathbb{F}_{2^4}$ for Lukas Kölsch and Alexandr Polujan, *The combinatorial structure and value
distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* `balancedComponentsFinset`, `isBalanced_component_two_iff_walshTransform_zero`,
  `disjoint_bentComponentsFinset_balancedComponentsFinset` (balanced components and Walsh criteria).
* `imbalance_le_of_isAPN`, `even_add_of_isTPlateauedScalar_two`,
  `componentAmplitudeExp`, `isAPN_iff_sum_pow_four_walshTransform`,
  `sum_pow_two_mul_componentAmplitudeExp_of_isAPN`, `card_bentComponentsFinset_ge_of_isAPN`.
* `imbalance_bounds_of_isPlateaued_isAPN`, `imbalance_eq_lower_iff_of_isPlateaued_isAPN`,
  `imbalance_eq_upper_iff_of_isPlateaued_isAPN`, `exists_nat_imbalance_mod_four_eq_two`,
  `imbalance_le_sub_six_of_balancedComponentsFinset_nonempty`,
  `card_bentComponentsFinset_mod_four_eq_two`.
* `card_imageFinset_ge_of_isAPN`, `valueDistMultiset_of_isAPN_card_imageFinset_eq`,
  `valueDistMultiset_ne_second_of_isPlateaued_isAPN`,
  `balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image`.
* `apnLowerWitnessF_properties`, `cubeAPN_even_dim_properties`,
  `galoisField_two_four_cubeAPN_witness`.

## Source correspondence

* Section 2 (`\label{sec: 2}`): Walsh fourth-moment APN characterization; quadratic plateauedness.
* Section 6 (`\label{sec:APN}`): Proposition 6.1 (`\label{prop:KKK}`), Proposition 6.2
  (`\label{prop:carlet}`, `\label{eq:carlet}`), Proposition 6.3
  (`\label{prop: APNs with extreme imbalance}`), Lemma 6.4 (`\label{lem:balanced}`),
  Proposition 6.5 (`\label{eq:def}`), Theorem 6.6 (`\label{thm:KKK}`), Theorem 6.7
  (`\label{prop: 2nd impossible}`), and Theorem 6.8 (`\label{thm:nobalanced}`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

private lemma vecDot_right_nondeg {p n : ℕ} (v : VecSpace p n)
    (h : ∀ a : VecSpace p n, vecDotPairing p n a v = 0) : v = 0 :=
  vecDotPairing_eq_zero_of_forall_right h

/-! ### Balanced Component Finsets and Boolean Scalar Balancedness -/

section BalancedComponents

/-- Finset of nonzero balanced components $b \in W \setminus \{0\}$ of $F : V \to W$. -/
noncomputable def balancedComponentsFinset {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) : Finset W :=
  let _ := Classical.decPred (fun b : W ↦ IsBalanced (fun x ↦ BW b (F x)))
  (Finset.univ.erase (0 : W)).filter (fun b ↦ IsBalanced (fun x ↦ BW b (F x)))

lemma balancedComponentsFinset_def {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) :
    balancedComponentsFinset BW F =
      let _ := Classical.decPred (fun b : W ↦ IsBalanced (fun x ↦ BW b (F x)))
      (Finset.univ.erase (0 : W)).filter (fun b ↦ IsBalanced (fun x ↦ BW b (F x))) := by rfl

@[simp, grind =]
lemma mem_balancedComponentsFinset {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) (b : W) :
    b ∈ balancedComponentsFinset BW F ↔ b ≠ 0 ∧ IsBalanced (fun x ↦ BW b (F x)) := by
  rw [balancedComponentsFinset_def]; simp

/-- Every balanced component index is a nonzero element of $W$. -/
lemma balancedComponentsFinset_subset_erase_zero {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) :
    balancedComponentsFinset BW F ⊆ Finset.univ.erase (0 : W) := fun b hb ↦
  Finset.mem_erase.mpr ⟨(mem_balancedComponentsFinset BW F b).mp hb |>.1, Finset.mem_univ b⟩

/-- `balancedComponentsFinset BW F` is empty iff no nonzero component of $F$ is balanced. -/
lemma balancedComponentsFinset_eq_empty_iff {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W] [DecidableEq W]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) (F : V → W) :
    balancedComponentsFinset BW F = ∅ ↔ ∀ b : W, b ≠ 0 → ¬ IsBalanced (fun x ↦ BW b (F x)) := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_balancedComponentsFinset, not_and]

private lemma stdAddChar_two_eq_ite (z : ZMod 2) :
    ZMod.stdAddChar (N := 2) z = if z = 0 then (1 : ℂ) else -1 := by
  rcases (by revert z; decide : z = 0 ∨ z = 1) with rfl | rfl
  · simp
  · simp only [one_ne_zero, ↓reduceIte]
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
      show 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype V]

/-- A Boolean function $f : V \to \mathbb{F}_2$ is balanced if and only if its zero-frequency
scalar Walsh transform vanishes. -/
theorem isBalanced_scalar_two_iff_scalarWalshTransform_zero
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (f : V → ZMod 2) :
    IsBalanced f ↔ scalarWalshTransform (p := 2) BV f 0 = 0 := by
  let BW : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.mul (ZMod 2) (ZMod 2)
  rw [isBalanced_iff_walshTransform_zero (p := 2) BV BW (fun y hy ↦ by simpa [BW] using hy 1) f]
  have h1 : walshTransform (p := 2) BV BW f 1 0 = scalarWalshTransform (p := 2) BV f 0 := by
    simp [walshTransform_def, scalarWalshTransform_def, BW]
  refine ⟨fun h ↦ h1 ▸ h 1 one_ne_zero, fun h0 b hb ↦ ?_⟩
  exact (by revert b hb; decide : b = 1) ▸ h1.trans h0

/-- Component balancedness over $\mathbb{F}_2$ is equivalent to $W_F(b, 0) = 0$. -/
theorem isBalanced_component_two_iff_walshTransform_zero
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (F : V → W) (b : W) :
    IsBalanced (fun x ↦ BW b (F x)) ↔ walshTransform (p := 2) BV BW F b 0 = 0 := by
  rw [walshTransform_eq_scalarWalshTransform,
    isBalanced_scalar_two_iff_scalarWalshTransform_zero BV]

/-- Membership in `balancedComponentsFinset` over $\mathbb{F}_2$ via vanishing $W_F(b, 0)$. -/
theorem mem_balancedComponentsFinset_two_iff [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (F : V → W) (b : W) :
    b ∈ balancedComponentsFinset BW F ↔ b ≠ 0 ∧ walshTransform (p := 2) BV BW F b 0 = 0 := by
  rw [mem_balancedComponentsFinset, isBalanced_component_two_iff_walshTransform_zero BV BW F b]

/-- A bent Boolean function $f : V \to \mathbb{F}_2$ is never balanced. -/
theorem not_isBalanced_of_isBentScalar_two
    {BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2} {f : V → ZMod 2}
    (hBent : IsBentScalar (p := 2) BV f) : ¬ IsBalanced f := by
  rw [isBalanced_scalar_two_iff_scalarWalshTransform_zero BV f]; intro h0
  have hsq := (isBentScalar_iff BV f).mp hBent 0
  rw [h0, norm_zero, sq, zero_mul] at hsq
  linarith [show (0 : ℝ) < Fintype.card V from Nat.cast_pos.mpr Fintype.card_pos]

/-- The finsets of bent components and balanced components of $F : V \to W$ over $\mathbb{F}_2$ are
disjoint. -/
theorem disjoint_bentComponentsFinset_balancedComponentsFinset [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (F : V → W) :
    Disjoint (bentComponentsFinset (p := 2) BV BW F) (balancedComponentsFinset BW F) :=
  Finset.disjoint_left.mpr fun b hBent hBal ↦
    not_isBalanced_of_isBentScalar_two ((mem_bentComponentsFinset BV BW F b).mp hBent).2
      ((mem_balancedComponentsFinset BW F b).mp hBal).2

end BalancedComponents

/-! ### Imbalance Upper Bound for APN Functions -/

section APNImbalanceUpperBound

private lemma card_collisions_eq_card_add_sum_diffCount_zero
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : V → W) :
    (Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card =
      Fintype.card V + ∑ a ∈ Finset.univ.erase (0 : V), diffCount F a 0 := by
  let e : V × V ≃ V × V :=
    ⟨fun xy ↦ (xy.1, xy.2 - xy.1), fun xa ↦ (xa.1, xa.1 + xa.2),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hbij : (Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card =
      (Finset.univ.filter (fun xa : V × V ↦ F (xa.1 + xa.2) - F xa.1 = 0)).card :=
    Finset.card_bij (fun xy _ ↦ e xy) (fun ⟨x, y⟩ hxy ↦ by simp_all [e, sub_eq_zero])
      (fun _ _ _ _ h ↦ e.injective h) fun ⟨x, a⟩ hxa ↦
      ⟨(x, x + a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sub_eq_zero, eq_comm] using (Finset.mem_filter.mp hxa).2⟩, by simp [e]⟩
  have hC : (Finset.univ.filter (fun xa : V × V ↦ F (xa.1 + xa.2) - F xa.1 = 0)).card =
      ∑ a : V, diffCount F a 0 := by
    simp only [Finset.card_filter, diffCount_def, Fintype.sum_prod_type_right]
  rw [hbij, hC, ← Finset.add_sum_erase Finset.univ (fun a : V ↦ diffCount F a 0)
    (Finset.mem_univ 0), diffCount_def,
    show Finset.univ.filter (fun x : V ↦ F (x + 0) - F x = 0) = Finset.univ from by ext x; simp,
    Finset.card_univ]

private lemma sum_sq_preimageCard_le_of_isAPN
    {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n) {F : V → V} (hAPN : IsAPN F) :
    (∑ β : V, preimageCard F β ^ 2) ≤ 3 * 2 ^ n - 2 := by
  rw [sum_sq_preimageCard_eq_card_collisions, card_collisions_eq_card_add_sum_diffCount_zero]
  have hsum : ∑ a ∈ Finset.univ.erase (0 : V), diffCount F a 0 ≤ (2 ^ n - 1) * 2 :=
    (Finset.sum_le_sum fun a ha ↦ (isAPN_iff F).mp hAPN a (Finset.mem_erase.mp ha).1 0).trans_eq <|
      by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        hcard, smul_eq_mul]
  have := Nat.one_le_two_pow (n := n); omega

/-- Every APN function $F : V \to V$ on an $n$-dimensional $\mathbb{F}_2$-space satisfies
$\mathrm{Nb}_F \le 2^{n+1} - 2$. -/
theorem imbalance_le_of_isAPN
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n) {F : V → V} (hAPN : IsAPN F) :
    imbalance (p := 2) BV BV F ≤ (2 : ℝ) ^ (n + 1) - 2 := by
  have hsq := sum_sq_preimageCard_eq_add_imbalance (p := 2) BV BV hBV_right F
  rw [show (Fintype.card V : ℝ) = (2 : ℝ) ^ n by rw [hcard, Nat.cast_pow, Nat.cast_ofNat], sq,
    mul_div_cancel_right₀ _ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne'] at hsq
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle_R : ((∑ β : V, preimageCard F β ^ 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ n - 2 := by
    rw [← show ((3 * 2 ^ n - 2 : ℕ) : ℝ) = 3 * (2 : ℝ) ^ n - 2 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact Nat.cast_le.mpr (sum_sq_preimageCard_le_of_isAPN hcard hAPN)
  linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]

/-- Specialization of `imbalance_le_of_isAPN` to `VecSpace 2 n`. -/
theorem prop_kkk_vecSpace {n : ℕ} {F : VecSpace 2 n → VecSpace 2 n} (hAPN : IsAPN F) :
    imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F ≤ (2 : ℝ) ^ (n + 1) - 2 :=
  imbalance_le_of_isAPN (vecDotPairing 2 n) vecDot_right_nondeg (card_vecSpace 2 n) hAPN

end APNImbalanceUpperBound

/-! ### Boolean Component Amplitudes, Walsh Fourth Moment, and Bent Component Bounds -/

section CarletAmplitudeAndBentBounds

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

private lemma exists_normSq_scalarWalshTransform_ne_zero {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (f : V → ZMod p) : ∃ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 ≠ 0 := by
  by_contra! hall
  have hparse := sum_normSq_scalarWalshTransform (p := p) BV hBV_right f
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith [Finset.sum_eq_zero (s := Finset.univ) fun a _ ↦ hall a]

private lemma even_of_sq_eq_two_pow : ∀ (M k : ℕ), k ^ 2 = 2 ^ M → Even M
  | 0, _, _ => ⟨0, rfl⟩
  | 1, k, hk => by
    obtain ⟨r, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨1, by omega⟩; ring_nf at hk; omega
  | M + 2, k, hk => by
    obtain ⟨r, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨2 ^ (M + 1), by rw [hk]; ring⟩
    have hmul : 4 * r ^ 2 = 4 * 2 ^ M := by linear_combination hk
    exact (even_of_sq_eq_two_pow M r (by omega)).add ⟨1, rfl⟩

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype V]

/-- For any Boolean $s$-plateaued function $f : V \to \mathbb{F}_2$ on an $n$-dimensional space,
$n + s$ is even. -/
theorem even_add_of_isTPlateauedScalar_two
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n s : ℕ} (hcard : Fintype.card V = 2 ^ n) {f : V → ZMod 2}
    (hf : IsTPlateauedScalar (p := 2) BV s f) : Even (n + s) := by
  obtain ⟨a, ha⟩ := exists_normSq_scalarWalshTransform_ne_zero BV hBV_right f
  have hval := ((isTPlateauedScalar_iff BV s f).mp hf a).resolve_left ha
  let m : ℤ := ∑ x : V, if f x - BV a x = 0 then (1 : ℤ) else -1
  have hm : scalarWalshTransform (p := 2) BV f a = (m : ℂ) := by
    rw [scalarWalshTransform_def, Int.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [stdAddChar_two_eq_ite]; split_ifs <;> simp
  have hsq_m : ‖scalarWalshTransform (p := 2) BV f a‖ ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [hm, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Int.cast_pow,
      show (m ^ 2 : ℤ) = ((m.natAbs ^ 2 : ℕ) : ℤ) by rw [Nat.cast_pow, Int.natAbs_sq],
      Int.cast_natCast]
  exact even_of_sq_eq_two_pow (n + s) m.natAbs (Nat.cast_injective (R := ℝ)
    (by rw [← hsq_m, hval, hcard]; push_cast; ring))

/-- Binary amplitude exponent $\lambda_b = (n + s_b) / 2$ of the component $\langle b, F \rangle$
when it is $s_b$-plateaued (and $0$ otherwise). -/
noncomputable def componentAmplitudeExp
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (n : ℕ) (F : V → W) (b : W) : ℕ :=
  let _ := Classical.propDecidable (∃ s : ℕ, IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x)))
  if h : ∃ s : ℕ, IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x)) then
    (n + Classical.choose h) / 2
  else 0

lemma componentAmplitudeExp_def
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (n : ℕ) (F : V → W) (b : W) :
    componentAmplitudeExp BV BW n F b =
      let _ := Classical.propDecidable
        (∃ s : ℕ, IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x)))
      if h : ∃ s : ℕ, IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x)) then
        (n + Classical.choose h) / 2
      else 0 := by rfl

/-- Evaluation of `componentAmplitudeExp` on an $s$-plateaued component. -/
lemma componentAmplitudeExp_eq_of_isTPlateauedScalar
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (n : ℕ) (F : V → W) (b : W) {s : ℕ}
    (hs : IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x))) :
    componentAmplitudeExp BV BW n F b = (n + s) / 2 := by
  rw [componentAmplitudeExp_def]; split_ifs with h
  · rw [isTPlateauedScalar_unique BV hBV_right (Classical.choose_spec h) hs]
  · exact absurd ⟨s, hs⟩ h

/-- For an $s$-plateaued Boolean component on an $n$-dimensional space, $2 \lambda_b = n + s$. -/
lemma two_mul_componentAmplitudeExp_eq
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    (F : V → W) (b : W) {s : ℕ}
    (hs : IsTPlateauedScalar (p := 2) BV s (fun x ↦ BW b (F x))) :
    2 * componentAmplitudeExp BV BW n F b = n + s := by
  rw [componentAmplitudeExp_eq_of_isTPlateauedScalar BV hBV_right BW n F b hs]
  obtain ⟨k, hk⟩ := even_add_of_isTPlateauedScalar_two BV hBV_right hcard hs; omega

/-- For any nonzero component of a plateaued Boolean map, $n \le 2 \lambda_b$. -/
lemma le_two_mul_componentAmplitudeExp
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F) {b : W} (hb : b ≠ 0) :
    n ≤ 2 * componentAmplitudeExp BV BW n F b := by
  obtain ⟨s, hs⟩ := (isPlateaued_iff BV BW F).mp hPlat b hb
  have := two_mul_componentAmplitudeExp_eq BV hBV_right BW hcard F b hs; omega

/-- Squared Walsh spectrum dichotomy $|W_F(b, a)|^2 \in \{0, 2^{2 \lambda_b}\}$ for nonzero
components of a plateaued Boolean vectorial function. -/
theorem sq_norm_walshTransform_eq_zero_or_pow_componentAmplitudeExp
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F) {b : W} (hb : b ≠ 0) (a : V) :
    ‖walshTransform (p := 2) BV BW F b a‖ ^ 2 = 0 ∨
      ‖walshTransform (p := 2) BV BW F b a‖ ^ 2 =
        (2 : ℝ) ^ (2 * componentAmplitudeExp BV BW n F b) := by
  obtain ⟨s, hs⟩ := (isPlateaued_iff BV BW F).mp hPlat b hb
  have heq := two_mul_componentAmplitudeExp_eq BV hBV_right BW hcard F b hs
  rcases (isTPlateauedScalar_iff BV s _).mp hs a with h0 | hval
  · exact Or.inl (by rwa [walshTransform_eq_scalarWalshTransform])
  · exact Or.inr (by rw [walshTransform_eq_scalarWalshTransform, hval, hcard, heq]; push_cast; ring)

/-- Walsh amplitude dichotomy $|W_F(b, a)| \in \{0, 2^{\lambda_b}\}$ for nonzero components of a
plateaued Boolean vectorial function. -/
theorem norm_walshTransform_eq_zero_or_pow_componentAmplitudeExp
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F) {b : W} (hb : b ≠ 0) (a : V) :
    ‖walshTransform (p := 2) BV BW F b a‖ = 0 ∨
      ‖walshTransform (p := 2) BV BW F b a‖ =
        (2 : ℝ) ^ componentAmplitudeExp BV BW n F b := by
  rcases sq_norm_walshTransform_eq_zero_or_pow_componentAmplitudeExp BV hBV_right BW hcard hPlat hb
      a with h0 | hsq
  · exact Or.inl (sq_eq_zero_iff.mp h0)
  · right
    rw [show (2 : ℝ) ^ (2 * componentAmplitudeExp BV BW n F b) =
      ((2 : ℝ) ^ componentAmplitudeExp BV BW n F b) ^ 2 by ring] at hsq
    nlinarith [norm_nonneg (walshTransform (p := 2) BV BW F b a),
      show (0 : ℝ) ≤ (2 : ℝ) ^ componentAmplitudeExp BV BW n F b by positivity]

/-- Characterization of bent components of a plateaued Boolean function by $\lambda_b = n / 2$. -/
theorem mem_bentComponentsFinset_iff_componentAmplitudeExp [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F) (b : W) :
    b ∈ bentComponentsFinset (p := 2) BV BW F ↔
      b ≠ 0 ∧ componentAmplitudeExp BV BW n F b = n / 2 := by
  rw [mem_bentComponentsFinset, isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right]
  refine and_congr_right fun hb ↦ ⟨fun h0 ↦ ?_, fun hdiv ↦ ?_⟩
  · rw [componentAmplitudeExp_eq_of_isTPlateauedScalar BV hBV_right BW n F b h0, add_zero]
  · obtain ⟨s, hs⟩ := (isPlateaued_iff BV BW F).mp hPlat b hb
    have h2 := two_mul_componentAmplitudeExp_eq BV hBV_right BW hcard F b hs
    rwa [show s = 0 by omega] at hs

private lemma two_mul_le_sq_of_even {m : ℕ} (hm : Even m) : 2 * m ≤ m ^ 2 := by
  obtain ⟨k, rfl⟩ := hm; rcases k with _ | k <;> [simp; nlinarith]

/-- Universal lower bound on the fourth moment of the Walsh transform of a self-map
$F : V \to V$ over $\mathbb{F}_2$. -/
theorem sum_pow_four_norm_walshTransform_ge_two [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n) (F : V → V) :
    ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) ≤
      ∑ b ∈ Finset.univ.erase (0 : V), ∑ a : V, ‖walshTransform (p := 2) BV BV F b a‖ ^ 4 := by
  rw [sum_pow_four_norm_walshTransform_self (p := 2) BV hBV_right F]
  have hsum_nat : (2 ^ n - 1) * (2 * 2 ^ n) ≤
      ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, diffCount F c d ^ 2 := by
    rw [← show ∑ _c ∈ Finset.univ.erase (0 : V), (2 * 2 ^ n) = (2 ^ n - 1) * (2 * 2 ^ n) by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        hcard, smul_eq_mul]]
    exact Finset.sum_le_sum fun c hc ↦ by
      rw [← hcard, ← sum_diffCount F c, Finset.mul_sum]
      exact Finset.sum_le_sum fun d _ ↦
        two_mul_le_sq_of_even (diffCount_even_of_char_two F (Finset.mem_erase.mp hc).1 d)
  have hsum_R : ((2 : ℝ) ^ n - 1) * (2 * (2 : ℝ) ^ n) ≤
      ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, (diffCount F c d : ℝ) ^ 2 := by
    rw [← show (((2 ^ n - 1) * (2 * 2 ^ n) : ℕ) : ℝ) = ((2 : ℝ) ^ n - 1) * (2 * (2 : ℝ) ^ n) by
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl]
    exact_mod_cast hsum_nat
  rw [show (Fintype.card V : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) by
    rw [hcard, Nat.cast_pow]; push_cast; ring]
  linarith [mul_le_mul_of_nonneg_left hsum_R (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n)),
    show (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ n - 1) * (2 * (2 : ℝ) ^ n)) =
      ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) by ring]

/-- Walsh fourth-moment characterization of APN functions over $\mathbb{F}_2$: $F : V \to V$ is APN
if and only if $\sum_{b \ne 0} \sum_{a \in V} |W_F(b, a)|^4 = (2^n - 1) 2^{3n + 1}$. -/
theorem isAPN_iff_sum_pow_four_walshTransform [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n) (F : V → V) :
    IsAPN F ↔
      (∑ b ∈ Finset.univ.erase (0 : V), ∑ a : V, ‖walshTransform (p := 2) BV BV F b a‖ ^ 4) =
        ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) := by
  rw [sum_pow_four_norm_walshTransform_self (p := 2) BV hBV_right F]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hrhs_id : ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) =
      (2 : ℝ) ^ (2 * n) * (((2 ^ n - 1) * (2 * 2 ^ n) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [show (Fintype.card V : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) by
    rw [hcard, Nat.cast_pow]; push_cast; ring, hrhs_id]
  have hsum_base : (∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, 2 * diffCount F c d) =
      (2 ^ n - 1) * (2 * 2 ^ n) := by
    have hc : ∀ c : V, (∑ d : V, 2 * diffCount F c d) = 2 * 2 ^ n := fun c ↦ by
      rw [← Finset.mul_sum, sum_diffCount F c, hcard]
    simp_rw [hc]; rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, hcard, smul_eq_mul]
  refine ⟨fun hAPN ↦ ?_, fun heqR ↦ ?_⟩
  · have h2val := (isDifferentialAtMostTwoValued_iff 2 F).mp
      (isDifferentialAtMostTwoValued_of_isAPN hAPN)
    have heq_nat : (∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, diffCount F c d ^ 2) =
        ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, 2 * diffCount F c d :=
      Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d _ ↦ by
        rcases h2val c (Finset.mem_erase.mp hc).1 d with h0 | h2 <;> [rw [h0]; rw [h2]] <;> rfl
    congr 1; rw [← hsum_base, ← heq_nat]; push_cast; rfl
  · have heq_nat : (∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, diffCount F c d ^ 2) =
        ∑ c ∈ Finset.univ.erase (0 : V), ∑ d : V, 2 * diffCount F c d := by
      rw [hsum_base]; exact_mod_cast mul_left_cancel₀ h2n_pos.ne' heqR
    rw [isAPN_iff]; intro a ha b; by_contra! hgt
    obtain ⟨k, hk⟩ := diffCount_even_of_char_two F ha b
    have hstrict : 2 * diffCount F a b < diffCount F a b ^ 2 := by
      rw [hk]; nlinarith [show 2 ≤ k by omega]
    have hle_all : ∀ c ∈ Finset.univ.erase (0 : V), ∀ d : V,
        2 * diffCount F c d ≤ diffCount F c d ^ 2 := fun c hc d ↦
      two_mul_le_sq_of_even (diffCount_even_of_char_two F (Finset.mem_erase.mp hc).1 d)
    have ha_mem : a ∈ Finset.univ.erase (0 : V) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have := Finset.sum_lt_sum (fun c hc ↦ Finset.sum_le_sum fun d _ ↦ hle_all c hc d)
      ⟨a, ha_mem, Finset.sum_lt_sum (fun d _ ↦ hle_all a ha_mem d) ⟨b, Finset.mem_univ b, hstrict⟩⟩
    omega

/-- Specialization of `isAPN_iff_sum_pow_four_walshTransform` to `VecSpace 2 n`. -/
theorem isAPN_iff_sum_pow_four_walshTransform_vecSpace {n : ℕ}
    (F : VecSpace 2 n → VecSpace 2 n) :
    IsAPN F ↔
      (∑ b ∈ Finset.univ.erase (0 : VecSpace 2 n), ∑ a : VecSpace 2 n,
          ‖walshTransform (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F b a‖ ^ 4) =
        ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) :=
  isAPN_iff_sum_pow_four_walshTransform (vecDotPairing 2 n) vecDot_right_nondeg
    (card_vecSpace 2 n) F

/-- Squared-amplitude sum identity for plateaued APN functions:
$\sum_{b \in V \setminus \{0\}} 2^{2 \lambda_b} = 2^{n+1} (2^n - 1)$. -/
theorem sum_pow_two_mul_componentAmplitudeExp_of_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    (∑ b ∈ Finset.univ.erase (0 : V), 2 ^ (2 * componentAmplitudeExp BV BV n F b)) =
      2 ^ (n + 1) * (2 ^ n - 1) := by
  have h4 := (isAPN_iff_sum_pow_four_walshTransform BV hBV_right hcard F).mp hAPN
  have hcomp : ∀ b ∈ Finset.univ.erase (0 : V),
      (∑ a : V, ‖walshTransform (p := 2) BV BV F b a‖ ^ 4) =
        (2 : ℝ) ^ (2 * componentAmplitudeExp BV BV n F b) * (2 : ℝ) ^ (2 * n) := fun b hb ↦ by
    have hterm : ∀ a : V, ‖walshTransform (p := 2) BV BV F b a‖ ^ 4 =
        (2 : ℝ) ^ (2 * componentAmplitudeExp BV BV n F b) *
          ‖walshTransform (p := 2) BV BV F b a‖ ^ 2 := fun a ↦ by
      have h4z : ‖walshTransform (p := 2) BV BV F b a‖ ^ 4 =
          (‖walshTransform (p := 2) BV BV F b a‖ ^ 2) ^ 2 := by ring
      rcases sq_norm_walshTransform_eq_zero_or_pow_componentAmplitudeExp BV hBV_right BV hcard
          hPlat (Finset.mem_erase.mp hb).1 a with h0 | hval <;>
        [rw [h4z, h0]; rw [h4z, hval]] <;> ring
    simp_rw [hterm, ← Finset.mul_sum, sum_normSq_walshTransform (p := 2) BV hBV_right BV F b,
      hcard, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [Finset.sum_congr rfl hcomp, ← Finset.sum_mul, show ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (3 * n + 1) =
    ((2 ^ (n + 1) * (2 ^ n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) by
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring] at h4
  have hR := mul_right_cancel₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n)).ne' h4
  exact Nat.cast_injective ((by push_cast; rfl :
    ((∑ b ∈ Finset.univ.erase (0 : V), 2 ^ (2 * componentAmplitudeExp BV BV n F b) : ℕ) : ℝ) =
      ∑ b ∈ Finset.univ.erase (0 : V), (2 : ℝ) ^ (2 * componentAmplitudeExp BV BV n F b)).trans hR)

private lemma three_dvd_two_pow_sub_one_of_even {n : ℕ} (hEven : Even n) : 3 ∣ 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ := hEven
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih; have := Nat.one_le_two_pow (n := k + k)
    have : 2 ^ (k + 1 + (k + 1)) = 4 * 2 ^ (k + k) := by ring
    exact ⟨2 ^ (k + k) + m, by omega⟩

private lemma two_mul_componentAmplitudeExp_ge_add_two_of_notMem_bent [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hEven : Even n)
    (hcard : Fintype.card V = 2 ^ n) {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F)
    {b : W} (hb : b ≠ 0) (hnb : b ∉ bentComponentsFinset (p := 2) BV BW F) :
    n + 2 ≤ 2 * componentAmplitudeExp BV BW n F b := by
  rw [mem_bentComponentsFinset_iff_componentAmplitudeExp BV hBV_right BW hcard hPlat b] at hnb
  have hne : componentAmplitudeExp BV BW n F b ≠ n / 2 := fun h ↦ hnb ⟨hb, h⟩
  have hge := le_two_mul_componentAmplitudeExp BV hBV_right BW hcard hPlat hb
  obtain ⟨k, rfl⟩ := hEven; omega

/-- Lower bound on the number of bent components of an even-dimension plateaued APN function:
$2 (2^n - 1) \le 3 \cdot |\mathcal{B}(F)|$ and $2 (2^n - 1) / 3 \le |\mathcal{B}(F)|$. -/
theorem card_bentComponentsFinset_ge_of_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    2 * (2 ^ n - 1) ≤ 3 * (bentComponentsFinset (p := 2) BV BV F).card ∧
      2 * (2 ^ n - 1) / 3 ≤ (bentComponentsFinset (p := 2) BV BV F).card := by
  set U := Finset.univ.erase (0 : V); set B := bentComponentsFinset (p := 2) BV BV F
  have hBU : B ⊆ U := fun b hb ↦
    Finset.mem_erase.mpr ⟨(mem_bentComponentsFinset BV BV F b).mp hb |>.1, Finset.mem_univ b⟩
  have hU_card : U.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hBle : B.card ≤ 2 ^ n - 1 := hU_card ▸ Finset.card_le_card hBU
  have hcarlet := sum_pow_two_mul_componentAmplitudeExp_of_isAPN BV hBV_right hcard hPlat hAPN
  have hsplit := Finset.sum_sdiff hBU (f := fun b ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b))
  have hB_sum : (∑ b ∈ B, 2 ^ (2 * componentAmplitudeExp BV BV n F b)) = B.card * 2 ^ n := by
    have hterm : ∀ b ∈ B, 2 ^ (2 * componentAmplitudeExp BV BV n F b) = 2 ^ n := fun b hb ↦ by
      have hdiv := ((mem_bentComponentsFinset_iff_componentAmplitudeExp BV hBV_right BV hcard hPlat
        b).mp hb).2
      obtain ⟨k, rfl⟩ := hEven
      rw [show 2 * componentAmplitudeExp BV BV (k + k) F b = k + k by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hrest_ge : (2 ^ n - 1 - B.card) * (4 * 2 ^ n) ≤
      ∑ b ∈ U \ B, 2 ^ (2 * componentAmplitudeExp BV BV n F b) := by
    rw [← show ∑ _b ∈ U \ B, (4 * 2 ^ n) = (2 ^ n - 1 - B.card) * (4 * 2 ^ n) by
      rw [Finset.sum_const, Finset.card_sdiff_of_subset hBU, hU_card, smul_eq_mul]]
    exact Finset.sum_le_sum fun b hb ↦ (show 4 * 2 ^ n = 2 ^ (n + 2) by ring) ▸
      Nat.pow_le_pow_right (by decide : 0 < 2)
        (two_mul_componentAmplitudeExp_ge_add_two_of_notMem_bent BV hBV_right BV hEven hcard hPlat
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1 (Finset.mem_sdiff.mp hb).2)
  have hmul : (B.card + (2 ^ n - 1 - B.card) * 4) * 2 ^ n ≤ (2 * (2 ^ n - 1)) * 2 ^ n := by
    change ∑ b ∈ U, 2 ^ (2 * componentAmplitudeExp BV BV n F b) = 2 ^ (n + 1) * (2 ^ n - 1)
      at hcarlet
    linarith [show 2 ^ (n + 1) * (2 ^ n - 1) = (2 * (2 ^ n - 1)) * 2 ^ n by ring,
      show (B.card + (2 ^ n - 1 - B.card) * 4) * 2 ^ n =
        (2 ^ n - 1 - B.card) * (4 * 2 ^ n) + B.card * 2 ^ n by ring]
  have := Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < 2 ^ n)
  omega

/-- Specialization of the squared-amplitude sum identity and even-dimension bent-component lower
bound to `VecSpace 2 n`. -/
theorem prop_carlet_vecSpace {n : ℕ} {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F) :
    (∑ b ∈ Finset.univ.erase (0 : VecSpace 2 n),
        2 ^ (2 * componentAmplitudeExp (vecDotPairing 2 n) (vecDotPairing 2 n) n F b)) =
      2 ^ (n + 1) * (2 ^ n - 1) ∧
    (Even n → 2 * (2 ^ n - 1) / 3 ≤
      (bentComponentsFinset (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F).card) :=
  ⟨sum_pow_two_mul_componentAmplitudeExp_of_isAPN (vecDotPairing 2 n) vecDot_right_nondeg
    (card_vecSpace 2 n) hPlat hAPN,
   fun hEven ↦ (card_bentComponentsFinset_ge_of_isAPN (vecDotPairing 2 n) vecDot_right_nondeg
    hEven (card_vecSpace 2 n) hPlat hAPN).2⟩

end CarletAmplitudeAndBentBounds

/-! ### Extreme Imbalance Bounds, Characterizations, and Modulo-$4$ Congruences -/

section ExtremeImbalanceAndCongruences

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype V]

private lemma sq_norm_walshTransform_zero_eq_ite_balanced [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → W} (hPlat : IsPlateaued (p := 2) BV BW F) {b : W} (hb : b ≠ 0) :
    ‖walshTransform (p := 2) BV BW F b 0‖ ^ 2 =
      if b ∈ balancedComponentsFinset BW F then 0
      else (2 : ℝ) ^ (2 * componentAmplitudeExp BV BW n F b) := by
  split_ifs with hbal
  · rw [(mem_balancedComponentsFinset_two_iff BV BW F b).mp hbal |>.2, norm_zero, sq, zero_mul]
  · have hne : walshTransform (p := 2) BV BW F b 0 ≠ 0 := fun h0 ↦
      hbal ((mem_balancedComponentsFinset_two_iff BV BW F b).mpr ⟨hb, h0⟩)
    exact (sq_norm_walshTransform_eq_zero_or_pow_componentAmplitudeExp BV hBV_right BW hcard hPlat
      hb 0).resolve_left fun h0 ↦ hne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

private lemma nat_imbalance_decomposition_of_isPlateaued_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    imbalance (p := 2) BV BV F =
        ((∑ b ∈ Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F,
          2 ^ (2 * componentAmplitudeExp BV BV n F b - n) : ℕ) : ℝ) ∧
      (∑ b ∈ Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F,
          2 ^ (2 * componentAmplitudeExp BV BV n F b - n)) +
        (∑ b ∈ balancedComponentsFinset BV F,
          2 ^ (2 * componentAmplitudeExp BV BV n F b - n)) = 2 ^ (n + 1) - 2 := by
  set U := Finset.univ.erase (0 : V); set S := balancedComponentsFinset BV F
  set g := fun b : V ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n)
  have hSU : S ⊆ U := balancedComponentsFinset_subset_erase_zero BV F
  have hg_mul : ∀ b ∈ U, g b * 2 ^ n = 2 ^ (2 * componentAmplitudeExp BV BV n F b) := fun b hb ↦ by
    dsimp [g]
    rw [← pow_add, Nat.sub_add_cancel
      (le_two_mul_componentAmplitudeExp BV hBV_right BV hcard hPlat (Finset.mem_erase.mp hb).1)]
  have himb : imbalance (p := 2) BV BV F = ((∑ b ∈ U \ S, g b : ℕ) : ℝ) := by
    rw [imbalance_def, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have hsum_R : (∑ b ∈ U, ‖walshTransform (p := 2) BV BV F b 0‖ ^ 2) =
        ((∑ b ∈ U \ S, g b : ℕ) : ℝ) * (2 : ℝ) ^ n := by
      rw [(Finset.sum_sdiff hSU (f := fun b : V ↦ ‖walshTransform (p := 2) BV BV F b 0‖ ^ 2)).symm]
      have hS0 : ∑ b ∈ S, ‖walshTransform (p := 2) BV BV F b 0‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          rw [sq_norm_walshTransform_zero_eq_ite_balanced BV hBV_right BV hcard hPlat
            (Finset.mem_erase.mp (hSU hb)).1]
          split_ifs with h <;> [rfl; exact absurd hb h]
      have hUS : (∑ b ∈ U \ S, ‖walshTransform (p := 2) BV BV F b 0‖ ^ 2) =
          ∑ b ∈ U \ S, ((g b : ℝ) * (2 : ℝ) ^ n) :=
        Finset.sum_congr rfl fun b hb ↦ by
          obtain ⟨hbU, hnb⟩ := Finset.mem_sdiff.mp hb
          rw [sq_norm_walshTransform_zero_eq_ite_balanced BV hBV_right BV hcard hPlat
            (Finset.mem_erase.mp hbU).1]
          split_ifs with h <;> [exact absurd h hnb; exact_mod_cast (hg_mul b hbU).symm]
      rw [hS0, add_zero, hUS, ← Finset.sum_mul]; push_cast; rfl
    rw [hsum_R, mul_div_cancel_right₀ _ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne']
  refine ⟨himb, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ n) ?_⟩
  rw [Finset.sum_sdiff hSU, Finset.sum_mul, Finset.sum_congr rfl hg_mul,
    sum_pow_two_mul_componentAmplitudeExp_of_isAPN BV hBV_right hcard hPlat hAPN,
    show 2 ^ (n + 1) = 2 * 2 ^ n by ring, Nat.sub_mul, Nat.mul_sub, mul_one]

private lemma bent_subset_and_sum_pow_sub [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) :
    bentComponentsFinset (p := 2) BV BV F ⊆
        Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F ∧
      (∑ b ∈ (Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F) \
          bentComponentsFinset (p := 2) BV BV F,
          2 ^ (2 * componentAmplitudeExp BV BV n F b - n)) +
        (bentComponentsFinset (p := 2) BV BV F).card =
      ∑ b ∈ Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F,
        2 ^ (2 * componentAmplitudeExp BV BV n F b - n) := by
  set B := bentComponentsFinset (p := 2) BV BV F
  set US := Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F
  set g := fun b : V ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n)
  have hBUS : B ⊆ US := fun b hb ↦ Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨(mem_bentComponentsFinset BV BV F b).mp hb |>.1, Finset.mem_univ b⟩,
     Finset.disjoint_left.mp (disjoint_bentComponentsFinset_balancedComponentsFinset BV BV F) hb⟩
  have hB_sum : (∑ b ∈ B, g b) = B.card := by
    have hterm : ∀ b ∈ B, g b = 1 := fun b hb ↦ by
      have hdiv := ((mem_bentComponentsFinset_iff_componentAmplitudeExp BV hBV_right BV hcard hPlat
        b).mp hb).2
      obtain ⟨k, rfl⟩ := hEven; dsimp [g]
      rw [show 2 * componentAmplitudeExp BV BV (k + k) F b - (k + k) = 0 by omega, pow_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨hBUS, hB_sum ▸ Finset.sum_sdiff hBUS⟩

/-- Lower and upper bounds $(2^{n+1} - 2) / 3 \le \mathrm{Nb}_F \le 2^{n+1} - 2$ for plateaued APN
functions in even dimension. -/
theorem imbalance_bounds_of_isPlateaued_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    ((2 : ℝ) ^ (n + 1) - 2) / 3 ≤ imbalance (p := 2) BV BV F ∧
      imbalance (p := 2) BV BV F ≤ (2 : ℝ) ^ (n + 1) - 2 := by
  refine ⟨?_, imbalance_le_of_isAPN BV hBV_right hcard hAPN⟩
  obtain ⟨himb, _⟩ := nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  obtain ⟨_, hsplit⟩ := bent_subset_and_sum_pow_sub BV hBV_right hEven hcard hPlat
  have hbent := (card_bentComponentsFinset_ge_of_isAPN BV hBV_right hEven hcard hPlat hAPN).1
  set M := ∑ b ∈ Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F,
    2 ^ (2 * componentAmplitudeExp BV BV n F b - n)
  have hR : 2 * ((2 : ℝ) ^ n - 1) ≤ 3 * (M : ℝ) := by
    have hcast : ((2 * (2 ^ n - 1) : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    exact hcast ▸ (by exact_mod_cast (by omega : 2 * (2 ^ n - 1) ≤ 3 * M))
  rw [himb]; linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]

/-- Lower-bound equality characterization: $\mathrm{Nb}_F = (2^{n+1} - 2) / 3$ holds if and only if
$F$ has $2 (2^n - 1) / 3$ bent components and $(2^n - 1) / 3$ balanced components. -/
theorem imbalance_eq_lower_iff_of_isPlateaued_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    imbalance (p := 2) BV BV F = ((2 : ℝ) ^ (n + 1) - 2) / 3 ↔
      (bentComponentsFinset (p := 2) BV BV F).card = 2 * (2 ^ n - 1) / 3 ∧
        (balancedComponentsFinset BV F).card = (2 ^ n - 1) / 3 := by
  obtain ⟨himb, _⟩ := nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  obtain ⟨hBUS, hsplit_US⟩ := bent_subset_and_sum_pow_sub BV hBV_right hEven hcard hPlat
  have hbent_ge := (card_bentComponentsFinset_ge_of_isAPN BV hBV_right hEven hcard hPlat hAPN).2
  set U := Finset.univ.erase (0 : V); set S := balancedComponentsFinset BV F
  set B := bentComponentsFinset (p := 2) BV BV F
  set g := fun b : V ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n)
  change (∑ b ∈ (U \ S) \ B, g b) + B.card = ∑ b ∈ U \ S, g b at hsplit_US
  have hSU : S ⊆ U := balancedComponentsFinset_subset_erase_zero BV F
  have hBU : B ⊆ U := fun b hb ↦ (Finset.mem_sdiff.mp (hBUS hb)).1
  have hU_card : U.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  obtain ⟨q, hq⟩ := three_dvd_two_pow_sub_one_of_even hEven
  have hdiv_eq_R : ((2 * (2 ^ n - 1) / 3 : ℕ) : ℝ) = ((2 : ℝ) ^ (n + 1) - 2) / 3 := by
    have hN : ((2 ^ n - 1 : ℕ) : ℝ) = ((3 * q : ℕ) : ℝ) := by rw [hq]
    rw [Nat.cast_sub Nat.one_le_two_pow] at hN; push_cast at hN
    rw [show 2 * (2 ^ n - 1) / 3 = 2 * q by omega]; push_cast
    linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]
  rw [himb, ← hdiv_eq_R]
  constructor
  · intro heqR
    have heqN : ∑ b ∈ U \ S, g b = 2 * (2 ^ n - 1) / 3 := Nat.cast_injective heqR
    have hB_eq : B.card = 2 * (2 ^ n - 1) / 3 := by omega
    have hrem0 : ∑ b ∈ (U \ S) \ B, g b = 0 := by omega
    have hempty : (U \ S) \ B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      have h1 : 1 ≤ g b := Nat.one_le_two_pow
      have := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) hb; omega
    have hUS_eq_B : U \ S = B := Subset.antisymm (fun b hb ↦ by
      by_contra hnb; exact Finset.notMem_empty b (hempty ▸ Finset.mem_sdiff.mpr ⟨hb, hnb⟩)) hBUS
    have hcard_US := congrArg Finset.card hUS_eq_B
    rw [Finset.card_sdiff_of_subset hSU, hU_card, hB_eq] at hcard_US
    have hS_le : S.card ≤ 2 ^ n - 1 := hU_card ▸ Finset.card_le_card hSU
    exact ⟨hB_eq, by omega⟩
  · rintro ⟨hB_eq, hS_eq⟩
    have hunion_eq : B ∪ S = U := Finset.eq_of_subset_of_card_le (Finset.union_subset hBU hSU) <| by
      have hdisj := disjoint_bentComponentsFinset_balancedComponentsFinset BV BV F
      rw [Finset.card_union_of_disjoint hdisj, hB_eq, hS_eq, hU_card]; omega
    have hempty : (U \ S) \ B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      obtain ⟨hbUS, hnbB⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hbU, hnbS⟩ := Finset.mem_sdiff.mp hbUS
      rcases Finset.mem_union.mp (hunion_eq ▸ hbU) with h1 | h2 <;> [exact hnbB h1; exact hnbS h2]
    rw [hempty, Finset.sum_empty, zero_add] at hsplit_US; rw [← hsplit_US, hB_eq]

/-- Upper-bound equality characterization: $\mathrm{Nb}_F = 2^{n+1} - 2$ holds if and only if $F$
has no balanced component functions. -/
theorem imbalance_eq_upper_iff_of_isPlateaued_isAPN [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    imbalance (p := 2) BV BV F = (2 : ℝ) ^ (n + 1) - 2 ↔ balancedComponentsFinset BV F = ∅ := by
  obtain ⟨himb, hsumN⟩ :=
    nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  have hrhsR : ((2 ^ (n + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n + 1))]
    push_cast; rfl
  rw [himb, ← hrhsR]
  refine ⟨fun heqR ↦ ?_, fun hempty ↦ ?_⟩
  · have heqN : ∑ b ∈ Finset.univ.erase (0 : V) \ balancedComponentsFinset BV F,
        2 ^ (2 * componentAmplitudeExp BV BV n F b - n) = 2 ^ (n + 1) - 2 :=
      Nat.cast_injective heqR
    by_contra hne; obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h1 : 1 ≤ 2 ^ (2 * componentAmplitudeExp BV BV n F b₀ - n) := Nat.one_le_two_pow
    have := Finset.single_le_sum (f := fun b ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n))
      (fun _ _ ↦ Nat.zero_le _) hb₀
    omega
  · rw [show ∑ b ∈ balancedComponentsFinset BV F,
      2 ^ (2 * componentAmplitudeExp BV BV n F b - n) = 0 by
        rw [hempty, Finset.sum_empty], add_zero] at hsumN
    rw [hsumN]

/-- Specialization of extreme-imbalance bounds and characterizations to `VecSpace 2 n`. -/
theorem prop_apn_extreme_imbalance_vecSpace {n : ℕ} (hEven : Even n)
    {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F) :
    (((2 : ℝ) ^ (n + 1) - 2) / 3 ≤
        imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F ∧
      imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F ≤ (2 : ℝ) ^ (n + 1) - 2) ∧
    (imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F =
        ((2 : ℝ) ^ (n + 1) - 2) / 3 ↔
      (bentComponentsFinset (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F).card =
          2 * (2 ^ n - 1) / 3 ∧
        (balancedComponentsFinset (vecDotPairing 2 n) F).card = (2 ^ n - 1) / 3) ∧
    (imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F = (2 : ℝ) ^ (n + 1) - 2 ↔
      ∀ b : VecSpace 2 n, b ≠ 0 → ¬ IsBalanced (fun x ↦ vecDotPairing 2 n b (F x))) :=
  ⟨imbalance_bounds_of_isPlateaued_isAPN (vecDotPairing 2 n) vecDot_right_nondeg hEven
    (card_vecSpace 2 n) hPlat hAPN,
   imbalance_eq_lower_iff_of_isPlateaued_isAPN (vecDotPairing 2 n) vecDot_right_nondeg hEven
    (card_vecSpace 2 n) hPlat hAPN,
   (imbalance_eq_upper_iff_of_isPlateaued_isAPN (vecDotPairing 2 n) vecDot_right_nondeg
    (card_vecSpace 2 n) hPlat hAPN).trans
      (balancedComponentsFinset_eq_empty_iff (vecDotPairing 2 n) F)⟩

private lemma four_dvd_pow_sub_of_notMem_bent [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F)
    {b : V} (hb : b ≠ 0) (hnb : b ∉ bentComponentsFinset (p := 2) BV BV F) :
    4 ∣ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n) ∧
      4 ≤ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n) := by
  have hge := two_mul_componentAmplitudeExp_ge_add_two_of_notMem_bent BV hBV_right BV hEven hcard
    hPlat hb hnb
  set m := 2 * componentAmplitudeExp BV BV n F b - n
  refine ⟨⟨2 ^ (m - 2), ?_⟩, Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m)⟩
  rw [show 2 ^ m = 2 ^ (2 + (m - 2)) by congr 1; omega, pow_add]; ring

/-- Modulo-$4$ congruence $\mathrm{Nb}_F \equiv 2 \pmod{4}$ in positive even dimension. -/
theorem exists_nat_imbalance_mod_four_eq_two [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hn : 1 ≤ n) (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    ∃ M : ℕ, imbalance (p := 2) BV BV F = (M : ℝ) ∧ M % 4 = 2 := by
  obtain ⟨himb, hsumN⟩ :=
    nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  have hdisj := disjoint_bentComponentsFinset_balancedComponentsFinset BV BV F
  have hdvdS : 4 ∣ ∑ b ∈ balancedComponentsFinset BV F,
      2 ^ (2 * componentAmplitudeExp BV BV n F b - n) := Finset.dvd_sum fun b hb ↦
    (four_dvd_pow_sub_of_notMem_bent BV hBV_right hEven hcard hPlat
      ((mem_balancedComponentsFinset BV F b).mp hb).1 (Finset.disjoint_right.mp hdisj hb)).1
  obtain ⟨k, rfl⟩ := hEven
  have h8 : 8 ≤ 2 ^ (k + k + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k + k + 1)
  have hdvdP : 4 ∣ 2 ^ (k + k + 1) := ⟨2 ^ (k + k - 1), by
    rw [show 2 ^ (k + k + 1) = 2 ^ (2 + (k + k - 1)) by congr 1; omega, pow_add]; ring⟩
  obtain ⟨qS, hqS⟩ := hdvdS; obtain ⟨qP, hqP⟩ := hdvdP
  exact ⟨_, himb, by omega⟩

/-- If an even-dimension plateaued APN function has a balanced component, then
$\mathrm{Nb}_F \le 2^{n+1} - 6$. -/
theorem imbalance_le_sub_six_of_balancedComponentsFinset_nonempty [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F)
    (hBal : (balancedComponentsFinset BV F).Nonempty) :
    imbalance (p := 2) BV BV F ≤ (2 : ℝ) ^ (n + 1) - 6 := by
  obtain ⟨himb, hsumN⟩ :=
    nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  obtain ⟨b₀, hb₀⟩ := hBal
  have hb₀0 : b₀ ≠ 0 := (mem_balancedComponentsFinset BV F b₀).mp hb₀ |>.1
  have hS_ge4 : 4 ≤ ∑ b ∈ balancedComponentsFinset BV F,
      2 ^ (2 * componentAmplitudeExp BV BV n F b - n) :=
    (four_dvd_pow_sub_of_notMem_bent BV hBV_right hEven hcard hPlat hb₀0
      (Finset.disjoint_right.mp (disjoint_bentComponentsFinset_balancedComponentsFinset BV BV F)
        hb₀)).2.trans (Finset.single_le_sum
      (f := fun b ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n))
      (fun _ _ ↦ Nat.zero_le _) hb₀)
  have hcard2 : 2 ≤ 2 ^ n := hcard ▸ Finset.one_lt_card.mpr
    ⟨b₀, Finset.mem_univ _, 0, Finset.mem_univ _, hb₀0⟩
  have h8 : 8 ≤ 2 ^ (n + 1) := by
    obtain ⟨k, rfl⟩ := hEven
    have hk1 : 1 ≤ k := by by_contra hk0; rw [show k = 0 by omega] at hcard2; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k + k + 1)
  have hcast : ((2 ^ (n + 1) - 6 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 6 := by
    rw [Nat.cast_sub (by omega)]; push_cast; norm_num
  exact himb ▸ hcast ▸ Nat.cast_le.mpr (by omega)

/-- Mod-$4$ imbalance congruence and balanced-component upper bound on `VecSpace 2 n`. -/
theorem lem_balanced_vecSpace {n : ℕ} (hn : 1 ≤ n) (hEven : Even n)
    {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F) :
    (∃ M : ℕ, imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F = (M : ℝ) ∧
        M % 4 = 2) ∧
      ((∃ b : VecSpace 2 n, b ≠ 0 ∧ IsBalanced (fun x ↦ vecDotPairing 2 n b (F x))) →
        imbalance (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F ≤ (2 : ℝ) ^ (n + 1) - 6) :=
  ⟨exists_nat_imbalance_mod_four_eq_two (vecDotPairing 2 n) vecDot_right_nondeg hn hEven
    (card_vecSpace 2 n) hPlat hAPN,
   fun ⟨b, hb0, hbal⟩ ↦ imbalance_le_sub_six_of_balancedComponentsFinset_nonempty
    (vecDotPairing 2 n) vecDot_right_nondeg hEven (card_vecSpace 2 n) hPlat hAPN
    ⟨b, (mem_balancedComponentsFinset (vecDotPairing 2 n) F b).mpr ⟨hb0, hbal⟩⟩⟩

/-- Congruence $|\mathcal{B}(F)| \equiv 2 \pmod{4}$ for plateaued APN functions in even dim. -/
theorem card_bentComponentsFinset_mod_four_eq_two [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hn : 1 ≤ n) (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    (bentComponentsFinset (p := 2) BV BV F).card % 4 = 2 := by
  obtain ⟨himb, _⟩ := nat_imbalance_decomposition_of_isPlateaued_isAPN BV hBV_right hcard hPlat hAPN
  obtain ⟨M, hM, hM4⟩ :=
    exists_nat_imbalance_mod_four_eq_two BV hBV_right hn hEven hcard hPlat hAPN
  obtain ⟨_, hsplit⟩ := bent_subset_and_sum_pow_sub BV hBV_right hEven hcard hPlat
  set U := Finset.univ.erase (0 : V); set S := balancedComponentsFinset BV F
  set B := bentComponentsFinset (p := 2) BV BV F
  set g := fun b : V ↦ 2 ^ (2 * componentAmplitudeExp BV BV n F b - n)
  change imbalance (p := 2) BV BV F = ((∑ b ∈ U \ S, g b : ℕ) : ℝ) at himb
  change (∑ b ∈ (U \ S) \ B, g b) + B.card = ∑ b ∈ U \ S, g b at hsplit
  have hM_eq : M = ∑ b ∈ U \ S, g b := Nat.cast_injective (hM.symm.trans himb)
  have hdvd_rem : 4 ∣ ∑ b ∈ (U \ S) \ B, g b := Finset.dvd_sum fun b hb ↦ by
    obtain ⟨hbUS, hnbB⟩ := Finset.mem_sdiff.mp hb
    exact (four_dvd_pow_sub_of_notMem_bent BV hBV_right hEven hcard hPlat
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbUS).1).1 hnbB).1
  obtain ⟨q, hq⟩ := hdvd_rem; omega

/-- Specialization of `card_bentComponentsFinset_mod_four_eq_two` to `VecSpace 2 n`. -/
theorem prop_bentComponents_mod_four_vecSpace {n : ℕ} (hn : 1 ≤ n) (hEven : Even n)
    {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F) :
    (bentComponentsFinset (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F).card % 4 = 2 :=
  card_bentComponentsFinset_mod_four_eq_two (vecDotPairing 2 n) vecDot_right_nondeg hn hEven
    (card_vecSpace 2 n) hPlat hAPN

end ExtremeImbalanceAndCongruences

/-! ### Minimal-Image APN Value Distributions and Plateaued Exclusion Theorems -/

section MinimalImageAPN

/-- For even $n$, $3$ divides $2^n + 2$. -/
theorem three_dvd_two_pow_add_two_of_even {n : ℕ} (hEven : Even n) : 3 ∣ 2 ^ n + 2 := by
  obtain ⟨q, hq⟩ := three_dvd_two_pow_sub_one_of_even hEven
  have := Nat.one_le_two_pow (n := n); exact ⟨q + 1, by omega⟩

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
      2 * ((s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
    simp_rw [show ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (f x : ℤ) ^ 2 - 2 * ((f x : ℤ) * (f y : ℤ)) + (f y : ℤ) ^ 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hid] at hnn
  exact_mod_cast (show (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 by linarith)

/-- Lower bound $|\mathrm{im}(F)| \ge (2^n + 2) / 3$ on the image size of an APN function in even
dimension. -/
theorem card_imageFinset_ge_of_isAPN
    {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n) {F : V → V} (hAPN : IsAPN F) :
    (2 ^ n + 2) / 3 ≤ (imageFinset F).card := by
  obtain ⟨q, hq⟩ := three_dvd_two_pow_add_two_of_even hEven
  rw [show (2 ^ n + 2) / 3 = q by omega]
  have hq1 : 1 ≤ q := by have := Nat.one_le_two_pow (n := n); omega
  have hcs := sq_sum_le_card_mul_sum_sq (imageFinset F) (preimageCard F)
  rw [sum_imageFinset_preimageCard F, hcard, sum_imageFinset_sq_preimageCard F] at hcs
  have hcomb := hcs.trans (Nat.mul_le_mul_left _ (sum_sq_preimageCard_le_of_isAPN hcard hAPN))
  by_contra! hlt
  have hmul_le := Nat.mul_le_mul_right (3 * 2 ^ n - 2) (show (imageFinset F).card ≤ q - 1 by omega)
  have h2n_eq : 2 ^ n = 3 * q - 2 := by omega
  zify [hq1, (by omega : 2 ≤ 3 * q), (by omega : 2 ≤ 3 * 2 ^ n)] at hcomb hmul_le h2n_eq; nlinarith

/-- Classification of the three possible value distributions of an even-dimension APN function
achieving the minimum image size $(2^n + 2) / 3$. -/
theorem valueDistMultiset_of_isAPN_card_imageFinset_eq
    {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 1 ≤ n) (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hAPN : IsAPN F) (him : (imageFinset F).card = (2 ^ n + 2) / 3) :
    valueDistMultiset F = 1 ::ₘ Multiset.replicate ((2 ^ n - 1) / 3) 3 ∨
      valueDistMultiset F = 2 ::ₘ 2 ::ₘ Multiset.replicate ((2 ^ n - 4) / 3) 3 ∨
      (4 ≤ n ∧
        valueDistMultiset F = 2 ::ₘ 2 ::ₘ 2 ::ₘ 4 ::ₘ Multiset.replicate ((2 ^ n - 10) / 3) 3) := by
  set I := imageFinset F
  obtain ⟨k, hk⟩ := three_dvd_two_pow_add_two_of_even hEven
  have hk2 : 2 ≤ k := by
    have : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by obtain ⟨r, rfl⟩ := hEven; omega : 2 ≤ n)
    omega
  have hI_card : I.card = k := him.trans (by omega)
  let Y : V → ℤ := fun β ↦ (preimageCard F β : ℤ) - 3
  have hsum_X : (∑ β ∈ I, preimageCard F β) = 3 * k - 2 := by
    have hs := sum_imageFinset_preimageCard F; rw [hcard] at hs
    change (∑ β ∈ I, preimageCard F β) = _ at hs; omega
  have hsum_X2 : (∑ β ∈ I, preimageCard F β ^ 2) ≤ 9 * k - 8 := by
    have hle := sum_sq_preimageCard_le_of_isAPN hcard hAPN
    rw [← sum_imageFinset_sq_preimageCard F] at hle
    change (∑ β ∈ I, preimageCard F β ^ 2) ≤ 3 * 2 ^ n - 2 at hle; omega
  have hZX : (∑ β ∈ I, (preimageCard F β : ℤ)) = 3 * (k : ℤ) - 2 := by
    rw [← Nat.cast_sum, hsum_X]; omega
  have hsum_Y : (∑ β ∈ I, Y β) = -2 := by
    dsimp [Y]; rw [Finset.sum_sub_distrib, Finset.sum_const, hI_card, nsmul_eq_mul]; linarith
  have hsum_Y2 : (∑ β ∈ I, Y β ^ 2) ≤ 4 := by
    simp_rw [show ∀ β : V, Y β ^ 2 = (preimageCard F β : ℤ) ^ 2 - 6 * (preimageCard F β : ℤ) + 9
        from fun _ ↦ by dsimp [Y]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hI_card, nsmul_eq_mul]
    have hZX2 : (∑ β ∈ I, (preimageCard F β : ℤ) ^ 2) ≤ 9 * (k : ℤ) - 8 := by
      rw [show (∑ β ∈ I, (preimageCard F β : ℤ) ^ 2) = ((∑ β ∈ I, preimageCard F β ^ 2 : ℕ) : ℤ)
        by push_cast; rfl]; omega
    linarith
  have hrange : ∀ β ∈ I, preimageCard F β ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := fun β hβ ↦ by
    have hpos : 1 ≤ preimageCard F β := (mem_imageFinset_iff_preimageCard_pos F β).mp hβ
    have hY2 : Y β ^ 2 ≤ 4 := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hβ).trans hsum_Y2
    have : preimageCard F β ≤ 5 := by dsimp [Y] at hY2; nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  let c : ℕ → ℕ := fun m ↦ (I.filter (fun β ↦ preimageCard F β = m)).card
  have hmaps : Set.MapsTo (preimageCard F) (↑I) (↑({1, 2, 3, 4, 5} : Finset ℕ)) := hrange
  set c1 := c 1; set c2 := c 2; set c3 := c 3; set c4 := c 4; set c5 := c 5
  have hc_sum : c1 + c2 + c3 + c4 + c5 = k := by
    have hcard_f := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [hI_card] at hcard_f; simpa [c, c1, c2, c3, c4, c5, add_assoc] using hcard_f
  have hfib_sum : ∀ g : ℕ → ℤ, (∑ β ∈ I, g (preimageCard F β)) =
      (c1 : ℤ) * g 1 + ((c2 : ℤ) * g 2 + ((c3 : ℤ) * g 3 + ((c4 : ℤ) * g 4 + (c5 : ℤ) * g 5))) :=
    fun g ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun β ↦ g (preimageCard F β))]
      have hterm : ∀ m : ℕ, (∑ β ∈ I with preimageCard F β = m, g (preimageCard F β)) =
          (c m : ℤ) * g m := fun m ↦ by
        rw [Finset.sum_congr rfl fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [hterm]; rfl
  have hc_Y : c4 + 2 * c5 + 2 = 2 * c1 + c2 := by
    have h1 := hfib_sum (fun m ↦ (m : ℤ) - 3)
    change (∑ β ∈ I, Y β) = _ at h1; rw [hsum_Y] at h1; omega
  have hc_Y2 : 4 * c1 + c2 + c4 + 4 * c5 ≤ 4 := by
    have h2 := hfib_sum (fun m ↦ ((m : ℤ) - 3) ^ 2)
    change (∑ β ∈ I, Y β ^ 2) = _ at h2
    have h4Z : (∑ β ∈ I, Y β ^ 2) ≤ 4 := hsum_Y2; rw [h2] at h4Z; norm_num at h4Z; omega
  have hcount : ∀ m : ℕ, (valueDistMultiset F).count m = c m := fun m ↦ by
    rw [valueDistMultiset_def, Multiset.count_map]
    change (Multiset.filter (fun β ↦ m = preimageCard F β) I.val).card =
      (I.filter (fun β ↦ preimageCard F β = m)).card
    rw [Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  have hvd_eq : valueDistMultiset F = Multiset.replicate c1 1 + Multiset.replicate c2 2 +
      Multiset.replicate c4 4 + Multiset.replicate c5 5 + Multiset.replicate c3 3 := by
    rw [Multiset.ext]; intro m; simp only [hcount m, Multiset.count_add, Multiset.count_replicate]
    by_cases hm5 : m ∈ ({1, 2, 3, 4, 5} : Finset ℕ)
    · rcases (by simpa using hm5 : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
        rfl | rfl | rfl | rfl | rfl <;> simp [c1, c2, c3, c4, c5]
    · have hc0 : c m = 0 := by
        dsimp [c]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun β hβ heq ↦ hm5 (heq ▸ hrange β hβ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm5
      rcases hm5 with ⟨h1, h2, h3, h4, h5⟩
      simp [hc0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
  have hcases :
      (c1 = 1 ∧ c2 = 0 ∧ c3 = k - 1 ∧ c4 = 0 ∧ c5 = 0) ∨
      (c1 = 0 ∧ c2 = 2 ∧ c3 = k - 2 ∧ c4 = 0 ∧ c5 = 0) ∨
      (4 ≤ k ∧ c1 = 0 ∧ c2 = 3 ∧ c3 = k - 4 ∧ c4 = 1 ∧ c5 = 0) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : c1 ≤ 1) with hc1 | hc1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : c5 ≤ 1) with hc5 | hc5 <;> omega
  rcases hcases with ⟨hc1, hc2, hc3, hc4, hc5⟩ | ⟨hc1, hc2, hc3, hc4, hc5⟩ |
      ⟨hk4, hc1, hc2, hc3, hc4, hc5⟩
  · left
    have hdiv1 : k - 1 = (2 ^ n - 1) / 3 := by
      rw [show 2 ^ n - 1 = 3 * (k - 1) by omega, Nat.mul_div_cancel_left _ (by decide)]
    rw [hvd_eq, hc1, hc2, hc3, hc4, hc5, hdiv1]; rfl
  · right; left
    have hdiv2 : k - 2 = (2 ^ n - 4) / 3 := by
      rw [show 2 ^ n - 4 = 3 * (k - 2) by omega, Nat.mul_div_cancel_left _ (by decide)]
    rw [hvd_eq, hc1, hc2, hc3, hc4, hc5, hdiv2]; rfl
  · right; right
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      have h8 : 2 ^ n ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 3)
      have h3k : 3 * k = 2 ^ n + 2 := hk.symm; omega
    have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn4
    have hdiv4 : k - 4 = (2 ^ n - 10) / 3 := by
      rw [show 2 ^ n - 10 = 3 * (k - 4) by omega, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨hn4, by rw [hvd_eq, hc1, hc2, hc3, hc4, hc5, hdiv4]; rfl⟩

/-- Specialization of the minimal-image bound and classification to `VecSpace 2 n`. -/
theorem thm_kkk_vecSpace {n : ℕ} (hn : 1 ≤ n) (hEven : Even n)
    {F : VecSpace 2 n → VecSpace 2 n} (hAPN : IsAPN F) :
    (2 ^ n + 2) / 3 ≤ (imageFinset F).card ∧
      ((imageFinset F).card = (2 ^ n + 2) / 3 →
        valueDistMultiset F = 1 ::ₘ Multiset.replicate ((2 ^ n - 1) / 3) 3 ∨
        valueDistMultiset F = 2 ::ₘ 2 ::ₘ Multiset.replicate ((2 ^ n - 4) / 3) 3 ∨
        (4 ≤ n ∧
          valueDistMultiset F =
            2 ::ₘ 2 ::ₘ 2 ::ₘ 4 ::ₘ Multiset.replicate ((2 ^ n - 10) / 3) 3)) :=
  ⟨card_imageFinset_ge_of_isAPN hEven (card_vecSpace 2 n) hAPN,
   valueDistMultiset_of_isAPN_card_imageFinset_eq hn hEven (card_vecSpace 2 n) hAPN⟩

/-- No plateaued APN function in positive even dimension realizes $\{2, 2, 3, \dots, 3\}$. -/
theorem valueDistMultiset_ne_second_of_isPlateaued_isAPN
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hn : 1 ≤ n) (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F) :
    valueDistMultiset F ≠ 2 ::ₘ 2 ::ₘ Multiset.replicate ((2 ^ n - 4) / 3) 3 := by
  intro hval
  have hsq_val := sum_sq_valueDistMultiset F
  rw [hval, sum_imageFinset_sq_preimageCard F] at hsq_val
  simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons, Multiset.sum_replicate,
    smul_eq_mul] at hsq_val
  obtain ⟨k, rfl⟩ := hEven
  have h4le : 4 ≤ 2 ^ (k + k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + k)
  obtain ⟨q, hq⟩ := three_dvd_two_pow_sub_one_of_even (⟨k, rfl⟩ : Even (k + k))
  have hdiv : (2 ^ (k + k) - 4) / 3 = q - 1 := by
    rw [show 2 ^ (k + k) - 4 = 3 * (q - 1) by omega, Nat.mul_div_cancel_left _ (by decide)]
  have hsq_sum : (∑ β : V, preimageCard F β ^ 2) = 3 * 2 ^ (k + k) - 4 := by
    rw [← hsq_val, hdiv]; norm_num; omega
  obtain ⟨M, hM, hM4⟩ :=
    exists_nat_imbalance_mod_four_eq_two BV hBV_right hn ⟨k, rfl⟩ hcard hPlat hAPN
  have hprop := sum_sq_preimageCard_eq_add_imbalance (p := 2) BV BV hBV_right F
  rw [show (Fintype.card V : ℝ) = (2 : ℝ) ^ (k + k) by rw [hcard, Nat.cast_pow, Nat.cast_ofNat], sq,
    mul_div_cancel_right₀ _ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + k)).ne', hM, hsq_sum] at hprop
  have hM_nat : 3 * 2 ^ (k + k) - 4 = 2 ^ (k + k) + M := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; exact hprop
  have hdvd4 : 4 ∣ 2 ^ (k + k) := ⟨2 ^ (k + k - 2), by
    rw [show 2 ^ (k + k) = 2 ^ (2 + (k + k - 2)) by congr 1; omega, pow_add]; ring⟩
  obtain ⟨r, hr⟩ := hdvd4; omega

/-- Specialization of `valueDistMultiset_ne_second_of_isPlateaued_isAPN` to `VecSpace 2 n`. -/
theorem thm_second_valueDist_impossible_vecSpace {n : ℕ} (hn : 1 ≤ n) (hEven : Even n)
    {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F) :
    valueDistMultiset F ≠ 2 ::ₘ 2 ::ₘ Multiset.replicate ((2 ^ n - 4) / 3) 3 :=
  valueDistMultiset_ne_second_of_isPlateaued_isAPN (vecDotPairing 2 n) vecDot_right_nondeg
    hn hEven (card_vecSpace 2 n) hPlat hAPN

/-- An even-dimension plateaued APN function with image size $(2^n + 2) / 3$ has no balanced
components. -/
theorem balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F)
    (him : (imageFinset F).card = (2 ^ n + 2) / 3) :
    balancedComponentsFinset BV F = ∅ := by
  by_contra hne
  have himb_le := imbalance_le_sub_six_of_balancedComponentsFinset_nonempty BV hBV_right hEven hcard
    hPlat hAPN (Finset.nonempty_iff_ne_empty.mpr hne)
  have him_ge := card_imageFinset_ge_div_imbalance (p := 2) BV BV hBV_right F
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show (Fintype.card V : ℝ) = (2 : ℝ) ^ n by rw [hcard, Nat.cast_pow, Nat.cast_ofNat], sq,
    mul_div_cancel_right₀ _ h2pos.ne'] at him_ge
  have hmul_im :=
    (div_le_iff₀ (add_pos_of_pos_of_nonneg h2pos (imbalance_nonneg BV BV F))).mp him_ge
  obtain ⟨q, hq⟩ := three_dvd_two_pow_add_two_of_even hEven
  have him_R : ((imageFinset F).card : ℝ) = ((2 : ℝ) ^ n + 2) / 3 := by
    have hN : ((2 ^ n + 2 : ℕ) : ℝ) = ((3 * q : ℕ) : ℝ) := by rw [hq]
    rw [show (imageFinset F).card = q by omega]; push_cast at hN ⊢; linarith
  rw [him_R] at hmul_im
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ n + imbalance (p := 2) BV BV F ≤
    3 * (2 : ℝ) ^ n - 6 by linarith) (show (0 : ℝ) ≤ ((2 : ℝ) ^ n + 2) / 3 by linarith)]

/-- Pointwise form of `balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image`. -/
theorem not_isBalanced_component_of_isPlateaued_isAPN_min_image
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hEven : Even n) (hcard : Fintype.card V = 2 ^ n)
    {F : V → V} (hPlat : IsPlateaued (p := 2) BV BV F) (hAPN : IsAPN F)
    (him : (imageFinset F).card = (2 ^ n + 2) / 3)
    {b : V} (hb : b ≠ 0) : ¬ IsBalanced (fun x ↦ BV b (F x)) :=
  (balancedComponentsFinset_eq_empty_iff BV F).mp
    (balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image BV hBV_right hEven hcard
      hPlat hAPN him) b hb

/-- Specialization of `balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image` to
`VecSpace 2 n`. -/
theorem thm_nobalanced_vecSpace {n : ℕ} (hEven : Even n) {F : VecSpace 2 n → VecSpace 2 n}
    (hPlat : IsPlateaued (p := 2) (vecDotPairing 2 n) (vecDotPairing 2 n) F) (hAPN : IsAPN F)
    (him : (imageFinset F).card = (2 ^ n + 2) / 3) :
    balancedComponentsFinset (vecDotPairing 2 n) F = ∅ ∧
      ∀ b : VecSpace 2 n, b ≠ 0 → ¬ IsBalanced (fun x ↦ vecDotPairing 2 n b (F x)) := by
  have hempty := balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image
    (vecDotPairing 2 n) vecDot_right_nondeg hEven (card_vecSpace 2 n) hPlat hAPN him
  exact ⟨hempty, (balancedComponentsFinset_eq_empty_iff (vecDotPairing 2 n) F).mp hempty⟩

end MinimalImageAPN

/-! ### Extremal APN Witnesses -/

section QuadraticAndWitnesses

private lemma zmod_two_smul_cases {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (r : ZMod 2) (x : M) : r = 0 ∧ r • x = 0 ∨ r = 1 ∧ r • x = x := by
  rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl
  · exact Or.inl ⟨rfl, zero_smul _ x⟩
  · exact Or.inr ⟨rfl, one_smul _ x⟩

/-- Extremal lower-imbalance plateaued APN witness on $\mathbb{F}_2^2$:
$F(x_0, x_1) = (x_0 x_1, x_0)$. -/
def apnLowerWitnessF (x : VecSpace 2 2) : VecSpace 2 2 := ![x 0 * x 1, x 0]

lemma apnLowerWitnessF_apply (x : VecSpace 2 2) :
    apnLowerWitnessF x = ![x 0 * x 1, x 0] := by rfl

/-- `apnLowerWitnessF` is quadratic, plateaued, APN, has $\mathrm{Nb}_F = 2$, $2$ bent
components, and $1$ balanced component. -/
theorem apnLowerWitnessF_properties :
    IsQuadratic 2 apnLowerWitnessF ∧
      IsPlateaued (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) apnLowerWitnessF ∧
      IsAPN apnLowerWitnessF ∧
      imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) apnLowerWitnessF = 2 ∧
      (bentComponentsFinset (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2)
        apnLowerWitnessF).card = 2 ∧
      (balancedComponentsFinset (vecDotPairing 2 2) apnLowerWitnessF).card = 1 := by
  have hchar : ∀ z : ZMod 2, -z = z := by decide
  have h2z : (2 : ZMod 2) = 0 := rfl
  have hdiff : ∀ x a : VecSpace 2 2,
      apnLowerWitnessF (x + a) - apnLowerWitnessF x =
        ![x 0 * a 1 + a 0 * x 1 + a 0 * a 1, a 0] := fun x a ↦ by
    ext i; fin_cases i
    · change (x 0 + a 0) * (x 1 + a 1) - x 0 * x 1 = x 0 * a 1 + a 0 * x 1 + a 0 * a 1
      rw [sub_eq_add_neg, hchar]; linear_combination (x 0 * x 1) * h2z
    · change (x 0 + a 0) - x 0 = a 0; ring
  have hQuad : IsQuadratic 2 apnLowerWitnessF := by
    rw [isQuadratic_iff]; intro a
    refine (isAffine_iff 2 _).mpr ⟨
      { toFun := fun x ↦ ![x 0 * a 1 + a 0 * x 1, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> [(simp; ring); simp]
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> [(simp; ring); simp] },
      ![a 0 * a 1, a 0], fun x ↦ by rw [hdiff x a]; ext i; fin_cases i <;> simp [add_assoc]⟩
  have hPlat := hQuad.isPlateaued (vecDotPairing 2 2) (vecDotPairing 2 2)
  have huniv : (Finset.univ : Finset (VecSpace 2 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, card_vecSpace 2 2]; decide)).symm
  have herase : Finset.univ.erase (0 : VecSpace 2 2) = {![0, 1], ![1, 0], ![1, 1]} := by
    rw [huniv]; decide
  have hAPN : IsAPN apnLowerWitnessF := by
    rw [isAPN_iff]; intro a ha b
    have ha_m : a ∈ ({![0, 1], ![1, 0], ![1, 1]} : Finset (VecSpace 2 2)) :=
      herase ▸ Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have hb_m : b ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (VecSpace 2 2)) :=
      huniv ▸ Finset.mem_univ b
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_m hb_m
    rcases ha_m with rfl | rfl | rfl <;> rcases hb_m with rfl | rfl | rfl | rfl <;>
      (rw [diffCount_def, huniv]; decide)
  have himb : imbalance (p := 2) (vecDotPairing 2 2) (vecDotPairing 2 2) apnLowerWitnessF = 2 := by
    have hcoll := card_collisions_eq_add_imbalance (p := 2) (vecDotPairing 2 2)
      (vecDotPairing 2 2) vecDot_right_nondeg apnLowerWitnessF
    rw [card_collisions_eq_card_add_sum_diffCount_zero, card_vecSpace 2 2, herase,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show diffCount apnLowerWitnessF ![0, 1] 0 = 2 by rw [diffCount_def, huniv]; decide,
      show diffCount apnLowerWitnessF ![1, 0] 0 = 0 by rw [diffCount_def, huniv]; decide,
      show diffCount apnLowerWitnessF ![1, 1] 0 = 0 by rw [diffCount_def, huniv]; decide] at hcoll
    norm_num at hcoll ⊢; linarith
  have hext := (prop_apn_extreme_imbalance_vecSpace (n := 2) ⟨1, rfl⟩ hPlat hAPN).2.1.mp
    (by rw [himb]; norm_num)
  exact ⟨hQuad, hPlat, hAPN, himb, hext.1, hext.2⟩

/-- On any finite field $E$ of characteristic $2$ and positive even $\mathbb{F}_2$-dimension $n$,
$x \mapsto x^3$ is quadratic, plateaued, APN, and $3$-to-$1$, with minimum image size, first value
distribution, maximum APN imbalance $2^{n+1} - 2$, and no balanced components. -/
theorem cubeAPN_even_dim_properties (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : 1 ≤ n) (hEven : Even n) (hcard : Fintype.card E = 2 ^ n) :
    let F : E → E := fun x ↦ x ^ 3
    IsQuadratic 2 F ∧ IsPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 E) F ∧
      IsAPN F ∧ IsDToOne 3 F ∧ (imageFinset F).card = (2 ^ n + 2) / 3 ∧
      valueDistMultiset F = 1 ::ₘ Multiset.replicate ((2 ^ n - 1) / 3) 3 ∧
      imbalance (p := 2) (tracePairing 2 E) (tracePairing 2 E) F = (2 : ℝ) ^ (n + 1) - 2 ∧
      balancedComponentsFinset (tracePairing 2 E) F = ∅ := by
  intro F
  have hright : ∀ y : E, (∀ a : E, tracePairing 2 E a y = 0) → y = 0 :=
    fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 E h
  have htwo : (2 : E) = 0 := by
    have h := map_natCast (algebraMap (ZMod 2) E) 2
    rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero] at h; exact h.symm
  have hdiff : ∀ x a : E, F (x + a) - F x = a * x ^ 2 + a ^ 2 * x + a ^ 3 := fun x a ↦ by
    dsimp [F]; linear_combination (a * x ^ 2 + a ^ 2 * x) * htwo
  have hQuad : IsQuadratic 2 F := by
    rw [isQuadratic_iff]; intro a
    refine (isAffine_iff 2 _).mpr ⟨
      { toFun := fun x ↦ a * x ^ 2 + a ^ 2 * x
        map_add' := fun x y ↦ by
          rw [show (x + y) ^ 2 = x ^ 2 + y ^ 2 by linear_combination (x * y) * htwo]; ring
        map_smul' := fun r x ↦ by
          rcases zmod_two_smul_cases r x with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ <;> [simp [h0]; simp [h1]] },
      a ^ 3, fun x ↦ hdiff x a⟩
  have hPlat := hQuad.isPlateaued (tracePairing 2 E) (tracePairing 2 E)
  have hAPN : IsAPN F := by
    rw [isAPN_iff]; intro a ha b
    let P : Polynomial E := Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C (a ^ 2) * Polynomial.X ^ 1 + Polynomial.C (a ^ 3 - b)
    have hP_deg : P.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
        ((Polynomial.natDegree_C_mul_X_pow_le (a ^ 2) 1).trans (by decide)))) (by simp))
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hc2 : P.coeff 2 = a := by
        dsimp only [P]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]; norm_num
      rw [h0, Polynomial.coeff_zero] at hc2; exact ha hc2.symm
    have hsub : Finset.univ.filter (fun x : E ↦ F (x + a) - F x = b) ⊆ P.roots.toFinset :=
      fun x hx ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_one]
        linear_combination (hdiff x a).symm.trans (Finset.mem_filter.mp hx).2
    rw [diffCount_def]
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans hP_deg))
  have hdvd3 := three_dvd_two_pow_sub_one_of_even hEven
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3
    (show 3 ∣ Fintype.card Eˣ by rw [Fintype.card_units, hcard]; exact hdvd3)
  let u : E := ω
  have hu_cube : u ^ 3 = 1 := by
    have hω3 : ω ^ 3 = 1 := hω ▸ pow_orderOf_eq_one ω
    dsimp [u]; rw [← Units.val_pow_eq_pow_val, hω3, Units.val_one]
  have hu_ne1 : u ≠ 1 := fun h ↦ by
    have h1 : ω = 1 := Units.ext h; rw [h1, orderOf_one] at hω; omega
  have hu2_ne1 : u ^ 2 ≠ 1 := fun h ↦ by
    have h1 : ω ^ 2 = 1 := Units.ext (by simpa [u, Units.val_pow_eq_pow_val] using h)
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h1; rw [hω] at hd; omega
  have hu_ne_u2 : u ≠ u ^ 2 := fun h ↦
    hu_ne1 (mul_left_cancel₀ ω.ne_zero (by rw [mul_one, ← sq]; exact h)).symm
  have hpre0 : preimageCard F 0 = 1 := by
    rw [preimageCard_def, show preimageFinset F 0 = {0} from by ext x; simp [mem_preimageFinset, F],
      Finset.card_singleton]
  have hpre_ne : ∀ β : E, β ≠ 0 → preimageCard F β = 0 ∨ preimageCard F β = 3 := fun β hβ ↦ by
    by_cases him : β ∈ imageFinset F
    · right; obtain ⟨x₀, hx₀_eq⟩ := (mem_imageFinset F β).mp him
      have hx₀ : x₀ ≠ 0 := fun h0 ↦ hβ (by simpa [F, h0] using hx₀_eq.symm)
      have hge3 : 3 ≤ preimageCard F β := by
        have hsub : ({x₀, x₀ * u, x₀ * u ^ 2} : Finset E) ⊆ preimageFinset F β := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_preimageFinset]
          rcases hz with rfl | rfl | rfl
          · exact hx₀_eq
          · dsimp [F]; rw [mul_pow, hu_cube, mul_one]; exact hx₀_eq
          · dsimp [F]; rw [mul_pow, show (u ^ 2) ^ 3 = (u ^ 3) ^ 2 by ring, hu_cube, one_pow,
              mul_one]; exact hx₀_eq
        have h12 : x₀ ≠ x₀ * u := fun h ↦ hu_ne1 (mul_left_cancel₀ hx₀ (by simpa using h.symm))
        have h13 : x₀ ≠ x₀ * u ^ 2 := fun h ↦ hu2_ne1 (mul_left_cancel₀ hx₀ (by simpa using h.symm))
        have h23 : x₀ * u ≠ x₀ * u ^ 2 := fun h ↦ hu_ne_u2 (mul_left_cancel₀ hx₀ h)
        have hcard3 : ({x₀, x₀ * u, x₀ * u ^ 2} : Finset E).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
        rw [preimageCard_def, ← hcard3]; exact Finset.card_le_card hsub
      have hle3 : preimageCard F β ≤ 3 := by
        let Q : Polynomial E := Polynomial.X ^ 3 - Polynomial.C β
        have hQ_ne : Q ≠ 0 := fun h0 ↦ by
          have hc3 : Q.coeff 3 = 1 := by simp [Q]
          rw [h0, Polynomial.coeff_zero] at hc3; exact zero_ne_one hc3
        have hsub : preimageFinset F β ⊆ Q.roots.toFinset := fun x hx ↦ by
          rw [mem_preimageFinset] at hx; rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
          simp [Q, Polynomial.IsRoot.def, ← hx, F]
        rw [preimageCard_def]
        exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' Q).trans
            ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))))
      omega
    · exact Or.inl (preimageCard_eq_zero_of_notMem_imageFinset him)
  have hDToOne : IsDToOne 3 F := by
    rw [isDToOne_def, hcard]; refine ⟨hdvd3, 0, ⟨hpre0, hpre_ne⟩, fun β hβ ↦ ?_⟩
    by_contra hne0; rcases hpre_ne β hne0 with h0 | h3 <;> omega
  have him_card : (imageFinset F).card = (2 ^ n + 2) / 3 := by
    have hmul := card_imageFinset_sub_one_mul_of_isDToOne hDToOne; rw [hcard] at hmul
    have him_pos : 1 ≤ (imageFinset F).card :=
      Finset.card_pos.mpr ⟨0, (mem_imageFinset F 0).mpr ⟨0, by simp [F]⟩⟩
    obtain ⟨q, hq⟩ := hdvd3; have := Nat.one_le_two_pow (n := n); omega
  have hval : valueDistMultiset F = 1 ::ₘ Multiset.replicate ((2 ^ n - 1) / 3) 3 := by
    have h1mem : 1 ∈ valueDistMultiset F :=
      (mem_valueDistMultiset F 1).mpr ⟨0, (mem_imageFinset F 0).mpr ⟨0, by simp [F]⟩, hpre0⟩
    rcases valueDistMultiset_of_isAPN_card_imageFinset_eq hn hEven hcard hAPN him_card with
        h1 | h2 | ⟨_, h3⟩
    · exact h1
    · rw [h2] at h1mem; simp [Multiset.mem_replicate] at h1mem
    · rw [h3] at h1mem; simp [Multiset.mem_replicate] at h1mem
  have hno_bal := balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image
    (tracePairing 2 E) hright hEven hcard hPlat hAPN him_card
  exact ⟨hQuad, hPlat, hAPN, hDToOne, him_card, hval,
    (imbalance_eq_upper_iff_of_isPlateaued_isAPN (tracePairing 2 E) hright hcard hPlat hAPN).mpr
      hno_bal, hno_bal⟩

/-- Concrete $n = 4$ witness on `GaloisField 2 4`: $x \mapsto x^3$ is plateaued, APN, and
$3$-to-$1$, with image size $6 = (2^4 + 2) / 3$, value distribution $\{1, 3, 3, 3, 3, 3\}$,
extremal upper imbalance $30 = 2^5 - 2$, zero balanced components, and $|\mathcal{B}(F)| \ge 10$
satisfying $|\mathcal{B}(F)| \equiv 2 \pmod{4}$. -/
theorem galoisField_two_four_cubeAPN_witness :
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
    let F : GaloisField 2 4 → GaloisField 2 4 := fun x ↦ x ^ 3
    IsPlateaued (p := 2) (tracePairing 2 (GaloisField 2 4))
        (tracePairing 2 (GaloisField 2 4)) F ∧
      IsAPN F ∧ IsDToOne 3 F ∧ (imageFinset F).card = 6 ∧
      valueDistMultiset F = 1 ::ₘ Multiset.replicate 5 3 ∧
      imbalance (p := 2) (tracePairing 2 (GaloisField 2 4))
        (tracePairing 2 (GaloisField 2 4)) F = 30 ∧
      balancedComponentsFinset (tracePairing 2 (GaloisField 2 4)) F = ∅ ∧
      10 ≤ (bentComponentsFinset (p := 2) (tracePairing 2 (GaloisField 2 4))
        (tracePairing 2 (GaloisField 2 4)) F).card ∧
      (bentComponentsFinset (p := 2) (tracePairing 2 (GaloisField 2 4))
        (tracePairing 2 (GaloisField 2 4)) F).card % 4 = 2 := by
  classical
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  intro F
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 4 (by decide))
  have hright : ∀ y : GaloisField 2 4,
      (∀ a : GaloisField 2 4, tracePairing 2 (GaloisField 2 4) a y = 0) → y = 0 :=
    fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 (GaloisField 2 4) h
  obtain ⟨_, hPlat, hAPN, hDToOne, him_card, hval, himb, hno_bal⟩ :=
    cubeAPN_even_dim_properties (GaloisField 2 4) (by decide) ⟨2, rfl⟩ hcard
  exact ⟨hPlat, hAPN, hDToOne, by simpa using him_card, by simpa using hval,
    by norm_num at himb; exact himb, hno_bal,
    by simpa using (card_bentComponentsFinset_ge_of_isAPN (tracePairing 2 (GaloisField 2 4))
      hright ⟨2, rfl⟩ hcard hPlat hAPN).2,
    card_bentComponentsFinset_mod_four_eq_two (tracePairing 2 (GaloisField 2 4)) hright
      (by decide) ⟨2, rfl⟩ hcard hPlat hAPN⟩

end QuadraticAndWitnesses

end Papers.arxiv_2410_00611
