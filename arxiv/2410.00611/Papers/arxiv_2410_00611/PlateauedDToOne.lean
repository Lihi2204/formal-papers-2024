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
public import Papers.arxiv_2410_00611.CyclotomicWalsh

import Mathlib.Algebra.Polynomial.Roots
import PaperLib.FieldTheory.Finite.PowerWaring
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Plateaued $d$-to-$1$ Functions, Monomials, and Differential Uniformity

Classification of plateaued $d$-to-$1$ mappings ($d > 2$ and $d = 2$), monomial plateauedness
constraints, Walsh fourth-moment bounds and two-valuedness characterizations for differential
uniformity of $(p^t + 1)$-to-$1$ plateaued mappings, $t$-plateaued mappings, and plateaued power
permutations, together with concrete intended-domain witnesses over $\mathbb{F}_3$,
$\mathbb{F}_3^2$, and $\mathbb{F}_{2^3}$, formalized under standard Lean axioms for Lukas Kölsch
and Alexandr Polujan, *The combinatorial structure and value distributions of plateaued functions*
(`arXiv:2410.00611`, `REVISION3_publication.tex`).

## Main declarations

* **Component finset**: `tPlateauedComponentsFinset`, `tPlateauedComponentsFinset_def`,
  `mem_tPlateauedComponentsFinset`, `tPlateauedComponentsFinset_shift`.
* **Plateaued $d$-to-$1$ classification**: `thm_platdto1`, `thm_platdto1_vecSpace`,
  `thm_platdto1_field`, `isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two`,
  `isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two_vecSpace`.
* **Monomials**: `bijective_pow_of_gcd_eq_one`, `isDToOne_pow_of_one_lt_gcd`, `cor_monom`.
* **Differential uniformity & power permutations**:
  `sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar`,
  `diffUniformity_of_sum_pow_four_walshTransform`, `thm_diff`, `thm_diff_vecSpace`,
  `thm_gcd1`, `thm_gcd1_vecSpace`, `thm_gcd1_pos_two_valued`, `cor_monom_coprime_diffUniformity`.
* **Concrete non-vacuity witnesses**: `zmod_three_sq_planar_witness`,
  `normQuadVec32_platdto1_and_diff_witness`, `galoisField_two_three_cube_witness`.

## Source correspondence

* Section 5.1 (`\label{sec 4.1}`): monomial $\gcd(t, p^n - 1)$-to-$1$ property, Theorem 5.2
  (`\label{thm:platdto1}`), Remark 5.3(a) (plateaued $2$-to-$1$ mappings are bent and planar),
  Corollary 5.4 (`\label{cor:monom}`), Theorem 5.5 (`\label{thm:diff}` and `\label{eq:interm}`),
  Theorem 5.6 (`\label{thm:gcd1}`), and Corollary 5.7 (plateaued power permutations).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Nonzero $t$-Plateaued Component Finset -/

section ComponentFinset

/-- Finset of nonzero $t$-plateaued components $b \in W \setminus \{0\}$ of $F : V \to W$. -/
noncomputable def tPlateauedComponentsFinset {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) : Finset W :=
  @Finset.filter W
    (fun b ↦ IsTPlateauedScalar (p := p) BV t (fun x ↦ BW b (F x)))
    (Classical.decPred _) (Finset.univ.erase (0 : W))

/-- Unfolding equation for `tPlateauedComponentsFinset`. -/
lemma tPlateauedComponentsFinset_def {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) :
    tPlateauedComponentsFinset (p := p) BV BW t F =
      @Finset.filter W
        (fun b ↦ IsTPlateauedScalar (p := p) BV t (fun x ↦ BW b (F x)))
        (Classical.decPred _) (Finset.univ.erase (0 : W)) := by rfl

/-- Membership characterization for `tPlateauedComponentsFinset`. -/
@[simp, grind =]
lemma mem_tPlateauedComponentsFinset {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) (b : W) :
    b ∈ tPlateauedComponentsFinset (p := p) BV BW t F ↔
      b ≠ 0 ∧ IsTPlateauedScalar (p := p) BV t (fun x ↦ BW b (F x)) := by
  rw [tPlateauedComponentsFinset_def]
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]

/-- Shift invariance of `tPlateauedComponentsFinset` under domain and codomain shifts. -/
lemma tPlateauedComponentsFinset_shift {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (t : ℕ) (F : V → W) (u : V) (c : W) :
    tPlateauedComponentsFinset (p := p) BV BW t (fun x ↦ F (x + u) + c) =
      tPlateauedComponentsFinset (p := p) BV BW t F := by
  ext b
  simp only [mem_tPlateauedComponentsFinset, isTPlateauedScalar_iff,
    ← walshTransform_eq_scalarWalshTransform, norm_walshTransform_add_const,
    norm_walshTransform_comp_add]

end ComponentFinset

/-! ### Classification of Plateaued $d$-to-$1$ Functions -/

section PlateauedDToOneClassification

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

private lemma sum_sq_preimageCard_of_isDToOne_zero {V : Type*} [Zero V] [Fintype V]
    [DecidableEq V] {d : ℕ} {F : V → V} (hdto1 : IsDToOne d F) (hd : 1 < d)
    (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1) :
    (∑ β : V, preimageCard F β ^ 2) = 1 + d * (Fintype.card V - 1) := by
  have h0_mem : (0 : V) ∈ imageFinset F := (mem_imageFinset F 0).mpr ⟨0, hF0⟩
  obtain ⟨_, β₀, ⟨_, hrest⟩, _⟩ := (isDToOne_def d F).mp hdto1
  have hβ₀ : β₀ = 0 := by
    by_contra hne; rcases hrest 0 (Ne.symm hne) with h0 | hd_eq <;> omega
  subst hβ₀
  have hlin := sum_imageFinset_preimageCard F
  rw [← Finset.add_sum_erase (imageFinset F) (preimageCard F) h0_mem, hpre0] at hlin
  have herase_lin : (∑ β ∈ (imageFinset F).erase 0, preimageCard F β) = Fintype.card V - 1 := by
    omega
  rw [← sum_imageFinset_sq_preimageCard F,
    ← Finset.add_sum_erase (imageFinset F) (fun β ↦ preimageCard F β ^ 2) h0_mem, hpre0, one_pow]
  have herase_sq : (∑ β ∈ (imageFinset F).erase 0, preimageCard F β ^ 2) =
      d * ∑ β ∈ (imageFinset F).erase 0, preimageCard F β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨hβ0, hβ_im⟩ := Finset.mem_erase.mp hβ
    have hpos := (mem_imageFinset_iff_preimageCard_pos F β).mp hβ_im
    rcases hrest β hβ0 with h0 | hd_eq <;> [omega; rw [hd_eq, sq]]
  rw [herase_sq, herase_lin]

private lemma zmod_one_ne_neg_one_of_two_lt {d : ℕ} (hd : 2 < d) : (1 : ZMod d) ≠ -1 := by
  intro heq
  have h20 : ((2 : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; nth_rw 2 [heq]; exact add_neg_cancel 1
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d).mp h20)
  omega

private def platdto1Coeff (p n k t d i : ℕ) : ℤ :=
  (p : ℤ) ^ (2 * k - n + 2 * i * t) - ((d : ℤ) - 1) + ((p : ℤ) ^ t - 1) * (-(p : ℤ) ^ t) ^ i

private lemma platdto1Coeff_nonneg_and_pos {p n k t d : ℕ} (hp2 : 2 ≤ p) (ht1 : 1 ≤ t)
    (hd_le : d ≤ p ^ t + 1) :
    (∀ i : ℕ, 0 ≤ platdto1Coeff p n k t d i) ∧
      (platdto1Coeff p n k t d 0 = 0 → 2 * k - n = 0 ∧ d = p ^ t + 1) ∧
      (∀ i : ℕ, 2 ≤ i → 0 < platdto1Coeff p n k t d i) := by
  set A : ℤ := (p : ℤ) ^ (2 * k - n)
  set Q : ℤ := (p : ℤ) ^ t
  have hp_Z : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  have hA1 : 1 ≤ A := one_le_pow₀ (by linarith)
  have hQ2 : 2 ≤ Q := le_trans (by simpa using hp_Z) (pow_le_pow_right₀ (by linarith) ht1)
  have hd_Z : (d : ℤ) ≤ Q + 1 := by
    simpa [Q] using (show ((d : ℕ) : ℤ) ≤ ((p ^ t + 1 : ℕ) : ℤ) by exact_mod_cast hd_le)
  have hc0_eq : platdto1Coeff p n k t d 0 = (A - 1) + (Q + 1 - (d : ℤ)) := by
    simp only [platdto1Coeff]; dsimp [A, Q]; ring
  have hc1_eq : platdto1Coeff p n k t d 1 = (A - 1) * Q ^ 2 + (Q + 1 - (d : ℤ)) := by
    simp only [platdto1Coeff]; dsimp [A, Q]
    rw [pow_add, show 2 * t = t * 2 by ring, pow_mul]; ring
  have hpos_ge2 : ∀ i : ℕ, 2 ≤ i → 0 < platdto1Coeff p n k t d i := fun i hi2 ↦ by
    have hpow_split : (p : ℤ) ^ (2 * k - n + 2 * i * t) = A * (Q ^ i) ^ 2 := by
      dsimp [A, Q]; rw [pow_add, show 2 * i * t = t * i * 2 by ring, pow_mul, pow_mul]
    have hA_mul : (Q ^ i) ^ 2 ≤ A * (Q ^ i) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hA1
    have hneg_pow : -(Q ^ i) ≤ (-Q) ^ i := by
      have hQi_nn : 0 ≤ Q ^ i := pow_nonneg (by linarith) i
      rcases neg_one_pow_eq_or ℤ i with h1 | hneg1
      · rw [neg_pow, h1, one_mul]; linarith
      · rw [neg_pow, hneg1, neg_one_mul]
    have hmul_neg : -(Q - 1) * Q ^ i ≤ (Q - 1) * (-Q) ^ i := by
      linarith [mul_le_mul_of_nonneg_left hneg_pow (by linarith : 0 ≤ Q - 1)]
    have hQi_ge : Q ^ 2 ≤ Q ^ i := pow_le_pow_right₀ (by linarith) hi2
    set Y : ℤ := Q ^ i - Q ^ 2
    have hY_nn : 0 ≤ Y := sub_nonneg.mpr hQi_ge
    have hpoly : 0 < (Q ^ i) ^ 2 - Q - (Q - 1) * Q ^ i := by
      rw [show Q ^ i = Q ^ 2 + Y by dsimp [Y]; ring]; nlinarith
    simp only [platdto1Coeff, hpow_split]
    change 0 < A * (Q ^ i) ^ 2 - ((d : ℤ) - 1) + (Q - 1) * (-Q) ^ i
    linarith
  refine ⟨fun i ↦ ?_, fun hc0 ↦ ?_, hpos_ge2⟩
  · rcases i with _ | _ | m
    · rw [hc0_eq]; linarith
    · rw [hc1_eq]; nlinarith
    · exact (hpos_ge2 (m + 2) (by omega)).le
  · rw [hc0_eq] at hc0
    have hpow_nat : p ^ (2 * k - n) = 1 :=
      by exact_mod_cast (show (p : ℤ) ^ (2 * k - n) = 1 by dsimp [A] at hc0; linarith)
    have hsub0 : 2 * k - n = 0 := by
      by_contra hne
      have : p ^ 1 ≤ p ^ (2 * k - n) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one, hpow_nat] at this; omega
    have hd_eq : d = p ^ t + 1 := by
      have : ((d : ℕ) : ℤ) = ((p ^ t + 1 : ℕ) : ℤ) := by dsimp [Q] at hc0 ⊢; linarith
      exact_mod_cast this
    exact ⟨hsub0, hd_eq⟩

/-- Fourth moment of the scalar Walsh transform of an $s$-plateaued function
$f : V \to \mathbb{F}_p$ on $|V| = p^n$: $\sum_{a \in V} |W_f(a)|^4 = p^{3n + s}$. -/
theorem sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n s : ℕ} (hcard : Fintype.card V = p ^ n) {f : V → ZMod p}
    (hf : IsTPlateauedScalar (p := p) BV s f) :
    (∑ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 4) = (p : ℝ) ^ (3 * n + s) := by
  have hterm : ∀ a : V, ‖scalarWalshTransform (p := p) BV f a‖ ^ 4 =
      (p : ℝ) ^ (n + s) * ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 := fun a ↦ by
    rcases (isTPlateauedScalar_iff BV s f).mp hf a with h0 | hamp
    · rw [show ‖scalarWalshTransform (p := p) BV f a‖ ^ 4 =
        (‖scalarWalshTransform (p := p) BV f a‖ ^ 2) ^ 2 by ring, h0]; ring
    · rw [show ‖scalarWalshTransform (p := p) BV f a‖ ^ 4 =
        ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 *
          ‖scalarWalshTransform (p := p) BV f a‖ ^ 2 by ring, hamp, hcard, Nat.cast_pow, pow_add]
  simp_rw [hterm, ← Finset.mul_sum, sum_normSq_scalarWalshTransform (p := p) BV hBV_right f,
    hcard, Nat.cast_pow]
  rw [show 3 * n + s = n + s + (n + n) by omega]
  simp only [pow_add, sq]

/-- Classification of plateaued $d$-to-$1$ functions for $d > 2$: if $F : V \to V$ on an
$n$-dimensional $\mathbb{F}_p$-space $V$ ($n \ge 1$) is plateaued and $d$-to-$1$ with $d > 2$,
then $n$ is even, $d = p^t + 1$ for some $t \ge 1$ dividing $n / 2$, $F$ has
$p^n - 1 - (p^n - 1) / (p^t + 1)$ bent components and $(p^n - 1) / (p^t + 1)$ nonzero
$(2t)$-plateaued components, and $\mathcal{L}(F) = p^{n/2 + t}$. -/
theorem thm_platdto1 {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] [DecidableEq V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n d : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n)
    {F : V → V} (hplat : IsPlateaued (p := p) BV BV F) (hdto1 : IsDToOne d F) (hd : 2 < d) :
    Even n ∧ ∃ t : ℕ, 1 ≤ t ∧ d = p ^ t + 1 ∧ t ∣ (n / 2) ∧
      (bentComponentsFinset (p := p) BV BV F).card =
        p ^ n - 1 - (p ^ n - 1) / (p ^ t + 1) ∧
      (tPlateauedComponentsFinset (p := p) BV BV (2 * t) F).card =
        (p ^ n - 1) / (p ^ t + 1) ∧
      linearity (p := p) BV BV F = (p : ℝ) ^ (n / 2 + t) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpn_ge2 : 2 ≤ p ^ n := le_trans (by simpa using hp2) (Nat.pow_le_pow_right hp.out.pos hn)
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_, β₀, ⟨hβ₀_1, _⟩, _⟩ := (isDToOne_def d F).mp hdto1
  obtain ⟨x₀, hx₀⟩ :=
    (mem_imageFinset F β₀).mp ((mem_imageFinset_iff_preimageCard_pos F β₀).mpr (by omega))
  let G : V → V := fun x ↦ F (x + x₀) + (-β₀)
  have hG0 : G 0 = 0 := by simp [G, hx₀]
  have hG_pre0 : preimageCard G 0 = 1 := by
    rw [preimageCard_add_const, preimageCard_comp_add, zero_sub, neg_neg]; exact hβ₀_1
  have hG_dto1 : IsDToOne d G := isDToOne_shift x₀ (-β₀) hdto1
  have hG_plat : IsPlateaued (p := p) BV BV G := (isPlateaued_shift BV BV F x₀ (-β₀)).mpr hplat
  rw [← bentComponentsFinset_shift (p := p) BV BV F x₀ (-β₀),
    ← linearity_shift (p := p) BV BV F x₀ (-β₀)]
  suffices hG : Even n ∧ ∃ t : ℕ, 1 ≤ t ∧ d = p ^ t + 1 ∧ t ∣ (n / 2) ∧
      (bentComponentsFinset (p := p) BV BV G).card =
        p ^ n - 1 - (p ^ n - 1) / (p ^ t + 1) ∧
      (tPlateauedComponentsFinset (p := p) BV BV (2 * t) G).card =
        (p ^ n - 1) / (p ^ t + 1) ∧
      linearity (p := p) BV BV G = (p : ℝ) ^ (n / 2 + t) by
    obtain ⟨hEv, t, ht1, hd_eq, htdvd, hb0, hb1, hlin⟩ := hG
    rw [tPlateauedComponentsFinset_shift (p := p) BV BV (2 * t) F x₀ (-β₀)] at hb1
    exact ⟨hEv, t, ht1, hd_eq, htdvd, hb0, hb1, hlin⟩
  set S : Finset V := Finset.univ.erase 0
  have hS_card : S.card = p ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hd1 : 1 < d := by omega
  have h1_ne_neg1 : (1 : ZMod d) ≠ -1 := zmod_one_ne_neg_one_of_two_lt hd
  have hcomp_data : ∀ b : V, ∃ (s k : ℕ) (z ε : ℤ),
      (b ∈ S →
        IsTPlateauedScalar (p := p) BV s (fun x ↦ BV b (G x)) ∧
        2 * k = n + s ∧ 1 ≤ k ∧
        walshTransform (p := p) BV BV G b 0 = (z : ℂ) ∧
        (ε = 1 ∨ ε = -1) ∧ z = ε * (p : ℤ) ^ k ∧ ((z : ℤ) : ZMod d) = 1) := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨s, hs⟩ := (isPlateaued_iff BV BV G).mp hG_plat b (Finset.mem_erase.mp hb).1
      have hne0 := walshTransform_zero_ne_zero_of_isDToOne BV BV hG_dto1 hd1 hG0 hG_pre0 b
      obtain ⟨z, hz⟩ :=
        walshTransform_zero_mem_int_of_isDToOne BV BV hG_plat hG_dto1 hd hG0 hG_pre0 b
      have hdvd_z :=
        dvd_sub_one_of_walshTransform_zero_eq_int_of_isDToOne BV BV hG_dto1 hd1 hG0 hG_pre0 hz
      have hz_mod : ((z : ℤ) : ZMod d) = 1 := by
        have hsub0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 1) d).mpr hdvd_z
        rw [Int.cast_sub, Int.cast_one] at hsub0; exact sub_eq_zero.mp hsub0
      have hnorm_sq : ‖walshTransform (p := p) BV BV G b 0‖ ^ 2 = (p : ℝ) ^ (n + s) := by
        have h0 := (isTPlateauedScalar_iff BV s _).mp hs 0
        rw [← walshTransform_eq_scalarWalshTransform] at h0
        rw [h0.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0)), hcard,
          Nat.cast_pow, pow_add]
      have hz_abs_sq : z.natAbs ^ 2 = p ^ (n + s) := by
        have hR : ((z.natAbs ^ 2 : ℕ) : ℝ) = ((p ^ (n + s) : ℕ) : ℝ) := by
          calc
            ((z.natAbs ^ 2 : ℕ) : ℝ) = ((z ^ 2 : ℤ) : ℝ) := by
              rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
            _ = ‖((z : ℤ) : ℂ)‖ ^ 2 := by
              rw [Int.cast_pow, ← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real,
                Complex.ofReal_intCast]
            _ = (p : ℝ) ^ (n + s) := by rw [← hz, hnorm_sq]
            _ = ((p ^ (n + s) : ℕ) : ℝ) := (Nat.cast_pow p (n + s)).symm
        exact_mod_cast hR
      obtain ⟨hEven_ns, hz_abs⟩ :=
        even_and_eq_pow_of_sq_eq_prime_pow hp.out (n + s) z.natAbs hz_abs_sq
      set k : ℕ := (n + s) / 2
      have h2k : 2 * k = n + s := by obtain ⟨m, hm⟩ := hEven_ns; omega
      rcases Int.natAbs_eq_iff.mp hz_abs with hz_pos | hz_neg
      · exact ⟨s, k, z, 1, fun _ ↦
          ⟨hs, h2k, by omega, hz, Or.inl rfl, by simpa using hz_pos, hz_mod⟩⟩
      · exact ⟨s, k, z, -1, fun _ ↦
          ⟨hs, h2k, by omega, hz, Or.inr rfl, by simpa using hz_neg, hz_mod⟩⟩
    · exact ⟨0, 1, 0, 1, fun h ↦ False.elim (hb h)⟩
  choose sFn kFn zFn εFn hData using hcomp_data
  have hsum_z : (∑ b ∈ S, zFn b) = 0 := by
    have hC : ((∑ b ∈ S, zFn b : ℤ) : ℂ) = 0 := by
      rw [Int.cast_sum, Finset.sum_congr rfl fun b hb ↦ (hData b hb).2.2.2.1.symm]
      have hfull := sum_walshTransform_zero_eq_card_mul BV BV hBV_right G
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun b : V ↦ walshTransform (p := p) BV BV G b 0) (Finset.mem_univ 0)
      rw [hG_pre0, Nat.cast_one, mul_one] at hfull
      rw [walshTransform_zero_zero, hfull] at hsplit
      exact add_left_cancel (hsplit.trans (add_zero _).symm)
    exact_mod_cast hC
  have hex_neg : ∃ m : ℕ, 1 ≤ m ∧ (p : ZMod d) ^ m = -1 := by
    have hex_b : ∃ b ∈ S, εFn b = -1 := by
      by_contra! hall
      have hpos_sum : 0 < ∑ b ∈ S, zFn b := Finset.sum_pos (fun b hb ↦ by
        obtain ⟨_, _, _, _, hε, hz_eq, _⟩ := hData b hb
        rw [hz_eq, hε.resolve_right (hall b hb), one_mul]
        exact pow_pos (by omega) (kFn b)) hS_ne
      omega
    obtain ⟨b₁, hb₁, hε₁⟩ := hex_b
    obtain ⟨_, _, hk₁, _, _, hz₁_eq, hz₁_mod⟩ := hData b₁ hb₁
    rw [hz₁_eq, hε₁, neg_one_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast] at hz₁_mod
    exact ⟨kFn b₁, hk₁, neg_eq_iff_eq_neg.mp hz₁_mod⟩
  set t : ℕ := Nat.find hex_neg
  have ht_spec : 1 ≤ t ∧ (p : ZMod d) ^ t = -1 := Nat.find_spec hex_neg
  obtain ⟨ht1, hpt_neg1⟩ := ht_spec
  have ht_min : ∀ m : ℕ, m < t → 1 ≤ m → (p : ZMod d) ^ m ≠ -1 :=
    fun m hm hm1 hpm ↦ Nat.find_min hex_neg hm ⟨hm1, hpm⟩
  have hd_le_pt : d ≤ p ^ t + 1 := by
    have h0 : ((p ^ t + 1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hpt_neg1, neg_add_cancel]
    exact Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff (p ^ t + 1) d).mp h0)
  have hdiv_and_eps : ∀ b ∈ S, t ∣ kFn b ∧ εFn b = (-1 : ℤ) ^ (kFn b / t) := by
    intro b hb
    obtain ⟨_, _, _, _, hε, hz_eq, hz_mod⟩ := hData b hb
    rw [hz_eq, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hz_mod
    have hpk_pm : (p : ZMod d) ^ kFn b = 1 ∨ (p : ZMod d) ^ kFn b = -1 := by
      rcases hε with h1 | hneg1
      · exact Or.inl (by simpa [h1] using hz_mod)
      · rw [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul] at hz_mod
        exact Or.inr (neg_eq_iff_eq_neg.mp hz_mod)
    set q : ℕ := kFn b / t
    set r : ℕ := kFn b % t
    have hpk_split : (p : ZMod d) ^ kFn b = (-1 : ZMod d) ^ q * (p : ZMod d) ^ r := by
      rw [(Nat.div_add_mod (kFn b) t).symm, pow_add, pow_mul, hpt_neg1]
    have hpr_pm : (p : ZMod d) ^ r = 1 ∨ (p : ZMod d) ^ r = -1 := by
      rcases neg_one_pow_eq_or (ZMod d) q with hq1 | hqn1
      · rw [hq1, one_mul] at hpk_split; rwa [hpk_split] at hpk_pm
      · rw [hqn1, neg_one_mul] at hpk_split
        rcases hpk_pm with h1 | hn1
        · exact Or.inr (neg_eq_iff_eq_neg.mp (hpk_split.symm.trans h1))
        · exact Or.inl (neg_inj.mp (hpk_split.symm.trans hn1))
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_lt : r < t := Nat.mod_lt (kFn b) (by omega)
      rcases hpr_pm with hpr1 | hpr_neg1
      · set r' : ℕ := t % r
        have hr'_lt : r' < r := Nat.mod_lt t (by omega)
        have hpt_r' : (p : ZMod d) ^ r' = -1 := by
          have h := hpt_neg1
          rw [(Nat.div_add_mod t r).symm, pow_add, pow_mul, hpr1, one_pow, one_mul] at h; exact h
        by_cases hr'0 : r' = 0
        · rw [hr'0, pow_zero] at hpt_r'; exact h1_ne_neg1 hpt_r'
        · exact ht_min r' (by omega) (by omega) hpt_r'
      · exact ht_min r hr_lt (by omega) hpr_neg1
    refine ⟨Nat.dvd_of_mod_eq_zero hr0, ?_⟩
    rw [hr0, pow_zero, mul_one] at hpk_split
    rw [hpk_split] at hz_mod
    by_contra hne_eps
    rcases hε with h1 | hneg1 <;> rcases neg_one_pow_eq_or ℤ q with hq1 | hqn1
    · exact hne_eps (h1.trans hq1.symm)
    · have hq_mod : (-1 : ZMod d) ^ q = -1 := by
        simpa using congrArg (Int.cast (R := ZMod d)) hqn1
      rw [h1, Int.cast_one, one_mul, hq_mod] at hz_mod; exact h1_ne_neg1 hz_mod.symm
    · have hq_mod : (-1 : ZMod d) ^ q = 1 := by
        simpa using congrArg (Int.cast (R := ZMod d)) hq1
      rw [hneg1, Int.cast_neg, Int.cast_one, hq_mod, mul_one] at hz_mod
      exact h1_ne_neg1 hz_mod.symm
    · exact hne_eps (hneg1.trans hqn1.symm)
  set k : ℕ := S.inf' hS_ne kFn
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne kFn
  have hk_b₀ : k = kFn b₀ := hb₀_eq
  have hnk : n ≤ 2 * k := by have := (hData b₀ hb₀).2.1; omega
  have htk : t ∣ k := by rw [hk_b₀]; exact (hdiv_and_eps b₀ hb₀).1
  set q₀ : ℕ := k / t
  have hk_eq : k = t * q₀ := (Nat.mul_div_cancel' htk).symm
  let iFn : V → ℕ := fun b ↦ kFn b / t - q₀
  have hi_b₀ : iFn b₀ = 0 := by dsimp [iFn, q₀]; rw [← hk_b₀, Nat.sub_self]
  have hkFn_eq : ∀ b ∈ S, kFn b = k + iFn b * t ∧ kFn b / t = q₀ + iFn b := by
    intro b hb
    have hle : k ≤ kFn b := Finset.inf'_le kFn hb
    have hdiv_b : t * (kFn b / t) = kFn b := Nat.mul_div_cancel' (hdiv_and_eps b hb).1
    have hq_le : q₀ ≤ kFn b / t :=
      Nat.le_of_mul_le_mul_left (by omega : t * q₀ ≤ t * (kFn b / t)) (by omega)
    refine ⟨?_, by dsimp [iFn]; omega⟩
    calc
      kFn b = t * (q₀ + iFn b) := by rw [← hdiv_b]; congr 1; dsimp [iFn]; omega
      _ = k + iFn b * t := by rw [hk_eq]; ring
  have hsFn_eq : ∀ b ∈ S, sFn b = (2 * k - n) + 2 * iFn b * t := by
    intro b hb
    have h2k := (hData b hb).2.1
    have hk_b := (hkFn_eq b hb).1
    have hmul : 2 * iFn b * t = 2 * (iFn b * t) := mul_assoc 2 (iFn b) t
    omega
  have hzFn_eq : ∀ b ∈ S,
      zFn b = ((-1 : ℤ) ^ q₀ * (p : ℤ) ^ k) * (-(p : ℤ) ^ t) ^ (iFn b) := by
    intro b hb
    obtain ⟨hk_b, hq_b⟩ := hkFn_eq b hb
    rw [(hData b hb).2.2.2.2.2.1, (hdiv_and_eps b hb).2, hq_b, hk_b, pow_add, pow_add,
      mul_comm (iFn b) t, pow_mul, neg_pow]
    ring
  have hEq1 : (∑ b ∈ S, (-(p : ℤ) ^ t) ^ (iFn b)) = 0 := by
    have hmul0 : ((-1 : ℤ) ^ q₀ * (p : ℤ) ^ k) * (∑ b ∈ S, (-(p : ℤ) ^ t) ^ (iFn b)) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun b hb ↦ hzFn_eq b hb]; exact hsum_z
    exact (mul_eq_zero.mp hmul0).resolve_left
      (mul_ne_zero (pow_ne_zero q₀ (by decide)) (pow_ne_zero k (by omega)))
  have hEq2 : (∑ b ∈ S, (p : ℤ) ^ (2 * k - n + 2 * iFn b * t)) =
      ((d : ℤ) - 1) * ((p : ℤ) ^ n - 1) := by
    have hpre_sq := sum_sq_preimageCard_of_isDToOne_zero hG_dto1 hd1 hG0 hG_pre0
    rw [hcard] at hpre_sq
    have himb := sum_sq_preimageCard_eq_add_imbalance (p := p) BV BV hBV_right G
    rw [hpre_sq, imbalance_def, hcard] at himb
    have hW_sq : ∀ b ∈ S, ‖walshTransform (p := p) BV BV G b 0‖ ^ 2 =
        (p : ℝ) ^ n * (p : ℝ) ^ (2 * k - n + 2 * iFn b * t) := by
      intro b hb
      have hne0 := walshTransform_zero_ne_zero_of_isDToOne BV BV hG_dto1 hd1 hG0 hG_pre0 b
      have h0 := (isTPlateauedScalar_iff BV (sFn b) _).mp (hData b hb).1 0
      rw [← walshTransform_eq_scalarWalshTransform] at h0
      rw [h0.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0)), hcard, Nat.cast_pow,
        hsFn_eq b hb]
    rw [Finset.sum_congr rfl hW_sq, ← Finset.mul_sum, Nat.cast_pow] at himb
    have hpn_R_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
    rw [mul_div_cancel_left₀ _ hpn_R_pos.ne', sq, mul_div_cancel_left₀ _ hpn_R_pos.ne'] at himb
    have hZ : (((∑ b ∈ S, (p : ℤ) ^ (2 * k - n + 2 * iFn b * t) : ℤ)) : ℝ) =
        ((((d : ℤ) - 1) * ((p : ℤ) ^ n - 1) : ℤ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ n)] at himb ⊢; linarith
    exact_mod_cast hZ
  obtain ⟨hc_nn, hc0_imp, hc_pos2⟩ := platdto1Coeff_nonneg_and_pos hp2 ht1 hd_le_pt
  have hsum_c : (∑ b ∈ S, platdto1Coeff p n k t d (iFn b)) = 0 := by
    simp only [platdto1Coeff, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hEq2, hEq1, mul_zero, add_zero, Finset.sum_const, Finset.sum_const, hS_card,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p ^ n), Nat.cast_pow, Nat.cast_one]
    ring
  have hall_c0 : ∀ b ∈ S, platdto1Coeff p n k t d (iFn b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hc_nn (iFn b)).mp hsum_c
  obtain ⟨hsub0, hd_eq⟩ := hc0_imp (hi_b₀ ▸ hall_c0 b₀ hb₀)
  have h2k_eq_n : 2 * k = n := by omega
  have hEven_n : Even n := ⟨k, by omega⟩
  have htdvd_half : t ∣ (n / 2) := by rw [show n / 2 = k by omega]; exact htk
  have hi_01 : ∀ b ∈ S, iFn b = 0 ∨ iFn b = 1 := by
    intro b hb
    by_contra! hnot
    linarith [hc_pos2 (iFn b) (by omega), hall_c0 b hb]
  set B₀ : Finset V := bentComponentsFinset (p := p) BV BV G
  set B₁ : Finset V := tPlateauedComponentsFinset (p := p) BV BV (2 * t) G
  have hdisj : Disjoint B₀ B₁ := by
    rw [Finset.disjoint_left]; intro b hb0 hb1
    have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
      ((mem_bentComponentsFinset BV BV G b).mp hb0).2
    have hs1 := ((mem_tPlateauedComponentsFinset BV BV (2 * t) G b).mp hb1).2
    have := isTPlateauedScalar_unique BV hBV_right hs0 hs1; omega
  have hunion : B₀ ∪ B₁ = S := by
    ext b; simp only [Finset.mem_union, B₀, B₁, S, mem_bentComponentsFinset,
      mem_tPlateauedComponentsFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hb0 ↦ ?_⟩
    have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩
    have hs_b : sFn b = 2 * iFn b * t := by rw [hsFn_eq b hbS, hsub0, zero_add]
    rcases hi_01 b hbS with hi0 | hi1
    · refine Or.inl ⟨hb0, (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mpr ?_⟩
      exact (show sFn b = 0 by rw [hs_b, hi0, mul_zero, zero_mul]) ▸ (hData b hbS).1
    · exact Or.inr ⟨hb0, (show sFn b = 2 * t by rw [hs_b, hi1, mul_one]) ▸ (hData b hbS).1⟩
  have hi_on_B₀ : ∀ b ∈ B₀, iFn b = 0 := fun b hb0 ↦ by
    have hbS : b ∈ S := hunion ▸ Finset.mem_union_left B₁ hb0
    have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
      ((mem_bentComponentsFinset BV BV G b).mp hb0).2
    have heq : sFn b = 0 := isTPlateauedScalar_unique BV hBV_right (hData b hbS).1 hs0
    have hmul : 2 * iFn b * t = 0 := by rw [hsFn_eq b hbS, hsub0, zero_add] at heq; exact heq
    rcases mul_eq_zero.mp hmul with h2i | ht0 <;> omega
  have hi_on_B₁ : ∀ b ∈ B₁, iFn b = 1 := fun b hb1 ↦ by
    have hbS : b ∈ S := hunion ▸ Finset.mem_union_right B₀ hb1
    have hs1 := ((mem_tPlateauedComponentsFinset BV BV (2 * t) G b).mp hb1).2
    have heq := isTPlateauedScalar_unique BV hBV_right (hData b hbS).1 hs1
    have hmul : 2 * t * iFn b = 2 * t * 1 := by
      rw [hsFn_eq b hbS, hsub0, zero_add] at heq; linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * t) hmul
  have hcard_sum : B₀.card + B₁.card = p ^ n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
  have hcard_rel : B₀.card = p ^ t * B₁.card := by
    have hsplit_eq1 : (∑ b ∈ B₀ ∪ B₁, (-(p : ℤ) ^ t) ^ (iFn b)) = 0 := hunion.symm ▸ hEq1
    have hs0 : (∑ b ∈ B₀, (-(p : ℤ) ^ t) ^ (iFn b)) = B₀.card := by
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [hi_on_B₀ b hb, pow_zero],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs1 : (∑ b ∈ B₁, (-(p : ℤ) ^ t) ^ (iFn b)) = (B₁.card : ℤ) * (-(p : ℤ) ^ t) := by
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [hi_on_B₁ b hb, pow_one],
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_union hdisj, hs0, hs1] at hsplit_eq1
    exact_mod_cast (show (B₀.card : ℤ) = ((p ^ t * B₁.card : ℕ) : ℤ) by push_cast; linarith)
  have hmul_B₁ : (p ^ t + 1) * B₁.card = p ^ n - 1 := by linarith
  have hB₁_card : B₁.card = (p ^ n - 1) / (p ^ t + 1) :=
    Nat.eq_div_of_mul_eq_right (by positivity) hmul_B₁
  have hB₀_card : B₀.card = p ^ n - 1 - (p ^ n - 1) / (p ^ t + 1) := by omega
  have hlin_G : linearity (p := p) BV BV G = (p : ℝ) ^ (n / 2 + t) := by
    have hsq_target : ((p : ℝ) ^ (n / 2 + t)) ^ 2 = (p : ℝ) ^ (n + 2 * t) := by
      rw [← pow_mul, mul_comm, show 2 * (n / 2 + t) = n + 2 * t by omega]
    have hle : linearity (p := p) BV BV G ≤ (p : ℝ) ^ (n / 2 + t) := by
      rw [linearity_le_iff]; intro b hb a
      have hb_union : b ∈ B₀ ∪ B₁ := hunion.symm ▸ Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      have hsq_le : ‖walshTransform (p := p) BV BV G b a‖ ^ 2 ≤ ((p : ℝ) ^ (n / 2 + t)) ^ 2 := by
        rw [hsq_target, walshTransform_eq_scalarWalshTransform]
        rcases Finset.mem_union.mp hb_union with hb0 | hb1
        · rw [(isBentScalar_iff BV _).mp ((mem_bentComponentsFinset BV BV G b).mp hb0).2 a,
            hcard, Nat.cast_pow]
          exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
        · rcases (isTPlateauedScalar_iff BV (2 * t) _).mp
            ((mem_tPlateauedComponentsFinset BV BV (2 * t) G b).mp hb1).2 a with h0 | hamp
          · rw [h0]; positivity
          · rw [hamp, hcard, Nat.cast_pow, pow_add]
      nlinarith [norm_nonneg (walshTransform (p := p) BV BV G b a),
        show (0 : ℝ) ≤ (p : ℝ) ^ (n / 2 + t) by positivity]
    have hge : (p : ℝ) ^ (n / 2 + t) ≤ linearity (p := p) BV BV G := by
      have hB₁_pos : 0 < B₁.card := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul_B₁; omega
      obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hB₁_pos
      obtain ⟨hb₁_ne, hb₁_2t⟩ := (mem_tPlateauedComponentsFinset BV BV (2 * t) G b₁).mp hb₁
      have hne0 := walshTransform_zero_ne_zero_of_isDToOne BV BV hG_dto1 hd1 hG0 hG_pre0 b₁
      have h0 := (isTPlateauedScalar_iff BV (2 * t) _).mp hb₁_2t 0
      rw [← walshTransform_eq_scalarWalshTransform] at h0
      have hsq_eq : ‖walshTransform (p := p) BV BV G b₁ 0‖ ^ 2 =
          ((p : ℝ) ^ (n / 2 + t)) ^ 2 := by
        rw [h0.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0)), hcard, Nat.cast_pow,
          ← pow_add, hsq_target]
      have hnorm_eq : ‖walshTransform (p := p) BV BV G b₁ 0‖ = (p : ℝ) ^ (n / 2 + t) := by
        nlinarith [norm_nonneg (walshTransform (p := p) BV BV G b₁ 0),
          show (0 : ℝ) ≤ (p : ℝ) ^ (n / 2 + t) by positivity]
      exact hnorm_eq ▸ norm_walshTransform_le_linearity BV BV G hb₁_ne 0
    exact le_antisymm hle hge
  exact ⟨hEven_n, t, ht1, hd_eq, htdvd_half, hB₀_card, hB₁_card, hlin_G⟩

/-- Specialization of `thm_platdto1` to `VecSpace p n` with `vecDotPairing`. -/
theorem thm_platdto1_vecSpace {p : ℕ} [Fact p.Prime] {n d : ℕ} (hn : 1 ≤ n)
    {F : VecSpace p n → VecSpace p n}
    (hplat : IsPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p n) F)
    (hdto1 : IsDToOne d F) (hd : 2 < d) :
    Even n ∧ ∃ t : ℕ, 1 ≤ t ∧ d = p ^ t + 1 ∧ t ∣ (n / 2) ∧
      (bentComponentsFinset (p := p) (vecDotPairing p n) (vecDotPairing p n) F).card =
        p ^ n - 1 - (p ^ n - 1) / (p ^ t + 1) ∧
      (tPlateauedComponentsFinset (p := p) (vecDotPairing p n) (vecDotPairing p n)
        (2 * t) F).card = (p ^ n - 1) / (p ^ t + 1) ∧
      linearity (p := p) (vecDotPairing p n) (vecDotPairing p n) F =
        (p : ℝ) ^ (n / 2 + t) :=
  thm_platdto1 (vecDotPairing p n) (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h)
    (card_vecSpace p n) hn hplat hdto1 hd

/-- Specialization of `thm_platdto1` to a finite field `E` over $\mathbb{F}_p$ with
`tracePairing`. -/
theorem thm_platdto1_field {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) E] {n d : ℕ} (hcard : Fintype.card E = p ^ n) (hn : 1 ≤ n)
    {F : E → E} (hplat : IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) F)
    (hdto1 : IsDToOne d F) (hd : 2 < d) :
    Even n ∧ ∃ t : ℕ, 1 ≤ t ∧ d = p ^ t + 1 ∧ t ∣ (n / 2) ∧
      (bentComponentsFinset (p := p) (tracePairing p E) (tracePairing p E) F).card =
        p ^ n - 1 - (p ^ n - 1) / (p ^ t + 1) ∧
      (tPlateauedComponentsFinset (p := p) (tracePairing p E) (tracePairing p E)
        (2 * t) F).card = (p ^ n - 1) / (p ^ t + 1) ∧
      linearity (p := p) (tracePairing p E) (tracePairing p E) F =
        (p : ℝ) ^ (n / 2 + t) :=
  thm_platdto1 (tracePairing p E) (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h)
    hcard hn hplat hdto1 hd

/-- Every plateaued $2$-to-$1$ function on a positive-dimensional $\mathbb{F}_p$-space lives in
odd characteristic ($p > 2$) and is both vectorial bent and planar. -/
theorem isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n)
    {F : V → V} (hplat : IsPlateaued (p := p) BV BV F) (hdto1 : IsDToOne 2 F) :
    2 < p ∧ IsBentVectorial (p := p) BV BV F ∧ IsPlanar F := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨hdvd, β₀, ⟨hβ₀_1, _⟩, _⟩ := (isDToOne_def 2 F).mp hdto1
  rw [hcard] at hdvd
  have hp_gt2 : 2 < p := by
    by_contra hle2
    have hp_eq2 : p = 2 := by omega
    subst hp_eq2
    have hdvd1 : 2 ∣ 1 := by
      have hsub := Nat.dvd_sub (dvd_pow_self 2 (by omega : n ≠ 0)) hdvd
      rwa [Nat.sub_sub_self (Nat.one_le_pow n 2 (by decide))] at hsub
    omega
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact lt_of_lt_of_le (by rw [pow_one]; omega : 1 < p ^ 1)
      (Nat.pow_le_pow_right hp.out.pos hn))
  obtain ⟨x₀, hx₀⟩ :=
    (mem_imageFinset F β₀).mp ((mem_imageFinset_iff_preimageCard_pos F β₀).mpr (by omega))
  let G : V → V := fun x ↦ F (x + x₀) + (-β₀)
  have hG0 : G 0 = 0 := by simp [G, hx₀]
  have hG_pre0 : preimageCard G 0 = 1 := by
    rw [preimageCard_add_const, preimageCard_comp_add, zero_sub, neg_neg]; exact hβ₀_1
  have hG_dto1 : IsDToOne 2 G := isDToOne_shift x₀ (-β₀) hdto1
  have hG_plat : IsPlateaued (p := p) BV BV G := (isPlateaued_shift BV BV F x₀ (-β₀)).mpr hplat
  set S : Finset V := Finset.univ.erase 0
  have hW_ge : ∀ b ∈ S, (Fintype.card V : ℝ) ≤ ‖walshTransform (p := p) BV BV G b 0‖ ^ 2 := by
    intro b hb
    obtain ⟨s, hs⟩ := (isPlateaued_iff BV BV G).mp hG_plat b (Finset.mem_erase.mp hb).1
    have hne0 := walshTransform_zero_ne_zero_of_isDToOne BV BV hG_dto1 (by decide) hG0 hG_pre0 b
    have h0 := (isTPlateauedScalar_iff BV s _).mp hs 0
    rw [← walshTransform_eq_scalarWalshTransform] at h0
    rw [h0.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0))]
    have hp_pow : (1 : ℝ) ≤ (p : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
    nlinarith [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _]
  have hsum_W : (∑ b ∈ S, ‖walshTransform (p := p) BV BV G b 0‖ ^ 2) =
      ∑ _b ∈ S, (Fintype.card V : ℝ) := by
    have hpre_sq := sum_sq_preimageCard_of_isDToOne_zero hG_dto1 (by decide) hG0 hG_pre0
    have himb := sum_sq_preimageCard_eq_add_imbalance (p := p) BV BV hBV_right G
    rw [hpre_sq, imbalance_def] at himb
    have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    push_cast [Nat.cast_sub Fintype.card_pos] at himb
    field_simp [hVpos.ne'] at himb; linarith
  have hsum_diff : (∑ b ∈ S, (‖walshTransform (p := p) BV BV G b 0‖ ^ 2 -
      (Fintype.card V : ℝ))) = 0 := by rw [Finset.sum_sub_distrib, hsum_W, sub_self]
  have hW_eq : ∀ b ∈ S, ‖walshTransform (p := p) BV BV G b 0‖ ^ 2 = (Fintype.card V : ℝ) :=
    fun b hb ↦ by linarith [(Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
      sub_nonneg.mpr (hW_ge x hx)).mp hsum_diff b hb]
  have hBent_G : IsBentVectorial (p := p) BV BV G := by
    rw [isBentVectorial_iff]
    intro b hb
    obtain ⟨s, hs⟩ := (isPlateaued_iff BV BV G).mp hG_plat b hb
    have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
    have hne0 := walshTransform_zero_ne_zero_of_isDToOne BV BV hG_dto1 (by decide) hG0 hG_pre0 b
    have h0 := (isTPlateauedScalar_iff BV s _).mp hs 0
    rw [← walshTransform_eq_scalarWalshTransform] at h0
    have hs_eq : (Fintype.card V : ℝ) * (p : ℝ) ^ s = (Fintype.card V : ℝ) * 1 :=
      ((h0.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0))).symm.trans
        (hW_eq b hbS)).trans (mul_one _).symm
    have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hps_1 : p ^ s = p ^ 0 := by
      rw [pow_zero]; exact_mod_cast mul_left_cancel₀ hVpos.ne' hs_eq
    exact (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mpr
      ((Nat.pow_right_injective hp.out.one_lt hps_1) ▸ hs)
  have hBent_F : IsBentVectorial (p := p) BV BV F := by
    rw [isBentVectorial_iff] at hBent_G ⊢
    intro b hb; rw [isBentScalar_iff]; intro a
    rw [← walshTransform_eq_scalarWalshTransform,
      ← norm_walshTransform_comp_add (p := p) BV BV F x₀ b a,
      ← norm_walshTransform_add_const (p := p) BV BV (fun x ↦ F (x + x₀)) (-β₀) b a,
      walshTransform_eq_scalarWalshTransform]
    exact (isBentScalar_iff BV _).mp (hBent_G b hb) a
  have hPlanar_F : IsPlanar F := by
    rw [isPlanar_iff_diffUniformity_eq_one rfl F]
    have h4 := sum_pow_four_norm_walshTransform_self (p := p) BV hBV_right F
    have hterm4 : ∀ b ∈ S, (∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
        (Fintype.card V : ℝ) ^ 3 := by
      intro b hb
      have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
        ((isBentVectorial_iff BV BV F).mp hBent_F b (Finset.mem_erase.mp hb).1)
      simp_rw [walshTransform_eq_scalarWalshTransform]
      rw [sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar BV hBV_right hcard hs0,
        hcard, Nat.cast_pow, add_zero, mul_comm 3 n, pow_mul]
    have h4_bent : (∑ b ∈ S, ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
        ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) ^ 3 := by
      rw [Finset.sum_congr rfl hterm4, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [h4_bent] at h4
    have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_R : (∑ c ∈ S, ∑ d : V, (diffCount F c d : ℝ) ^ 2) =
        ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) :=
      mul_left_cancel₀ (pow_ne_zero 2 hVpos.ne') (by linarith)
    have hlin_R : (∑ c ∈ S, ∑ d : V, (diffCount F c d : ℝ)) =
        ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
      have hc_sum : ∀ c : V, (∑ d : V, (diffCount F c d : ℝ)) = (Fintype.card V : ℝ) :=
        fun c ↦ by exact_mod_cast sum_diffCount F c
      simp_rw [hc_sum]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hterm_nn : ∀ c d : V, 0 ≤ (diffCount F c d : ℝ) ^ 2 - (diffCount F c d : ℝ) := by
      intro c d
      rcases (by omega : diffCount F c d = 0 ∨ 1 ≤ diffCount F c d) with h0 | h1
      · rw [h0]; norm_num
      · have h1R : (1 : ℝ) ≤ diffCount F c d := by exact_mod_cast h1
        nlinarith
    have hsub_zero :
        (∑ c ∈ S, ∑ d : V, ((diffCount F c d : ℝ) ^ 2 - (diffCount F c d : ℝ))) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [hsq_R, hlin_R, sub_self]
    refine le_antisymm ?_ (one_le_diffUniformity F)
    rw [diffUniformity_le_iff]
    intro a ha b
    have h0_a := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      Finset.sum_nonneg fun d _ ↦ hterm_nn c d).mp hsub_zero a
        (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
    have h0_ab := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hterm_nn a d).mp
      h0_a b (Finset.mem_univ b)
    by_contra hgt1
    have hge2 : (2 : ℝ) ≤ diffCount F a b := by exact_mod_cast (by omega : 2 ≤ diffCount F a b)
    nlinarith
  exact ⟨hp_gt2, hBent_F, hPlanar_F⟩

/-- Specialization of `isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two` to
`VecSpace p n`. -/
theorem isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two_vecSpace {p : ℕ}
    [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {F : VecSpace p n → VecSpace p n}
    (hplat : IsPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p n) F)
    (hdto1 : IsDToOne 2 F) :
    2 < p ∧
      IsBentVectorial (p := p) (vecDotPairing p n) (vecDotPairing p n) F ∧
      IsPlanar F :=
  isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two (vecDotPairing p n)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) (card_vecSpace p n) hn hplat hdto1

end PlateauedDToOneClassification

/-! ### Monomial Permutations, $d$-to-$1$ Monomials, and Plateauedness Constraints -/

section Monomials

/-- Necessary conditions on $\gcd(d, p^n - 1)$ for a monomial mapping $x \mapsto x^d$ ($d \ge 1$)
to be plateaued on $\mathbb{F}_{p^n}$ ($n \ge 1$). -/
theorem cor_monom {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    {n d : ℕ} (hcard : Fintype.card E = p ^ n) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hplat : IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) (fun x : E ↦ x ^ d)) :
    (Odd n → Nat.gcd d (p ^ n - 1) = 1 ∨ Nat.gcd d (p ^ n - 1) = 2) ∧
      (Even n → Nat.gcd d (p ^ n - 1) = 1 ∨ ∃ t : ℕ, Nat.gcd d (p ^ n - 1) = p ^ t + 1) ∧
      (Nat.gcd d (p ^ n - 1) = 2 → 2 < p) := by
  classical
  set g : ℕ := Nat.gcd d (p ^ n - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (p ^ n - 1) hd
  have hg_card : Nat.gcd d (Fintype.card E - 1) = g := by rw [hcard]
  rcases (by omega : g = 1 ∨ g = 2 ∨ 2 < g) with hg1 | hg2 | hg_gt2
  · exact ⟨fun _ ↦ Or.inl hg1, fun _ ↦ Or.inl hg1, fun h ↦ by omega⟩
  · have hdto1 : IsDToOne 2 (fun x : E ↦ x ^ d) := by
      have h := isDToOne_pow_of_one_lt_gcd (E := E) hd (by omega)
      rwa [hg_card, hg2] at h
    obtain ⟨hp2, _, _⟩ := isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two
      (tracePairing p E) (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h)
      hcard hn hplat hdto1
    exact ⟨fun _ ↦ Or.inr hg2, fun _ ↦ Or.inr ⟨0, by rw [hg2, pow_zero]⟩, fun _ ↦ hp2⟩
  · have hdto1 : IsDToOne g (fun x : E ↦ x ^ d) := by
      have h := isDToOne_pow_of_one_lt_gcd (E := E) hd (by omega)
      rwa [hg_card] at h
    obtain ⟨hEven_n, t, _, hg_eq, _⟩ := thm_platdto1_field hcard hn hplat hdto1 hg_gt2
    exact ⟨fun hOdd ↦ False.elim ((Nat.not_even_iff_odd.mpr hOdd) hEven_n),
      fun _ ↦ Or.inr ⟨t, hg_eq⟩, fun h ↦ by omega⟩

/-- Remark 5.3(b): if $G : E \to E$ is injective on the image of $x \mapsto x^k$ ($k \ge 1$),
$d = \gcd(k, p^n - 1) > 1$, and $x \mapsto G(x^k)$ is plateaued on $|E| = p^n$ ($n \ge 1$), then
either $d = 2$ (with $p > 2$ and $G(x^k)$ planar/bent) or $d = p^t + 1$ with $n$ even and
$t \mid n / 2$. -/
theorem cor_comp_pow_plateaued {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) E] {n k : ℕ} (hcard : Fintype.card E = p ^ n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hgcd : 1 < Nat.gcd k (p ^ n - 1)) {G : E → E}
    (hG : Set.InjOn G (Set.range (fun x : E ↦ x ^ k)))
    (hplat : IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) (fun x : E ↦ G (x ^ k))) :
    (Nat.gcd k (p ^ n - 1) = 2 →
        2 < p ∧
          IsBentVectorial (p := p) (tracePairing p E) (tracePairing p E) (fun x : E ↦ G (x ^ k)) ∧
          IsPlanar (fun x : E ↦ G (x ^ k))) ∧
      (2 < Nat.gcd k (p ^ n - 1) →
        Even n ∧ ∃ t : ℕ, 1 ≤ t ∧ Nat.gcd k (p ^ n - 1) = p ^ t + 1 ∧ t ∣ (n / 2)) := by
  have hdto1 : IsDToOne (Nat.gcd k (p ^ n - 1)) (fun x : E ↦ G (x ^ k)) := by
    have h := isDToOne_comp_pow_of_injOn hk (by rwa [hcard]) hG
    rwa [hcard] at h
  refine ⟨fun h2 ↦ ?_, fun hgt2 ↦ ?_⟩
  · rw [h2] at hdto1
    exact isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two (tracePairing p E)
      (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h) hcard hn hplat hdto1
  · obtain ⟨hEven, t, ht1, hd_eq, htdvd, _⟩ := thm_platdto1_field hcard hn hplat hdto1 hgt2
    exact ⟨hEven, t, ht1, hd_eq, htdvd⟩

end Monomials

/-! ### Differential Uniformity via the Walsh Fourth Moment -/

section DifferentialUniformity

attribute [local instance] neZero_p

/-- If the Walsh fourth moment of $F : V \to V$ ($|V| = p^n$, $n \ge 1$) equals
$(p^n - 1) p^{3n + t}$, then $F$ has differential uniformity at least $p^t$, with equality if and
only if $F$ is differentially at most two-valued with nonzero fiber count $p^t$. -/
theorem diffUniformity_of_sum_pow_four_walshTransform {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n t : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n) {F : V → V}
    (h4 : (∑ b ∈ Finset.univ.erase (0 : V), ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
      ((p : ℝ) ^ n - 1) * (p : ℝ) ^ (3 * n + t)) :
    p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔ IsDifferentialAtMostTwoValued (p ^ t) F) := by
  set S : Finset V := Finset.univ.erase 0
  have hpn_ge2 : 2 ≤ p ^ n :=
    le_trans (by simpa using hp.out.two_le) (Nat.pow_le_pow_right hp.out.pos hn)
  have h4_self := sum_pow_four_norm_walshTransform_self (p := p) BV hBV_right F
  rw [h4, hcard, Nat.cast_pow] at h4_self
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hsq_R : (∑ c ∈ S, ∑ d : V, (diffCount F c d : ℝ) ^ 2) =
      ((p : ℝ) ^ n - 1) * (p : ℝ) ^ (n + t) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * n) hp_pos.ne')
    have h2n : ((p : ℝ) ^ n) ^ 2 = (p : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hexp : (p : ℝ) ^ (2 * n) * (((p : ℝ) ^ n - 1) * (p : ℝ) ^ (n + t)) =
        ((p : ℝ) ^ n - 1) * (p : ℝ) ^ (3 * n + t) := by
      rw [show 3 * n + t = 2 * n + (n + t) by omega, pow_add]; ring
    change (p : ℝ) ^ (2 * n) * ∑ c ∈ S, ∑ d : V, (diffCount F c d : ℝ) ^ 2 = _
    rw [h2n] at h4_self
    change _ = (p : ℝ) ^ (2 * n) * ∑ c ∈ S, ∑ d : V, (diffCount F c d : ℝ) ^ 2 at h4_self
    linarith
  have hsq_N : (∑ c ∈ S, ∑ d : V, diffCount F c d ^ 2) = (p ^ n - 1) * p ^ (n + t) := by
    have hcast : (((∑ c ∈ S, ∑ d : V, diffCount F c d ^ 2 : ℕ)) : ℝ) =
        (((p ^ n - 1) * p ^ (n + t) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ n)]; exact hsq_R
    exact_mod_cast hcast
  have hlin_N : (∑ c ∈ S, ∑ d : V, diffCount F c d) = (p ^ n - 1) * p ^ n := by
    simp_rw [sum_diffCount F, hcard]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      hcard, smul_eq_mul]
  have hge_δ : p ^ t ≤ diffUniformity F := by
    set δ : ℕ := diffUniformity F
    have hle_sum : (∑ c ∈ S, ∑ d : V, diffCount F c d ^ 2) ≤
        δ * ∑ c ∈ S, ∑ d : V, diffCount F c d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (diffCount_le_diffUniformity F (Finset.mem_erase.mp hc).1 d)
    rw [hsq_N, hlin_N] at hle_sum
    have hmul_le : p ^ t * ((p ^ n - 1) * p ^ n) ≤ δ * ((p ^ n - 1) * p ^ n) := by
      rwa [show p ^ t * ((p ^ n - 1) * p ^ n) = (p ^ n - 1) * p ^ (n + t) by rw [pow_add]; ring]
    exact Nat.le_of_mul_le_mul_right hmul_le (Nat.mul_pos (by omega) (pow_pos hp.out.pos n))
  refine ⟨hge_δ, ⟨fun hδ ↦ ?_, fun htwo ↦ ?_⟩⟩
  · rw [isDifferentialAtMostTwoValued_iff]
    have hgap_sum :
        (∑ c ∈ S, ∑ d : V, diffCount F c d * (p ^ t - diffCount F c d)) = 0 := by
      have hadd :
          (∑ c ∈ S, ∑ d : V, diffCount F c d ^ 2) +
            (∑ c ∈ S, ∑ d : V, diffCount F c d * (p ^ t - diffCount F c d)) =
          p ^ t * ∑ c ∈ S, ∑ d : V, diffCount F c d := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hle : diffCount F c d ≤ p ^ t :=
          hδ ▸ diffCount_le_diffUniformity F (Finset.mem_erase.mp hc).1 d
        rw [sq, ← mul_add, Nat.add_sub_of_le hle, mul_comm]
      rw [hsq_N, hlin_N, show p ^ t * ((p ^ n - 1) * p ^ n) = (p ^ n - 1) * p ^ (n + t) by
        rw [pow_add]; ring] at hadd
      omega
    intro a ha b
    have h0_a := Finset.sum_eq_zero_iff.mp hgap_sum a
      (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
    have h0_ab := Finset.sum_eq_zero_iff.mp h0_a b (Finset.mem_univ b)
    have hle : diffCount F a b ≤ p ^ t := hδ ▸ diffCount_le_diffUniformity F ha b
    rcases Nat.mul_eq_zero.mp h0_ab with h0 | hsub0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · refine le_antisymm ((diffUniformity_le_iff F (p ^ t)).mpr fun a ha b ↦ ?_) hge_δ
    rcases (isDifferentialAtMostTwoValued_iff (p ^ t) F).mp htwo a ha b with h0 | hpt
    · omega
    · exact hpt.le

/-- Differential uniformity of a plateaued $(p^t + 1)$-to-$1$ function $F : V \to V$ ($|V| = p^n$,
$n \ge 1$): $\delta(F) \ge p^t$, with equality if and only if $F$ is differentially at most
two-valued with nonzero fiber count $p^t$. -/
theorem thm_diff {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] [DecidableEq V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n t : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n)
    {F : V → V} (hplat : IsPlateaued (p := p) BV BV F) (hdto1 : IsDToOne (p ^ t + 1) F) :
    p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔ IsDifferentialAtMostTwoValued (p ^ t) F) := by
  set S : Finset V := Finset.univ.erase 0
  have hS_card : S.card = p ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hpn_ge1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
  refine diffUniformity_of_sum_pow_four_walshTransform BV hBV_right hcard hn ?_
  change (∑ b ∈ S, ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) = _
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [pow_zero] at hdto1
    obtain ⟨_, hBent, _⟩ :=
      isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two BV hBV_right hcard hn hplat hdto1
    have hterm : ∀ b ∈ S,
        (∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) = (p : ℝ) ^ (3 * n + 0) := by
      intro b hb
      simp_rw [walshTransform_eq_scalarWalshTransform]
      have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
        ((isBentVectorial_iff BV BV F).mp hBent b (Finset.mem_erase.mp hb).1)
      exact sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar BV hBV_right hcard hs0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS_card, nsmul_eq_mul,
      Nat.cast_sub hpn_ge1, Nat.cast_pow, Nat.cast_one]
  · have hd_gt2 : 2 < p ^ t + 1 := by
      have : 2 ≤ p ^ t :=
        le_trans (by simpa using hp.out.two_le) (Nat.pow_le_pow_right hp.out.pos ht_pos)
      omega
    obtain ⟨_, t', _, ht'_eq, _, hB₀_card, hB₁_card, _⟩ :=
      thm_platdto1 BV hBV_right hcard hn hplat hdto1 hd_gt2
    have htt' : t = t' :=
      Nat.pow_right_injective hp.out.one_lt (Nat.add_right_cancel ht'_eq)
    subst htt'
    set B₀ : Finset V := bentComponentsFinset (p := p) BV BV F
    set B₁ : Finset V := tPlateauedComponentsFinset (p := p) BV BV (2 * t) F
    have hdisj : Disjoint B₀ B₁ := by
      rw [Finset.disjoint_left]
      intro b hb0 hb1
      have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
        ((mem_bentComponentsFinset BV BV F b).mp hb0).2
      have hs1 := ((mem_tPlateauedComponentsFinset BV BV (2 * t) F b).mp hb1).2
      have := isTPlateauedScalar_unique BV hBV_right hs0 hs1
      omega
    have hdvd_pn : p ^ t + 1 ∣ p ^ n - 1 := by
      have h := ((isDToOne_def (p ^ t + 1) F).mp hdto1).1
      rwa [hcard] at h
    set q : ℕ := (p ^ n - 1) / (p ^ t + 1)
    have hq_mul : (p ^ t + 1) * q = p ^ n - 1 := Nat.mul_div_cancel' hdvd_pn
    have hq_le : q ≤ p ^ n - 1 := by
      rw [← hq_mul]; exact le_trans (by omega) (Nat.mul_le_mul_right q (by omega : 1 ≤ p ^ t + 1))
    have hunion : B₀ ∪ B₁ = S := by
      refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_
      · rcases Finset.mem_union.mp hb with hb0 | hb1
        · exact Finset.mem_erase.mpr ⟨((mem_bentComponentsFinset BV BV F b).mp hb0).1,
            Finset.mem_univ b⟩
        · exact Finset.mem_erase.mpr ⟨((mem_tPlateauedComponentsFinset BV BV (2 * t) F b).mp hb1).1,
            Finset.mem_univ b⟩
      · rw [Finset.card_union_of_disjoint hdisj, hB₀_card, hB₁_card, hS_card]; omega
    have hsum0 : (∑ b ∈ B₀, ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
        (B₀.card : ℝ) * (p : ℝ) ^ (3 * n) := by
      have hterm : ∀ b ∈ B₀,
          (∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) = (p : ℝ) ^ (3 * n) := fun b hb0 ↦ by
        have hs0 := (isBentScalar_iff_isTPlateauedScalar_zero BV hBV_right _).mp
          ((mem_bentComponentsFinset BV BV F b).mp hb0).2
        simpa [walshTransform_eq_scalarWalshTransform] using
          sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar BV hBV_right hcard hs0
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsum1 : (∑ b ∈ B₁, ∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
        (B₁.card : ℝ) * (p : ℝ) ^ (3 * n + 2 * t) := by
      have hterm : ∀ b ∈ B₁, (∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) =
          (p : ℝ) ^ (3 * n + 2 * t) := fun b hb1 ↦ by
        have hs1 := ((mem_tPlateauedComponentsFinset BV BV (2 * t) F b).mp hb1).2
        simpa [walshTransform_eq_scalarWalshTransform] using
          sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar BV hBV_right hcard hs1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hB₀_q : B₀.card = p ^ t * q := by
      rw [hB₀_card]
      have : p ^ t * q + q = p ^ n - 1 := by linear_combination hq_mul
      omega
    rw [← hunion, Finset.sum_union hdisj, hsum0, hsum1, hB₀_q, hB₁_card]
    change ((p ^ t * q : ℕ) : ℝ) * (p : ℝ) ^ (3 * n) +
        (q : ℝ) * (p : ℝ) ^ (3 * n + 2 * t) = ((p : ℝ) ^ n - 1) * (p : ℝ) ^ (3 * n + t)
    have hpn_sub_R : (p : ℝ) ^ n - 1 = ((p : ℝ) ^ t + 1) * (q : ℝ) := by
      have hcast : (((p ^ n - 1 : ℕ)) : ℝ) = ((((p ^ t + 1) * q : ℕ)) : ℝ) := by rw [hq_mul]
      rw [Nat.cast_sub hpn_ge1, Nat.cast_pow, Nat.cast_one] at hcast
      push_cast at hcast; exact hcast
    rw [hpn_sub_R, Nat.cast_mul, Nat.cast_pow,
      show 3 * n + 2 * t = 3 * n + t + t by omega, pow_add (p : ℝ) (3 * n + t) t,
      pow_add (p : ℝ) (3 * n) t]
    ring

/-- Specialization of `thm_diff` to `VecSpace p n` with `vecDotPairing`. -/
theorem thm_diff_vecSpace {p : ℕ} [Fact p.Prime] {n t : ℕ} (hn : 1 ≤ n)
    {F : VecSpace p n → VecSpace p n}
    (hplat : IsPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p n) F)
    (hdto1 : IsDToOne (p ^ t + 1) F) :
    p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔ IsDifferentialAtMostTwoValued (p ^ t) F) :=
  thm_diff (vecDotPairing p n) (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h)
    (card_vecSpace p n) hn hplat hdto1

/-- Differential uniformity of a single-amplitude $t$-plateaued function $F : V \to V$
($|V| = p^n$, $n \ge 1$): $\delta(F) \ge p^t$, with equality if and only if $F$ is differentially
at most two-valued with nonzero fiber count $p^t$. -/
theorem thm_gcd1 {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] [DecidableEq V] (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n t : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n)
    {F : V → V} (htplat : IsTPlateaued (p := p) BV BV t F) :
    p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔ IsDifferentialAtMostTwoValued (p ^ t) F) := by
  refine diffUniformity_of_sum_pow_four_walshTransform BV hBV_right hcard hn ?_
  have hterm : ∀ b ∈ Finset.univ.erase (0 : V),
      (∑ a : V, ‖walshTransform (p := p) BV BV F b a‖ ^ 4) = (p : ℝ) ^ (3 * n + t) := by
    intro b hb
    have hs := (isTPlateaued_def BV BV t F ▸ htplat) b (Finset.mem_erase.mp hb).1
    simpa [walshTransform_eq_scalarWalshTransform] using
      sum_pow_four_norm_scalarWalshTransform_of_isTPlateauedScalar BV hBV_right hcard hs
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_pow n p hp.out.pos), Nat.cast_pow, Nat.cast_one]

/-- Specialization of `thm_gcd1` to `VecSpace p n` with `vecDotPairing`. -/
theorem thm_gcd1_vecSpace {p : ℕ} [Fact p.Prime] {n t : ℕ} (hn : 1 ≤ n)
    {F : VecSpace p n → VecSpace p n}
    (htplat : IsTPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p n) t F) :
    p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔ IsDifferentialAtMostTwoValued (p ^ t) F) :=
  thm_gcd1 (vecDotPairing p n) (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h)
    (card_vecSpace p n) hn htplat

/-- When $t > 0$, a $t$-plateaued function $F : V \to V$ ($|V| = p^n$, $n \ge 1$) has
$\delta(F) \ge p^t > 1$, and $\delta(F) = p^t$ holds if and only if $F$ is strictly differentially
two-valued in every nonzero direction $a \ne 0$ (both $0$ and $p^t$ occur as difference counts). -/
theorem thm_gcd1_pos_two_valued {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hBV_right : ∀ v : V, (∀ a : V, BV a v = 0) → v = 0)
    {n t : ℕ} (hcard : Fintype.card V = p ^ n) (hn : 1 ≤ n) (ht : 0 < t)
    {F : V → V} (htplat : IsTPlateaued (p := p) BV BV t F) :
    1 < diffUniformity F ∧ p ^ t ≤ diffUniformity F ∧
      (diffUniformity F = p ^ t ↔
        IsDifferentialAtMostTwoValued (p ^ t) F ∧
          ∀ a : V, a ≠ 0 →
            (∃ b : V, diffCount F a b = 0) ∧ (∃ b : V, diffCount F a b = p ^ t)) := by
  obtain ⟨hge, hiff⟩ := thm_gcd1 BV hBV_right hcard hn htplat
  have hpt_gt1 : 1 < p ^ t :=
    lt_of_lt_of_le (by rw [pow_one]; exact hp.out.one_lt) (Nat.pow_le_pow_right hp.out.pos ht)
  refine ⟨lt_of_lt_of_le hpt_gt1 hge, hge, ⟨fun hδ ↦ ?_, fun ⟨htwo, _⟩ ↦ hiff.mpr htwo⟩⟩
  have htwo := hiff.mp hδ
  refine ⟨htwo, fun a ha ↦ ⟨?_, ?_⟩⟩
  · by_contra! hall_ne0
    have hall_pt : ∀ b : V, diffCount F a b = p ^ t := fun b ↦
      ((isDifferentialAtMostTwoValued_iff (p ^ t) F).mp htwo a ha b).resolve_left (hall_ne0 b)
    have hsum := sum_diffCount F a
    simp_rw [hall_pt] at hsum
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hsum
    have : p ^ n * 1 < p ^ n * p ^ t := Nat.mul_lt_mul_of_pos_left hpt_gt1 (pow_pos hp.out.pos n)
    omega
  · by_contra! hall_ne_pt
    have hall_0 : ∀ b : V, diffCount F a b = 0 := fun b ↦
      ((isDifferentialAtMostTwoValued_iff (p ^ t) F).mp htwo a ha b).resolve_right (hall_ne_pt b)
    have hsum := sum_diffCount F a
    simp_rw [hall_0] at hsum
    rw [Finset.sum_const_zero, hcard] at hsum
    exact absurd hsum.symm (pow_pos hp.out.pos n).ne'

private lemma walshTransform_pow_of_coprime {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Fintype E] [Algebra (ZMod p) E] {d : ℕ} {b c : E} (hc : c ≠ 0) (hcd : c ^ d = b) (a : E) :
    walshTransform (p := p) (tracePairing p E) (tracePairing p E) (fun x ↦ x ^ d) b a =
      walshTransform (p := p) (tracePairing p E) (tracePairing p E)
        (fun x ↦ x ^ d) 1 (a * c⁻¹) := by
  simp only [walshTransform_def, tracePairing_apply]
  refine (Fintype.sum_bijective (fun y : E ↦ c⁻¹ * y)
    (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)).bijective
    (fun y ↦ ZMod.stdAddChar (Algebra.trace (ZMod p) E (1 * y ^ d) -
      Algebra.trace (ZMod p) E (a * c⁻¹ * y)))
    (fun x ↦ ZMod.stdAddChar (Algebra.trace (ZMod p) E (b * x ^ d) -
      Algebra.trace (ZMod p) E (a * x))) fun y ↦ ?_).symm
  have h1 : b * (c⁻¹ * y) ^ d = 1 * y ^ d := by
    rw [mul_pow, inv_pow, ← hcd, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc)]
  rw [h1, mul_assoc a c⁻¹ y]

/-- Every plateaued power permutation $x \mapsto x^d$ ($d \ge 1$, $\gcd(d, p^n - 1) = 1$) on a
finite field $E$ of size $p^n$ ($n \ge 1$) is single-amplitude $t$-plateaued for some $t > 0$,
and satisfies $\delta(F) \ge p^t$ with equality if and only if $F$ is differentially at most
two-valued. -/
theorem cor_monom_coprime_diffUniformity {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) E] {n d : ℕ} (hcard : Fintype.card E = p ^ n) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hcop : Nat.gcd d (p ^ n - 1) = 1)
    (hplat : IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) (fun x : E ↦ x ^ d)) :
    ∃ t : ℕ, 0 < t ∧
      IsTPlateaued (p := p) (tracePairing p E) (tracePairing p E) t (fun x : E ↦ x ^ d) ∧
      p ^ t ≤ diffUniformity (fun x : E ↦ x ^ d) ∧
      (diffUniformity (fun x : E ↦ x ^ d) = p ^ t ↔
        IsDifferentialAtMostTwoValued (p ^ t) (fun x : E ↦ x ^ d)) := by
  let F : E → E := fun x ↦ x ^ d
  have hbij : Function.Bijective F := bijective_pow_of_gcd_eq_one hd (by rwa [hcard])
  obtain ⟨t, ht1⟩ :=
    (isPlateaued_iff (tracePairing p E) (tracePairing p E) F).mp hplat 1 one_ne_zero
  have htplat : IsTPlateaued (p := p) (tracePairing p E) (tracePairing p E) t F := by
    rw [isTPlateaued_iff]
    intro b hb a
    obtain ⟨c, hc_eq⟩ := hbij.surjective b
    have hc_ne : c ≠ 0 := fun h0 ↦
      hb (by rw [h0] at hc_eq; simpa [F, zero_pow (by omega : d ≠ 0)] using hc_eq.symm)
    rw [walshTransform_pow_of_coprime hc_ne hc_eq a, walshTransform_eq_scalarWalshTransform]
    exact (isTPlateauedScalar_iff (tracePairing p E) t _).mp ht1 (a * c⁻¹)
  have hBal : IsBalanced F := by
    rw [isBalanced_def]
    refine ⟨dvd_rfl, fun β ↦ ?_⟩
    rw [Nat.div_self Fintype.card_pos, preimageCard_eq_card_filter]
    obtain ⟨x₀, hx₀⟩ := hbij.surjective β
    have hfilt : (Finset.univ.filter (fun x : E ↦ F x = β)) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx ↦ hbij.injective (hx.trans hx₀.symm), fun hx ↦ hx ▸ hx₀⟩
    rw [hfilt, Finset.card_singleton]
  have hW10 : walshTransform (p := p) (tracePairing p E) (tracePairing p E) F 1 0 = 0 :=
    (isBalanced_iff_walshTransform_zero (tracePairing p E) (tracePairing p E)
      (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h) F).mp hBal 1 one_ne_zero
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq0 : t = 0 := by omega
    subst ht_eq0
    have hBent1 := (isBentScalar_iff_isTPlateauedScalar_zero (tracePairing p E)
      (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h) _).mpr ht1
    have hnorm := (isBentScalar_iff (tracePairing p E) _).mp hBent1 0
    rw [← walshTransform_eq_scalarWalshTransform, hW10, norm_zero, sq, zero_mul] at hnorm
    linarith [show (0 : ℝ) < Fintype.card E from Nat.cast_pos.mpr Fintype.card_pos]
  obtain ⟨hge, hiff⟩ := thm_gcd1 (tracePairing p E)
    (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h) hcard hn htplat
  exact ⟨t, ht_pos, htplat, hge, hiff⟩

/-- Worked example after Theorem 5.5 (`REVISION3_publication.tex`): on $|E| = p^n$ ($n \ge 1$),
whenever $p^t + 1 \mid p^n - 1$, the monomial $F(x) = x^{p^t + 1}$ is quadratic, plateaued,
$(p^t + 1)$-to-$1$, achieves $\delta(F) = p^t$, and is differentially at most two-valued in
$\{0, p^t\}$. -/
theorem diffUniformity_pow_prime_pow_add_one {p : ℕ} [hp : Fact p.Prime]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {n t : ℕ} (hcard : Fintype.card E = p ^ n) (hn : 1 ≤ n)
    (hdvd : p ^ t + 1 ∣ p ^ n - 1) :
    let F : E → E := fun x ↦ x ^ (p ^ t + 1)
    IsQuadratic p F ∧
      IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) F ∧
      IsDToOne (p ^ t + 1) F ∧
      diffUniformity F = p ^ t ∧
      IsDifferentialAtMostTwoValued (p ^ t) F := by
  intro F
  have hchar : CharP E p :=
    (RingHom.charP_iff_charP (algebraMap (ZMod p) E) p).mp (ZMod.charP p)
  have hfrob_add : ∀ x y : E, (x + y) ^ (p ^ t) = x ^ (p ^ t) + y ^ (p ^ t) := fun x y ↦ by
    rw [add_pow_char_pow]
  have hfrob_smul : ∀ (r : ZMod p) (x : E), (r • x) ^ (p ^ t) = r • (x ^ (p ^ t)) :=
    fun r x ↦ by
      rw [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card_pow, Algebra.smul_def]
  have hdiff_eq : ∀ x a : E,
      F (x + a) - F x = (a * x ^ (p ^ t) + a ^ (p ^ t) * x) + a ^ (p ^ t + 1) := fun x a ↦ by
    dsimp [F]
    rw [pow_succ, pow_succ, hfrob_add]
    ring
  have hQuad : IsQuadratic p F := by
    rw [isQuadratic_iff]
    intro a
    refine (isAffine_iff p _).mpr ⟨
      { toFun := fun x ↦ a * x ^ (p ^ t) + a ^ (p ^ t) * x
        map_add' := fun x y ↦ by rw [hfrob_add]; ring
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, hfrob_smul, smul_add, mul_smul_comm] },
      a ^ (p ^ t + 1), fun x ↦ hdiff_eq x a⟩
  have hPlat : IsPlateaued (p := p) (tracePairing p E) (tracePairing p E) F :=
    hQuad.isPlateaued (tracePairing p E) (tracePairing p E)
  have hp_pow_ge2 : 2 ≤ p ^ n := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.out.two_le
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have hpn1_pos : 1 ≤ p ^ n - 1 := by omega
  have hgcd : Nat.gcd (p ^ t + 1) (Fintype.card E - 1) = p ^ t + 1 := by
    rw [hcard]
    exact Nat.gcd_eq_left hdvd
  have hpt1_gt1 : 1 < p ^ t + 1 := by
    have := Nat.one_le_pow t p hp.out.pos
    omega
  have hdto1 : IsDToOne (p ^ t + 1) F := by
    have h := isDToOne_pow_of_one_lt_gcd (E := E) (d := p ^ t + 1) (by omega)
      (by rwa [hgcd])
    rwa [hgcd] at h
  have hnt : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  have hle_δ : diffUniformity F ≤ p ^ t := by
    rw [diffUniformity_le_iff]
    intro a ha b
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero] at hdvd ⊢
      have hp_odd : p ≠ 2 := by
        rintro rfl
        obtain ⟨q, hq⟩ := hdvd
        have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        obtain ⟨r, hr⟩ := h2n
        omega
      have h2_ne : (2 : E) ≠ 0 := by
        intro h20
        have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using h20)
        have hple2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
        have hpge2 : 2 ≤ p := hp.out.two_le
        omega
      rw [diffCount_def]
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      rw [Finset.mem_filter] at hx₁ hx₂
      have heq := hx₁.2.trans hx₂.2.symm
      rw [hdiff_eq x₁ a, hdiff_eq x₂ a, pow_zero, pow_one] at heq
      have hsub : (2 * a) * (x₁ - x₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h2_ne ha))
    · have hpt_ge2 : 2 ≤ p ^ t := by
        calc
          2 ≤ p ^ 1 := by simpa using hp.out.two_le
          _ ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos ht_pos
      let Q : Polynomial E :=
        Polynomial.C a * Polynomial.X ^ (p ^ t) +
          Polynomial.C (a ^ (p ^ t)) * Polynomial.X ^ 1 +
          Polynomial.C (a ^ (p ^ t + 1) - b)
      have hQ_deg : Q.natDegree ≤ p ^ t :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_C_mul_X_pow_le a (p ^ t))
            ((Polynomial.natDegree_C_mul_X_pow_le (a ^ (p ^ t)) 1).trans (by omega))))
          (by simp))
      have hQ_ne : Q ≠ 0 := fun h0 ↦ ha <| by
        have hc : Q.coeff (p ^ t) = a := by
          dsimp only [Q]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_C]
          split_ifs <;> first | omega | ring
        simpa [h0] using hc.symm
      have hsub_roots : Finset.univ.filter (fun x : E ↦ F (x + a) - F x = b) ⊆
          Q.roots.toFinset := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        dsimp only [Q]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, pow_one]
        linear_combination (hdiff_eq x a).symm.trans hx.2
      rw [diffCount_def]
      exact (Finset.card_le_card hsub_roots).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg))
  obtain ⟨hge_δ, hiff⟩ := thm_diff (tracePairing p E)
    (fun _ h ↦ tracePairing_eq_zero_of_forall_right p E h) hcard hn hPlat hdto1
  have hδ_eq : diffUniformity F = p ^ t := le_antisymm hle_δ hge_δ
  exact ⟨hQuad, hPlat, hdto1, hδ_eq, hiff.mp hδ_eq⟩

end DifferentialUniformity

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma fact_prime_three_local : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] fact_prime_three_local

/-- Planar $2$-to-$1$ witness over $\mathbb{F}_3$ ($p = 3$, $n = 1$): $x \mapsto x^2$ on
`ZMod 3` is plateaued, $2$-to-$1$, vectorial bent, and planar with differential uniformity $1$. -/
theorem zmod_three_sq_planar_witness :
    let F : ZMod 3 → ZMod 3 := fun x ↦ x ^ 2
    IsPlateaued (p := 3) (tracePairing 3 (ZMod 3)) (tracePairing 3 (ZMod 3)) F ∧
      IsDToOne 2 F ∧
      IsBentVectorial (p := 3) (tracePairing 3 (ZMod 3)) (tracePairing 3 (ZMod 3)) F ∧
      IsPlanar F ∧
      diffUniformity F = 1 ∧
      IsDifferentialAtMostTwoValued 1 F := by
  intro F
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := ZMod.card 3
  obtain ⟨_, hplat, hdto1, hδ, htwo⟩ :=
    diffUniformity_pow_prime_pow_add_one (p := 3) (E := ZMod 3) (n := 1) (t := 0)
      hcard (by decide) (by decide)
  obtain ⟨_, hBent, hPlanar⟩ := isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two
    (tracePairing 3 (ZMod 3)) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 3 (ZMod 3) h)
    hcard (by decide) hplat (by simpa using hdto1)
  exact ⟨hplat, by simpa using hdto1, hBent, hPlanar, by simpa using hδ, by simpa using htwo⟩

/-- Odd-characteristic $4$-to-$1$ plateaued witness `normQuadVec32` on $\mathbb{F}_3^2$
($p = 3$, $n = 2$, $d = 3^1 + 1 = 4$): has $6$ bent components, $2$ nonzero $2$-plateaued
components, linearity $9$, differential uniformity $3$, and differentially at most two-valued
fibers in $\{0, 3\}$. -/
theorem normQuadVec32_platdto1_and_diff_witness :
    IsPlateaued (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2) normQuadVec32 ∧
      IsDToOne 4 normQuadVec32 ∧
      (bentComponentsFinset (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2)
        normQuadVec32).card = 6 ∧
      (tPlateauedComponentsFinset (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2)
        2 normQuadVec32).card = 2 ∧
      linearity (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2) normQuadVec32 = 9 ∧
      diffUniformity normQuadVec32 = 3 ∧
      IsDifferentialAtMostTwoValued 3 normQuadVec32 := by
  obtain ⟨hplat, hdto1, _, _, _⟩ := normQuadVec32_plateaued_dToOne_witness
  obtain ⟨_, t, _, ht_eq, _, hB₀, hB₁, hlin⟩ :=
    thm_platdto1_vecSpace (p := 3) (n := 2) (d := 4) (by decide) hplat hdto1 (by decide)
  have ht1 : t = 1 :=
    Nat.pow_right_injective (by decide : 1 < 3) (by omega : 3 ^ 1 = 3 ^ t).symm
  subst ht1
  norm_num at hB₀ hB₁ hlin
  have htwo : IsDifferentialAtMostTwoValued 3 normQuadVec32 := by
    simp only [isDifferentialAtMostTwoValued_iff, diffCount_def, normQuadVec32_apply]
    decide
  have hδ : diffUniformity normQuadVec32 = 3 := by
    have hdiff := thm_diff_vecSpace (p := 3) (n := 2) (t := 1) (by decide) hplat
      (by simpa using hdto1)
    simpa using hdiff.2.mpr htwo
  exact ⟨hplat, hdto1, hB₀, hB₁, hlin, hδ, htwo⟩

/-- Power-permutation witness $x \mapsto x^3$ on $\mathbb{F}_{2^3}$ (`GaloisField 2 3`, $p = 2$,
$n = 3$, $\gcd(3, 2^3 - 1) = 1$): $F$ is a $1$-plateaued permutation with differential uniformity
$2$ and strictly two-valued difference counts in $\{0, 2\}$. -/
theorem galoisField_two_three_cube_witness :
    ∃ (_ : Fintype (GaloisField 2 3)) (_ : DecidableEq (GaloisField 2 3)),
      let E := GaloisField 2 3
      let F : E → E := fun x ↦ x ^ 3
      Fintype.card E = 2 ^ 3 ∧
        Nat.gcd 3 (2 ^ 3 - 1) = 1 ∧
        Function.Bijective F ∧
        IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 E) 1 F ∧
        diffUniformity F = 2 ∧
        IsDifferentialAtMostTwoValued 2 F := by
  let instF : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let instD : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
  refine ⟨instF, instD, ?_⟩
  let E := GaloisField 2 3
  let F : E → E := fun x ↦ x ^ 3
  have hcard : Fintype.card E = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  have hgcd : Nat.gcd 3 (2 ^ 3 - 1) = 1 := by decide
  have hbij : Function.Bijective F :=
    bijective_pow_of_gcd_eq_one (by decide : 1 ≤ 3) (by rw [hcard]; exact hgcd)
  have htwo_zero : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hadd_self : ∀ z : E, z + z = 0 := fun z ↦ by linear_combination z * htwo_zero
  have hsub_eq_add : ∀ y z : E, y - z = y + z := fun y z ↦ by
    rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (hadd_self z)]
  have hsq_add : ∀ y z : E, (y + z) ^ 2 = y ^ 2 + z ^ 2 := fun y z ↦ by
    linear_combination y * z * htwo_zero
  have hcube_diff : ∀ y u : E, (y + u) ^ 3 - y ^ 3 = u * y ^ 2 + u ^ 2 * y + u ^ 3 := fun y u ↦ by
    rw [hsub_eq_add]; linear_combination (y ^ 3 + y ^ 2 * u + y * u ^ 2) * htwo_zero
  let frobHom : E →ₐ[ZMod 2] E :=
    { toFun := fun z ↦ z ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2
      map_zero' := zero_pow two_ne_zero
      map_add' := hsq_add
      commutes' := fun c ↦ by
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl | rfl <;> simp }
  let frobEquiv : E ≃ₐ[ZMod 2] E :=
    AlgEquiv.ofBijective frobHom
      (Finite.injective_iff_bijective.mp frobHom.toRingHom.injective)
  have htr_sq : ∀ z : E, Algebra.trace (ZMod 2) E (z ^ 2) = Algebra.trace (ZMod 2) E z :=
    fun z ↦ Algebra.trace_eq_of_algEquiv frobEquiv z
  have htr_uy2 : ∀ u y : E,
      Algebra.trace (ZMod 2) E (u * y ^ 2) = Algebra.trace (ZMod 2) E (u ^ 4 * y) := fun u y ↦ by
    have hy8 : y ^ 8 = y := by have h := FiniteField.pow_card y; rw [hcard] at h; exact h
    calc
      Algebra.trace (ZMod 2) E (u * y ^ 2) =
          Algebra.trace (ZMod 2) E (((u * y ^ 2) ^ 2) ^ 2) := by rw [htr_sq, htr_sq]
      _ = Algebra.trace (ZMod 2) E (u ^ 4 * y ^ 8) := by ring_nf
      _ = Algebra.trace (ZMod 2) E (u ^ 4 * y) := by rw [hy8]
  have htr_one : Algebra.trace (ZMod 2) E 1 = 1 := by
    have h := Algebra.trace_algebraMap (R := ZMod 2) (S := E) 1
    rw [map_one, finrank_eq_of_card_eq_pow 2 E hcard] at h
    exact h.trans (by decide : (3 : ℕ) • (1 : ZMod 2) = 1)
  have hchar_two : ∀ z : ZMod 2,
      ZMod.stdAddChar (N := 2) z = if z = 0 then (1 : ℂ) else -1 := fun z ↦ by
    rcases (by revert z; decide : z = 0 ∨ z = 1) with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte]
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  have ht1_comp : IsTPlateauedScalar (p := 2) (tracePairing 2 E) 1
      (fun x ↦ tracePairing 2 E 1 (F x)) := by
    rw [isTPlateauedScalar_iff]; intro a
    have hC : ((‖scalarWalshTransform (p := 2) (tracePairing 2 E)
        (fun x ↦ tracePairing 2 E 1 (F x)) a‖ ^ 2 : ℝ) : ℂ) =
        8 * (1 - ZMod.stdAddChar (N := 2) (tracePairing 2 E a 1)) := by
      rw [normSq_scalarWalshTransform_eq_sum_shift (p := 2)]
      have hrad : ∀ u : E, u ^ 4 + u ^ 2 = 0 ↔ u = 0 ∨ u = 1 := fun u ↦ by
        have hfac : u ^ 4 + u ^ 2 = (u * (u + 1)) ^ 2 := by linear_combination -u ^ 3 * htwo_zero
        rw [hfac, pow_eq_zero_iff two_ne_zero, mul_eq_zero, ← hsub_eq_add, sub_eq_zero]
      have hinner : ∀ u : E,
          (∑ y : E, ZMod.stdAddChar (N := 2)
            (tracePairing 2 E 1 (F (y + u)) - tracePairing 2 E 1 (F y))) =
            if u = 0 ∨ u = 1 then
              (8 : ℂ) * ZMod.stdAddChar (N := 2) (tracePairing 2 E 1 (F u))
            else 0 := fun u ↦ by
        have hdiff : ∀ y : E,
            tracePairing 2 E 1 (F (y + u)) - tracePairing 2 E 1 (F y) =
              tracePairing 2 E 1 (F u) + tracePairing 2 E (u ^ 4 + u ^ 2) y := fun y ↦ by
          simp only [tracePairing_apply, one_mul, F]
          rw [← map_sub, hcube_diff, map_add, map_add, htr_uy2, ← map_add, add_mul]; ring
        simp_rw [hdiff, AddChar.map_add_eq_mul, ← Finset.mul_sum,
          sum_stdAddChar_tracePairing (p := 2) E (u ^ 4 + u ^ 2), hcard, hrad]
        split_ifs <;> norm_num; ring
      have hpair : (Finset.univ.filter (fun u : E ↦ u = 0 ∨ u = 1)) = {0, 1} := by ext u; simp
      simp_rw [hinner, ite_mul, zero_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hpair, Finset.sum_pair zero_ne_one]
      simp only [map_zero, neg_zero, AddChar.map_zero_eq_one, F, zero_pow (by decide : 3 ≠ 0),
        one_pow, tracePairing_apply, mul_one, htr_one]
      have hneg_tr : -Algebra.trace (ZMod 2) E a = Algebra.trace (ZMod 2) E a := by
        rcases (by generalize Algebra.trace (ZMod 2) E a = v; revert v; decide :
            Algebra.trace (ZMod 2) E a = 0 ∨ Algebra.trace (ZMod 2) E a = 1) with h0 | h1
        · simp [h0]
        · rw [h1]; decide
      rw [hneg_tr, hchar_two 1]; simp only [one_ne_zero, ↓reduceIte]; ring
    have hv : tracePairing 2 E a 1 = 0 ∨ tracePairing 2 E a 1 = 1 := by
      generalize tracePairing 2 E a 1 = v; revert v; decide
    rcases hv with h0 | h1
    · left
      rw [h0, AddChar.map_zero_eq_one, sub_self, mul_zero] at hC; exact_mod_cast hC
    · right
      rw [h1, hchar_two 1] at hC; simp only [one_ne_zero, ↓reduceIte] at hC
      have hR : ‖scalarWalshTransform (p := 2) (tracePairing 2 E)
          (fun x ↦ tracePairing 2 E 1 (F x)) a‖ ^ 2 = 16 := by
        rw [show (8 : ℂ) * (1 - -1) = (16 : ℂ) by norm_num] at hC; exact_mod_cast hC
      rw [hR, hcard]; norm_num
  have htplat : IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 E) 1 F := by
    rw [isTPlateaued_iff]
    intro b hb a
    obtain ⟨c, hc_eq⟩ := hbij.surjective b
    have hc_ne : c ≠ 0 := fun h0 ↦
      hb (by rw [h0] at hc_eq; simpa [F, zero_pow (by decide : 3 ≠ 0)] using hc_eq.symm)
    rw [walshTransform_pow_of_coprime hc_ne hc_eq a, walshTransform_eq_scalarWalshTransform]
    exact (isTPlateauedScalar_iff (tracePairing 2 E) 1 _).mp ht1_comp (a * c⁻¹)
  have htwo_val : IsDifferentialAtMostTwoValued 2 F := by
    rw [isDifferentialAtMostTwoValued_iff]
    intro a ha b
    by_cases hex : ∃ x : E, F (x + a) - F x = b
    · right
      obtain ⟨x₀, hx₀⟩ := hex
      rw [diffCount_def]
      have hx₀_ne : x₀ ≠ x₀ + a := fun heq ↦ ha (by linear_combination -heq)
      have hfilt : (Finset.univ.filter (fun x : E ↦ F (x + a) - F x = b)) = {x₀, x₀ + a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, F]
        have hquad : ((x + a) ^ 3 - x ^ 3) - ((x₀ + a) ^ 3 - x₀ ^ 3) =
            a * (x - x₀) * (x - (x₀ + a)) := by
          rw [hcube_diff x a, hcube_diff x₀ a, hsub_eq_add, hsub_eq_add x x₀,
            hsub_eq_add x (x₀ + a)]
          linear_combination (a ^ 3 - a * x * x₀) * htwo_zero
        refine ⟨fun hx ↦ ?_, ?_⟩
        · have h0 : a * (x - x₀) * (x - (x₀ + a)) = 0 := by rw [← hquad, hx, hx₀, sub_self]
          rcases mul_eq_zero.mp h0 with hax0 | hx1
          · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hax0).resolve_left ha))
          · exact Or.inr (sub_eq_zero.mp hx1)
        · rintro (rfl | rfl)
          · exact hx₀
          · have h0 : ((x₀ + a + a) ^ 3 - (x₀ + a) ^ 3) - ((x₀ + a) ^ 3 - x₀ ^ 3) = 0 := by
              rw [hquad, sub_self, mul_zero]
            exact sub_eq_zero.mp h0 ▸ hx₀
      rw [hfilt, Finset.card_pair hx₀_ne]
    · left; rw [diffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx ↦ hex ⟨x, hx⟩
  obtain ⟨_, hiff⟩ := thm_gcd1 (tracePairing 2 E)
    (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 E h) hcard (by decide) htplat
  exact ⟨hcard, hgcd, hbij, htplat, (by simpa using hiff.mpr htwo_val), htwo_val⟩

end Witnesses

end Papers.arxiv_2410_00611
