module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.SL2Sylow

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Explicit $\mathbb{Z}_p$-Lifting of $V_{p-2}(p)$ for Odd Primes

Constructs an explicit $\mathbb{Z}_p$-lattice of rank $p - 1$ lifting $V_{p-2}(p)|_B$ over the
lower-triangular Borel subgroup $B = N_{\mathrm{SL}_2(p)}(S)$ for odd primes $p$, and deduces
via `Corollary \label{CorGreen}` that $V_{p-2}(p)$ lifts to $\mathbb{Z}_p$, $\mathbb{Q}_p$, and
$\mathbb{Z}/p^s\mathbb{Z}$ (`Proposition \label{the harder calculation}`).

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadicInt_polyRepFp_sub_two`,
  `Papers.arxiv_2411_16379.liftsToPadic_polyRepFp_sub_two`,
  `Papers.arxiv_2411_16379.liftsModPow_polyRepFp_sub_two`: positive lifting of $V_{p-2}(p)$
  for odd primes $p$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4, line 414 (`\label{the harder
  calculation}`, $r = 1$ positive case).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

section OddPrimeSubTwoLift

private noncomputable def borelUnitA {p : ℕ} [Fact p.Prime] (g : borelSL p 1) : (ZMod p)ˣ :=
  Units.mk0 (GaloisField.equivZmodP p (g.1.1 0 0)) <| by
    intro h0
    have ha0 : g.1.1 0 0 = 0 := (GaloisField.equivZmodP p).injective (by simpa using h0)
    have hdet := g.1.2
    rw [Matrix.det_fin_two, ha0, (mem_borelSL_iff g.1).mp g.2, zero_mul, zero_mul, sub_zero]
      at hdet
    exact zero_ne_one hdet

private lemma borelUnitA_one {p : ℕ} [Fact p.Prime] : borelUnitA (1 : borelSL p 1) = 1 := by
  ext; simp [borelUnitA]

private lemma borelUnitA_mul {p : ℕ} [Fact p.Prime] (g₁ g₂ : borelSL p 1) :
    borelUnitA (g₁ * g₂) = borelUnitA g₁ * borelUnitA g₂ := by
  ext
  change GaloisField.equivZmodP p ((g₁.1 * g₂.1).1 0 0) =
    GaloisField.equivZmodP p (g₁.1.1 0 0) * GaloisField.equivZmodP p (g₂.1.1 0 0)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    (mem_borelSL_iff g₁.1).mp g₁.2, zero_mul, add_zero, map_mul]

private noncomputable def borelAff {p : ℕ} [Fact p.Prime] (g : borelSL p 1) (t : ZMod p) :
    ZMod p :=
  ((borelUnitA g)⁻¹).1 ^ 2 * t - GaloisField.equivZmodP p (g.1.1 1 0) * ((borelUnitA g)⁻¹).1

private lemma borelAff_one {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    borelAff (1 : borelSL p 1) t = t := by
  simp [borelAff, borelUnitA_one]

private lemma borelAff_mul {p : ℕ} [Fact p.Prime] (g₁ g₂ : borelSL p 1) (t : ZMod p) :
    borelAff (g₁ * g₂) t = borelAff g₁ (borelAff g₂ t) := by
  let eF := GaloisField.equivZmodP p
  have ha1 : eF (g₁.1.1 0 0) = (borelUnitA g₁).1 := rfl
  have ha2 : eF (g₂.1.1 0 0) = (borelUnitA g₂).1 := rfl
  have hdet1 : g₁.1.1 0 0 * g₁.1.1 1 1 = 1 := by
    have hd := g₁.1.2
    rw [Matrix.det_fin_two, (mem_borelSL_iff g₁.1).mp g₁.2, zero_mul, sub_zero] at hd
    exact hd
  have hd1 : eF (g₁.1.1 1 1) = ((borelUnitA g₁)⁻¹).1 := by
    apply mul_left_cancel₀ (borelUnitA g₁).ne_zero
    rw [← ha1, ← map_mul, hdet1, map_one]
    exact (Units.mul_inv (borelUnitA g₁)).symm
  have hc : GaloisField.equivZmodP p ((g₁ * g₂).1.1 1 0) =
      eF (g₁.1.1 1 0) * (borelUnitA g₂).1 +
        ((borelUnitA g₁)⁻¹).1 * eF (g₂.1.1 1 0) := by
    change eF ((g₁.1 * g₂.1).1 1 0) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
      map_mul, ha2, hd1]
  simp only [borelAff, borelUnitA_mul, mul_inv, Units.val_mul]
  rw [hc]
  have hinv2 : (borelUnitA g₂).1 * ((borelUnitA g₂)⁻¹).1 = 1 := Units.mul_inv _
  linear_combination -(eF (g₁.1.1 1 0) * ((borelUnitA g₁)⁻¹).1) * hinv2

private lemma borelAff_bijective {p : ℕ} [Fact p.Prime] (g : borelSL p 1) :
    Function.Bijective (borelAff g) := by
  have hinj : Function.Injective (borelAff g) := fun x y hxy ↦ by
    have hsub := sub_eq_zero.mpr hxy
    simp only [borelAff] at hsub
    have hmul : ((borelUnitA g)⁻¹).1 ^ 2 * (x - y) = 0 := by linear_combination hsub
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (borelUnitA g)⁻¹.ne_zero))
  exact Finite.injective_iff_bijective.mp hinj

private lemma linear_combo_isHomogeneous {F : Type*} [Field F] (a : F) (d : ℕ) :
    ((a • (X 0 : MvPolynomial (Fin 2) F) + X 1) ^ d).IsHomogeneous d := by
  have h1 : (a • (X 0 : MvPolynomial (Fin 2) F) + X 1).IsHomogeneous 1 := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_C_mul_X a (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X F 1)
  simpa only [one_mul] using h1.pow d

private lemma borel_polyRep_linear (p : ℕ) [hp : Fact p.Prime] (g : borelSL p 1) (t : ZMod p) :
    polyRep p 1 (p - 2) g.1
        ⟨((algebraMap (ZMod p) (GaloisField p 1) t) • X 0 + X 1) ^ (p - 2),
          linear_combo_isHomogeneous _ (p - 2)⟩ =
      ((borelUnitA g)⁻¹).1 •
        ⟨((algebraMap (ZMod p) (GaloisField p 1) (borelAff g t)) • X 0 + X 1) ^ (p - 2),
          linear_combo_isHomogeneous _ (p - 2)⟩ := by
  let F := GaloisField p 1
  let eF := GaloisField.equivZmodP p
  have hinv_mat : ((g.1)⁻¹).1 = !![g.1.1 1 1, 0; -g.1.1 1 0, g.1.1 0 0] := by
    have h0 : ((g.1)⁻¹).1 = !![g.1.1 1 1, -g.1.1 0 1; -g.1.1 1 0, g.1.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
    rw [h0, (mem_borelSL_iff g.1).mp g.2, neg_zero]
  have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
    have hd := g.1.2
    rw [Matrix.det_fin_two, (mem_borelSL_iff g.1).mp g.2, zero_mul, sub_zero] at hd
    exact hd
  have ha_eq : g.1.1 0 0 = algebraMap (ZMod p) F (borelUnitA g).1 := by
    change g.1.1 0 0 = algebraMap (ZMod p) F (eF (g.1.1 0 0))
    exact (eF.injective (eF.commutes _)).symm
  have ha_inv_eq : g.1.1 1 1 = algebraMap (ZMod p) F ((borelUnitA g)⁻¹).1 := by
    apply mul_left_cancel₀ (show g.1.1 0 0 ≠ 0 from left_ne_zero_of_mul_eq_one hdet)
    rw [hdet, ha_eq, ← map_mul, Units.mul_inv, map_one]
  have hc_eq : g.1.1 1 0 = algebraMap (ZMod p) F (GaloisField.equivZmodP p (g.1.1 1 0)) :=
    (eF.injective (eF.commutes _)).symm
  have ha_pow : (g.1.1 0 0) ^ (p - 2) = g.1.1 1 1 := by
    have hpow : (borelUnitA g).1 ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (borelUnitA g).ne_zero
    have hmul : (borelUnitA g).1 ^ (p - 2) * (borelUnitA g).1 = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega]
      exact hpow
    have hmulF : (g.1.1 0 0) ^ (p - 2) * g.1.1 0 0 = 1 := by
      rw [ha_eq, ← map_pow, ← map_mul, hmul, map_one]
    apply mul_right_cancel₀ (show g.1.1 0 0 ≠ 0 from left_ne_zero_of_mul_eq_one hdet)
    rw [hmulF, mul_comm (g.1.1 1 1), hdet]
  apply Subtype.ext
  rw [polyRep_apply_val, ← algebraMap_smul F ((borelUnitA g)⁻¹).1, SetLike.val_smul,
    map_pow, map_add, AlgHom.map_smul_of_tower, polyAlgHom_X_zero, polyAlgHom_X_one, hinv_mat]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
  rw [show algebraMap (ZMod p) F t • g.1.1 1 1 • (X 0 : MvPolynomial (Fin 2) F) +
      ((-g.1.1 1 0) • X 0 + g.1.1 0 0 • X 1) =
      g.1.1 0 0 • (algebraMap (ZMod p) F (borelAff g t) • X 0 + X 1) by
    simp only [borelAff, map_sub, map_mul, map_pow, ← ha_inv_eq, ← hc_eq,
      MvPolynomial.smul_eq_C_mul]
    have h01 : (C (g.1.1 0 0) : MvPolynomial (Fin 2) F) * C (g.1.1 1 1) = 1 := by
      rw [← MvPolynomial.C_mul, hdet, MvPolynomial.C_1]
    rw [map_neg]
    calc C (algebraMap (ZMod p) F t) * (C (g.1.1 1 1) * (X 0 : MvPolynomial (Fin 2) F)) +
          (-C (g.1.1 1 0) * X 0 + C (g.1.1 0 0) * X 1)
        = (C (g.1.1 0 0) * C (g.1.1 1 1)) * (C (g.1.1 1 1) * C (algebraMap (ZMod p) F t) -
            C (g.1.1 1 0)) * X 0 + C (g.1.1 0 0) * X 1 := by
          rw [h01]; ring
      _ = C (g.1.1 0 0) * ((C (g.1.1 1 1) ^ 2 * C (algebraMap (ZMod p) F t) -
            C (g.1.1 1 0) * C (g.1.1 1 1)) * X 0 + X 1) := by ring]
  rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← MvPolynomial.C_pow, ha_pow, ha_inv_eq,
    ← MvPolynomial.smul_eq_C_mul]

/-- **Proposition (`\label{the harder calculation}`, `LiftingRepresentations.tex`, lines
382--415, $r = 1$ positive direction)**: for every odd prime $p$, $V_{p-2}(p)$ lifts to
$\mathbb{Z}_p \mathrm{SL}_2(p)$. -/
theorem liftsToPadicInt_polyRepFp_sub_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    LiftsToPadicInt p (polyRepFp p 1 (p - 2)) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  let B := borelSL p 1
  let F := GaloisField p 1
  let eF := GaloisField.equivZmodP p
  let W := (ZMod p)ˣ → ℤ_[p]
  let δ₀ : ZMod p → W := fun t ↦ if h : t = 0 then -(fun _ ↦ 1) else Pi.single (Units.mk0 t h) 1
  have hδ_unit : ∀ u : (ZMod p)ˣ, δ₀ u.1 = Pi.single u (1 : ℤ_[p]) := fun u ↦ by
    simp only [δ₀, dite_eq_right (fun h ↦ absurd h u.ne_zero)]; congr 1; exact Units.ext rfl
  have hδ_sum : ∑ t : ZMod p, δ₀ t = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : δ₀ 0 = -(fun _ : (ZMod p)ˣ ↦ (1 : ℤ_[p])) := by simp [δ₀]
    have hrest : ∑ t ∈ Finset.univ.erase (0 : ZMod p), δ₀ t = fun _ ↦ 1 := by
      have hsum_u : ∑ u : (ZMod p)ˣ, Pi.single u (1 : ℤ_[p]) = fun _ ↦ 1 := by
        ext v; simp [Finset.sum_apply, Pi.single_apply]
      rw [← hsum_u]
      symm
      refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun u₁ _ u₂ _ h ↦ Units.ext h)
        (fun t ht ↦ ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ (hδ_unit u).symm)
    rw [h0, hrest, neg_add_cancel]
  let ρW_lin : B → W →ₗ[ℤ_[p]] W := fun g ↦
    { toFun := fun f ↦ ∑ u : (ZMod p)ˣ,
        (f u * ((zmodTeichmuller p (borelUnitA g))⁻¹ : ℤ_[p]ˣ).1) • δ₀ (borelAff g u.1)
      map_add' := fun f₁ f₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Pi.add_apply, add_mul, add_smul]
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        change (r * f u) * _ = _
        ring }
  have hρ_single : ∀ (g : B) (u : (ZMod p)ˣ),
      ρW_lin g (Pi.single u (1 : ℤ_[p])) =
        ((zmodTeichmuller p (borelUnitA g))⁻¹ : ℤ_[p]ˣ).1 • δ₀ (borelAff g u.1) := fun g u ↦ by
    dsimp only [ρW_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have h_all_δ : ∀ (g : B),
      (∑ u : (ZMod p)ˣ, δ₀ (borelAff g u.1)) = -δ₀ (borelAff g 0) := fun g ↦ by
    have hsum_aff : ∑ x : ZMod p, δ₀ (borelAff g x) = 0 := by
      rw [Fintype.sum_bijective (borelAff g) (borelAff_bijective g) _ δ₀ (fun _ ↦ rfl), hδ_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hsum_aff
    have h1 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), δ₀ (borelAff g x) =
        ∑ u : (ZMod p)ˣ, δ₀ (borelAff g u.1) := by
      symm
      refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun u₁ _ u₂ _ h ↦ Units.ext h)
        (fun t ht ↦ ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [h1] at hsum_aff
    exact eq_neg_of_add_eq_zero_right hsum_aff
  have hρ_δ0 : ∀ (g : B),
      ρW_lin g (δ₀ 0) = ((zmodTeichmuller p (borelUnitA g))⁻¹ : ℤ_[p]ˣ).1 • δ₀ (borelAff g 0) := by
    intro g
    have h0 : δ₀ 0 = -∑ u : (ZMod p)ˣ, Pi.single u (1 : ℤ_[p]) := by
      simp only [δ₀]
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    rw [h0, map_neg, map_sum]
    simp_rw [hρ_single, ← Finset.smul_sum, h_all_δ, smul_neg, neg_neg]
  have hf_span : ∀ f : W, f = ∑ u : (ZMod p)ˣ, f u • Pi.single u (1 : ℤ_[p]) := fun f ↦ by
    ext v; simp [Finset.sum_apply, Pi.single_apply]
  let ρW : Representation ℤ_[p] B W :=
    { toFun := ρW_lin
      map_one' := by
        apply LinearMap.ext; intro f
        conv_lhs => rw [hf_span f]
        rw [map_sum]
        simp_rw [map_smul, hρ_single, borelUnitA_one, map_one, inv_one, Units.val_one, one_smul,
          borelAff_one, hδ_unit]
        exact (hf_span f).symm
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro f
        conv_lhs => rw [hf_span f]
        conv_rhs => rw [mul_apply_eq_comp, hf_span f]
        simp only [map_sum, map_smul, hρ_single]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hstep : ρW_lin g₁ (δ₀ (borelAff g₂ u.1)) =
            ((zmodTeichmuller p (borelUnitA g₁))⁻¹ : ℤ_[p]ˣ).1 •
              δ₀ (borelAff g₁ (borelAff g₂ u.1)) := by
          by_cases hz : borelAff g₂ u.1 = 0
          · rw [hz]; exact hρ_δ0 g₁
          · obtain ⟨v, hv⟩ : ∃ v : (ZMod p)ˣ, (v : ZMod p) = borelAff g₂ u.1 :=
              ⟨Units.mk0 _ hz, rfl⟩
            rw [← hv, hδ_unit, hρ_single]
        rw [hstep, borelAff_mul, borelUnitA_mul, map_mul, mul_inv, Units.val_mul]
        congr 1; rw [← mul_smul, mul_comm] }
  let φPoly : ZMod p → PolySpace p 1 (p - 2) := fun t ↦
    ⟨((algebraMap (ZMod p) F t) • X 0 + X 1) ^ (p - 2),
      linear_combo_isHomogeneous _ (p - 2)⟩
  have hφ_sum : ∑ t : ZMod p, φPoly t = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    have hbin : ∀ t : ZMod p, (φPoly t).1 = ∑ k ∈ Finset.range (p - 1),
        (t ^ k) • (C ((Nat.choose (p - 2) k : ℕ) : F) * X 0 ^ k * X 1 ^ (p - 2 - k)) := by
      intro t
      dsimp only [φPoly]
      rw [MvPolynomial.smul_eq_C_mul, add_pow, show p - 2 + 1 = p - 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mul_pow, ← MvPolynomial.C_pow, ← map_pow (algebraMap (ZMod p) F),
        MvPolynomial.C_eq_natCast, ← algebraMap_smul F (t ^ k), MvPolynomial.smul_eq_C_mul]
      ring
    simp_rw [hbin]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < p - 1 := Finset.mem_range.mp hk
    rw [← Finset.sum_smul, FiniteField.sum_pow_lt_card_sub_one (ZMod p) k
      (by rw [ZMod.card]; exact hk'), zero_smul]
  let Φ₀ : W →+ PolySpace p 1 (p - 2) :=
    { toFun := fun f ↦ ∑ u : (ZMod p)ˣ, PadicInt.toZMod (f u) • φPoly u.1
      map_zero' := Finset.sum_eq_zero fun u _ ↦ by
        change PadicInt.toZMod (0 : ℤ_[p]) • φPoly u.1 = 0
        rw [map_zero, zero_smul]
      map_add' := fun f₁ f₂ ↦ by
        change (∑ u : (ZMod p)ˣ, PadicInt.toZMod (f₁ u + f₂ u) • φPoly u.1) = _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_add, add_smul] }
  have hΦ₀_single : ∀ u : (ZMod p)ˣ, Φ₀ (Pi.single u (1 : ℤ_[p])) = φPoly u.1 := fun u ↦ by
    dsimp only [Φ₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hΦ₀_δ0 : Φ₀ (δ₀ 0) = φPoly 0 := by
    have h0 : δ₀ 0 = -(fun _ ↦ (1 : ℤ_[p])) := by simp [δ₀]
    rw [h0]
    change ∑ u : (ZMod p)ˣ, PadicInt.toZMod (-1 : ℤ_[p]) • φPoly u.1 = φPoly 0
    have hneg : ∀ u : (ZMod p)ˣ, PadicInt.toZMod (-1 : ℤ_[p]) • φPoly u.1 = -φPoly u.1 :=
      fun u ↦ by rw [map_neg, map_one]; exact neg_one_smul (ZMod p) (φPoly u.1)
    simp_rw [hneg, Finset.sum_neg_distrib]
    have h1 : ∑ t ∈ Finset.univ.erase (0 : ZMod p), φPoly t = ∑ u : (ZMod p)ˣ, φPoly u.1 := by
      symm
      refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun u₁ _ u₂ _ h ↦ Units.ext h)
        (fun t ht ↦ ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h1] at hφ_sum
    rw [neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_right hφ_sum
  have hΦ₀_δ : ∀ t : ZMod p, Φ₀ (δ₀ t) = φPoly t := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; exact hΦ₀_δ0
    · obtain ⟨u, rfl⟩ : ∃ u : (ZMod p)ˣ, (u : ZMod p) = t := ⟨Units.mk0 t ht, rfl⟩
      rw [hδ_unit, hΦ₀_single]
  have hΦ₀_smul : ∀ (r : ℤ_[p]) (w : W), Φ₀ (r • w) = PadicInt.toZMod r • Φ₀ w := fun r w ↦ by
    dsimp only [Φ₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
  let Φ : QuotientModP p ℤ_[p] W →ₗ[ZMod p] PolySpace p 1 (p - 2) := QuotientModP.liftAddHom p Φ₀
  have hΦ_mk : ∀ w : W, Φ (QuotientModP.mk p (R := ℤ_[p]) w) = Φ₀ w :=
    fun w ↦ QuotientModP.liftAddHom_mk p Φ₀ w
  have heq : ∀ (g : B) (x : QuotientModP p ℤ_[p] W),
      Φ (quotientPrimeRep p ρW g x) =
        ((polyRepFp p 1 (p - 2)).comp B.subtype) g (Φ x) := by
    intro g x
    rcases QuotientModP.mk_surjective p x with ⟨f, rfl⟩
    rw [quotientPrimeRep_apply_mk, hΦ_mk, hΦ_mk]
    conv_lhs => rw [hf_span f]
    conv_rhs => rw [hf_span f]
    simp only [map_sum, map_smul, hΦ₀_smul, hΦ₀_single]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hρW_apply : ρW g (Pi.single u (1 : ℤ_[p])) = ρW_lin g (Pi.single u (1 : ℤ_[p])) := rfl
    rw [hρW_apply, hρ_single, hΦ₀_smul, hΦ₀_δ, MonoidHom.comp_apply, Subgroup.coe_subtype,
      polyRepFp_apply]
    have htm : PadicInt.toZMod ((zmodTeichmuller p (borelUnitA g))⁻¹ : ℤ_[p]ˣ).1 =
        ((borelUnitA g)⁻¹).1 := by
      rw [← map_inv (zmodTeichmuller p), padicInt_toZMod_zmodTeichmuller]
    rw [htm, borel_polyRep_linear p g u.1]
  have hval : ∀ (c : ZMod p) (x : PolySpace p 1 (p - 2)),
      (c • x).1 = algebraMap (ZMod p) F c • x.1 := fun c x ↦ by
    rw [← algebraMap_smul F]; rfl
  have hsurj : Function.Surjective Φ := by
    have hmon : ∀ k : Fin (p - 2 + 1),
        polyMonomial p 1 (p - 2) k ∈ LinearMap.range Φ := by
      intro k
      let m := p - 2 - k.1
      have hm_le : m ≤ p - 2 := Nat.sub_le _ _
      have hkm : p - 2 - m = k.1 := by have := k.isLt; omega
      let x₀ : QuotientModP p ℤ_[p] W :=
        ∑ u : (ZMod p)ˣ, ((u⁻¹.1 ^ m) : ZMod p) • QuotientModP.mk p (R := ℤ_[p]) (Pi.single u 1)
      have hx₀_eval :
          Φ x₀ = -((Nat.choose (p - 2) m : ZMod p)) • polyMonomial p 1 (p - 2) k := by
        dsimp only [x₀]
        rw [map_sum]
        simp_rw [map_smul, hΦ_mk, hΦ₀_single]
        have hbin : ∀ u : (ZMod p)ˣ, (φPoly u.1).1 = ∑ j ∈ Finset.range (p - 1),
            (u.1 ^ j) • (C ((Nat.choose (p - 2) j : ℕ) : F) * X 0 ^ j * X 1 ^ (p - 2 - j)) := by
          intro u
          dsimp only [φPoly]
          rw [MvPolynomial.smul_eq_C_mul, add_pow, show p - 2 + 1 = p - 1 by omega]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [mul_pow, ← MvPolynomial.C_pow, ← map_pow (algebraMap (ZMod p) F),
            MvPolynomial.C_eq_natCast, ← algebraMap_smul F (u.1 ^ j), MvPolynomial.smul_eq_C_mul]
          ring
        apply Subtype.ext
        rw [Submodule.coe_sum, hval, polyMonomial_val]
        simp_rw [hval, hbin, Finset.smul_sum, algebraMap_smul F, smul_smul]
        rw [Finset.sum_comm]
        have hsum_j : ∀ j ∈ Finset.range (p - 1),
            (∑ u : (ZMod p)ˣ, (u⁻¹.1 ^ m * u.1 ^ j) : ZMod p) =
              if j = m then (-1 : ZMod p) else 0 := by
          intro j hj
          have hj' : j < p - 1 := Finset.mem_range.mp hj
          by_cases hjm : j = m
          · subst hjm
            simp only [↓reduceIte]
            simp_rw [← mul_pow, Units.inv_mul, one_pow]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, ZMod.card,
              nsmul_eq_mul, mul_one, Nat.cast_sub hp.out.pos, ZMod.natCast_self,
              zero_sub, Nat.cast_one]
          · simp only [hjm, ↓reduceIte]
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · have hdiff : m - j < p - 1 := by omega
              have hd0 : 0 < m - j := by omega
              have hsimp : ∀ u : (ZMod p)ˣ, u⁻¹.1 ^ m * u.1 ^ j = (u⁻¹.1) ^ (m - j) := fun u ↦ by
                have he : m = (m - j) + j := by omega
                conv_lhs => arg 1; rw [he, pow_add]
                rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
              simp_rw [hsimp]
              rw [Fintype.sum_bijective (fun u : (ZMod p)ˣ ↦ u⁻¹) inv_involutive.bijective
                _ (fun u : (ZMod p)ˣ ↦ u.1 ^ (m - j)) (fun _ ↦ rfl)]
              have hfull := FiniteField.sum_pow_lt_card_sub_one (ZMod p) (m - j)
                (by rw [ZMod.card]; exact hdiff)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
                zero_pow hd0.ne', zero_add] at hfull
              have hbij_u : ∑ u : (ZMod p)ˣ, u.1 ^ (m - j) =
                  ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (m - j) :=
                Finset.sum_bij (fun u _ ↦ (u : ZMod p))
                  (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
                  (fun u₁ _ u₂ _ h ↦ Units.ext h)
                  (fun t ht ↦ ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩)
                  fun _ _ ↦ rfl
              rw [hbij_u, hfull]
            · have hdiff : j - m < p - 1 := by omega
              have hd0 : 0 < j - m := by omega
              have hsimp : ∀ u : (ZMod p)ˣ, u⁻¹.1 ^ m * u.1 ^ j = u.1 ^ (j - m) := fun u ↦ by
                have he : j = m + (j - m) := by omega
                conv_lhs => arg 2; rw [he, pow_add]
                rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
              simp_rw [hsimp]
              have hfull := FiniteField.sum_pow_lt_card_sub_one (ZMod p) (j - m)
                (by rw [ZMod.card]; exact hdiff)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
                zero_pow hd0.ne', zero_add] at hfull
              have hbij_u : ∑ u : (ZMod p)ˣ, u.1 ^ (j - m) =
                  ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (j - m) :=
                Finset.sum_bij (fun u _ ↦ (u : ZMod p))
                  (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
                  (fun u₁ _ u₂ _ h ↦ Units.ext h)
                  (fun t ht ↦ ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩)
                  fun _ _ ↦ rfl
              rw [hbij_u, hfull]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [← Finset.sum_smul, hsum_j j hj]]
        rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [hj])
          (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
        simp only [↓reduceIte, hkm]
        rw [← algebraMap_smul F (-1 : ZMod p),
          ← algebraMap_smul F (-(Nat.choose (p - 2) m : ZMod p)),
          MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        simp only [map_neg, map_one, map_natCast]
        dsimp only [m]
        ring
      have hfac_ndvd : ∀ q : ℕ, q < p → ¬ p ∣ Nat.factorial q := by
        intro q hq
        induction q with
        | zero => exact hp.out.not_dvd_one
        | succ q ih =>
          rw [Nat.factorial_succ]
          intro hd
          rcases hp.out.dvd_mul.mp hd with hq1 | hfac
          · exact absurd (Nat.le_of_dvd (Nat.succ_pos q) hq1) (by omega)
          · exact ih (Nat.lt_of_succ_lt hq) hfac
      have hch_ne : (Nat.choose (p - 2) m : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hpfac : p ∣ Nat.factorial (p - 2) :=
          Nat.choose_mul_factorial_mul_factorial hm_le ▸
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
        exact hfac_ndvd (p - 2) (by omega) hpfac
      refine ⟨(-(Nat.choose (p - 2) m : ZMod p))⁻¹ • x₀, ?_⟩
      rw [map_smul, hx₀_eval, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hch_ne), one_smul]
    intro y
    have hy : y = ∑ k : Fin (p - 2 + 1),
        eF ((polyMonomialBasis p 1 (p - 2)).repr y k) • polyMonomial p 1 (p - 2) k := by
      conv_lhs => rw [polySpace_sum_repr p 1 (p - 2) y]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [← algebraMap_smul (GaloisField p 1)]
      have hself : algebraMap (ZMod p) (ZMod p) = RingHom.id (ZMod p) := rfl
      rw [← eF.symm.commutes, hself, RingHom.id_apply, eF.symm_apply_apply]
    rw [hy]
    exact Submodule.sum_mem (LinearMap.range Φ) fun k _ ↦
      Submodule.smul_mem _ _ (hmon k)
  have hrank : Module.finrank (ZMod p) (QuotientModP p ℤ_[p] W) =
      Module.finrank (ZMod p) (PolySpace p 1 (p - 2)) := by
    let fMod : QuotientModP p ℤ_[p] W →ₗ[ZMod p] ((ZMod p)ˣ → ZMod p) :=
      QuotientModP.liftAddHom p
        { toFun := fun f u ↦ PadicInt.toZMod (f u)
          map_zero' := by ext u; change PadicInt.toZMod (0 : ℤ_[p]) = 0; exact map_zero _
          map_add' := fun a b ↦ by
            ext u
            change PadicInt.toZMod (a u + b u) = PadicInt.toZMod (a u) + PadicInt.toZMod (b u)
            exact map_add _ _ _ }
    let gMod : ((ZMod p)ˣ → ZMod p) →ₗ[ZMod p] QuotientModP p ℤ_[p] W :=
      { toFun := fun v ↦ QuotientModP.mk p (fun u ↦ ((v u).val : ℤ_[p]))
        map_add' := fun v₁ v₂ ↦ by
          rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
          have hex : ∀ u, ∃ q : ℤ_[p], (p : ℤ_[p]) * q =
              (((v₁ u + v₂ u).val : ℤ_[p]) - (((v₁ u).val : ℤ_[p]) + ((v₂ u).val : ℤ_[p]))) :=
            fun u ↦ by
              have hk : PadicInt.toZMod
                  (((v₁ u + v₂ u).val : ℤ_[p]) -
                    (((v₁ u).val : ℤ_[p]) + ((v₂ u).val : ℤ_[p]))) = 0 := by
                simp only [map_sub, map_add, map_natCast, ZMod.natCast_zmod_val, sub_self]
              rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
                Ideal.mem_span_singleton, dvd_def] at hk
              obtain ⟨q, hq⟩ := hk
              exact ⟨q, hq.symm⟩
          choose q hq using hex
          refine ⟨q, funext fun u ↦ ?_⟩
          change (p : ℤ_[p]) * q u =
            (((v₁ u + v₂ u).val : ℤ_[p]) - (((v₁ u).val : ℤ_[p]) + ((v₂ u).val : ℤ_[p])))
          exact hq u
        map_smul' := fun a v ↦ by
          simp only [RingHom.id_apply, QuotientModP.mk_smul]
          rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
          have hex : ∀ u, ∃ q : ℤ_[p], (p : ℤ_[p]) * q =
              (((a * v u).val : ℤ_[p]) - (a.val : ℤ_[p]) * ((v u).val : ℤ_[p])) := fun u ↦ by
            have hk : PadicInt.toZMod
                (((a * v u).val : ℤ_[p]) - (a.val : ℤ_[p]) * ((v u).val : ℤ_[p])) = 0 := by
              simp only [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, sub_self]
            rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
              Ideal.mem_span_singleton, dvd_def] at hk
            obtain ⟨q, hq⟩ := hk
            exact ⟨q, hq.symm⟩
          choose q hq using hex
          refine ⟨q, funext fun u ↦ ?_⟩
          change (p : ℤ_[p]) * q u =
            (((a * v u).val : ℤ_[p]) - (a.val : ℤ_[p]) * ((v u).val : ℤ_[p]))
          exact hq u }
    have eMod : QuotientModP p ℤ_[p] W ≃ₗ[ZMod p] ((ZMod p)ˣ → ZMod p) :=
      LinearEquiv.ofLinearMap fMod gMod
        (LinearMap.ext fun v ↦ by ext u; simp [fMod, gMod])
        (LinearMap.ext fun x ↦ by
          rcases QuotientModP.mk_surjective p x with ⟨f, rfl⟩
          rw [LinearMap.comp_apply, LinearMap.id_apply, QuotientModP.liftAddHom_mk]
          change QuotientModP.mk p (fun u ↦ ((PadicInt.toZMod (f u)).val : ℤ_[p])) =
            QuotientModP.mk p f
          rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
          have hex : ∀ u, ∃ q : ℤ_[p], (p : ℤ_[p]) * q =
              ((PadicInt.toZMod (f u)).val : ℤ_[p]) - f u := fun u ↦ by
            have hk : PadicInt.toZMod (((PadicInt.toZMod (f u)).val : ℤ_[p]) - f u) = 0 := by
              rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
            rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
              Ideal.mem_span_singleton, dvd_def] at hk
            obtain ⟨q, hq⟩ := hk
            exact ⟨q, hq.symm⟩
          choose q hq using hex
          refine ⟨q, funext fun u ↦ ?_⟩
          change (p : ℤ_[p]) * q u = ((PadicInt.toZMod (f u)).val : ℤ_[p]) - f u
          exact hq u)
    rw [eMod.finrank_eq, Module.finrank_pi, finrank_zmod_polySpace p 1 (p - 2) le_rfl,
      Fintype.card_units, ZMod.card, show p - 2 + 1 = p - 1 by omega, mul_one]
  have : Module.Finite (ZMod p) (QuotientModP p ℤ_[p] W) := moduleFinite_quotientModP_of_free W
  have : Module.Finite (ZMod p) (PolySpace p 1 (p - 2)) :=
    Module.Finite.of_basis (polySpaceZModBasis p 1 (p - 2) le_rfl)
  have hbij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj, hsurj⟩
  have hB_lifts : LiftsToPadicInt p ((polyRepFp p 1 (p - 2)).comp B.subtype) := by
    rw [liftsToPadicInt_def]
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, ρW, ?_⟩
    rw [isoRep_iff]
    exact ⟨LinearEquiv.ofBijective Φ hbij, heq⟩
  have hN_lifts : LiftsToPadicInt p
      ((polyRepFp p 1 (p - 2)).comp
        (Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1))).subtype) := by
    have hNB : Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1)) = B := by
      change Subgroup.normalizer
        ((unipotentSylow p 1 le_rfl : Subgroup (SL2 p 1)) : Set (SL2 p 1)) = B
      rw [unipotentSylow_coe, normalizer_unipotentSubgroup]
    let eNB : Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1)) ≃* B :=
      MulEquiv.subgroupCongr hNB
    rw [liftsToPadicInt_def] at hB_lifts ⊢
    obtain ⟨W', _, _, _, _, ρW', hIso⟩ := hB_lifts
    refine ⟨W', inferInstance, inferInstance, inferInstance, inferInstance,
      ρW'.comp eNB.toMonoidHom, ?_⟩
    obtain ⟨e⟩ := (isoRep_def _ _).mp hIso
    rw [isoRep_def]
    refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ ?_⟩
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW'.comp eNB.toMonoidHom) g (QuotientModP.mk p w)) =
      ((polyRepFp p 1 (p - 2)).comp _ ) g (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk]
    simpa [quotientPrimeRep_apply_mk, eNB] using
      LinearMap.congr_fun (e.isIntertwining' (eNB g)) (QuotientModP.mk p w)
  exact (liftsToPadicInt_iff_res_normalizer_of_ti_sylow (unipotentSylow p 1 le_rfl)
    (unipotentSylow_ti p 1 le_rfl) (polyRepFp p 1 (p - 2))).mpr hN_lifts

/-- For every odd prime $p$, $V_{p-2}(p)$ lifts to $\mathbb{Q}_p \mathrm{SL}_2(p)$. -/
theorem liftsToPadic_polyRepFp_sub_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    LiftsToPadic p (polyRepFp p 1 (p - 2)) :=
  liftsToPadic_of_liftsToPadicInt (liftsToPadicInt_polyRepFp_sub_two p hp2)

/-- For every odd prime $p$ and $s \ge 1$, $V_{p-2}(p)$ lifts to $(\mathbb{Z}/p^s\mathbb{Z})
\mathrm{SL}_2(p)$. -/
theorem liftsModPow_polyRepFp_sub_two (p s : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    LiftsModPow p s (polyRepFp p 1 (p - 2)) :=
  liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_polyRepFp_sub_two p hp2) s hs

end OddPrimeSubTwoLift

end Papers.arxiv_2411_16379
