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

public import Papers.arxiv_2404_02244.Applications.QuadraticPhase

/-!
# Skew-Symmetric Kernel Lower Bound and Coset Fourier Concentration on $\mathbb{F}_p^n$

Physical-space Cauchy–Schwarz symmetry argument and subspace Fourier concentration lemmas for
Appendix C of `arXiv:2404.02244`.

## Main declarations
- `Papers.arxiv_2404_02244.card_ker_sub_transpose_ge`: symmetry lower bound on the kernel
  `W = ker(M - Mᵀ)` via Cauchy–Schwarz and Plancherel.
- `Papers.arxiv_2404_02244.exists_coset_char_corr_ge_of_fiber_corr`: coset character
  concentration on `y₀ + W` from fiber correlation over `H''₀`.

## Source correspondence
- `main.tex`: Appendix C.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02244

section SkewKernelSymmetry

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]

/-- Orthogonality bound on the `L²` average of skew-symmetric twisted multiplicative derivatives:
for a skew-symmetric linear map `L` on `𝔽_p^n` (`p` odd prime), the fourth power of the mean
squared correlation of `F(x + u) \overline{F(x)}` against `e_p(-L u ⬝ᵥ x)` is at most
`|ker L| / p^n`. -/
private theorem expect_norm_skew_mulDeriv_sq_pow_four_le {p n : ℕ} [Fact (Nat.Prime p)]
    (hp : Odd p) (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hL_skew : ∀ u v : Fin n → ZMod p, L u ⬝ᵥ v = -(L v ⬝ᵥ u))
    (F : (Fin n → ZMod p) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p,
        ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
          F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))‖ ^ 2) ^ 4 ≤
      (Nat.card (LinearMap.ker L).toAddSubgroup : ℝ) / ((p : ℝ) ^ n) := by
  classical
  let V := Fin n → ZMod p
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_prime.pos) n
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    have hmod : p % 2 = 1 := Nat.odd_iff.mp hp
    omega
  have hL_self (v : V) : L v ⬝ᵥ v = 0 := by
    have h1 : (2 : ZMod p) * (L v ⬝ᵥ v) = 0 := by
      calc (2 : ZMod p) * (L v ⬝ᵥ v) = (L v ⬝ᵥ v) + (L v ⬝ᵥ v) := two_mul _
        _ = 0 := eq_neg_iff_add_eq_zero.mp (hL_skew v v)
    exact (mul_eq_zero.mp h1).resolve_left h2_ne
  let W : AddSubgroup V := (LinearMap.ker L).toAddSubgroup
  let cMinus (u : V) : ℂ :=
    ((p ^ n : ℂ)⁻¹) * ∑ x : V, F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))
  let S : ℝ := ((p : ℝ) ^ n)⁻¹ * ∑ u : V, ‖cMinus u‖ ^ 2
  have hS_nonneg : 0 ≤ S := by
    dsimp only [S]
    positivity
  have hS_le_one : S ≤ 1 := by
    have hc_le (u : V) : ‖cMinus u‖ ^ 2 ≤ 1 := by
      have hc1 : ‖cMinus u‖ ≤ 1 := by
        dsimp only [cMinus]
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hsum_le : ‖∑ x : V,
              F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))‖ ≤
            (p : ℝ) ^ n := by
          refine (norm_sum_le Finset.univ _).trans ?_
          calc ∑ x : V, ‖F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))‖
              ≤ ∑ _x : V, (1 : ℝ) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                rw [norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
                exact (mul_le_mul (hF (x + u)) (hF x) (norm_nonneg _) zero_le_one).trans_eq
                  (mul_one 1)
            _ = (p : ℝ) ^ n := by
                simp [V, ZMod.card, Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp_pos.le)).trans_eq
          (inv_mul_cancel₀ hp_pos.ne')
      exact pow_le_one₀ (norm_nonneg _) hc1
    calc S ≤ ((p : ℝ) ^ n)⁻¹ * ∑ _u : V, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hc_le u)
            (inv_nonneg.mpr hp_pos.le)
      _ = 1 := by
          simp only [V, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
          exact inv_mul_cancel₀ hp_pos.ne'
  let J (x z : V) : ℂ :=
    ((p ^ n : ℂ)⁻¹) * ∑ u : V, F (x + u) * F (z - u) * ZMod.stdAddChar (-(L u ⬝ᵥ (x - z)))
  have hS_sq : S ^ 2 ≤ (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by
    have hS_re : S = ((p : ℝ) ^ n)⁻¹ * (∑ u : V, cMinus u * starRingEnd ℂ (cMinus u)).re := by
      dsimp only [S]
      congr 1
      have hre (u : V) : ‖cMinus u‖ ^ 2 = (cMinus u * starRingEnd ℂ (cMinus u)).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        simp
      simp_rw [hre, Complex.re_sum]
    have hexp_S : (∑ u : V, cMinus u * starRingEnd ℂ (cMinus u)) =
        ((p ^ n : ℂ)⁻¹) * ∑ x : V, ∑ z : V,
          (starRingEnd ℂ (F x) * starRingEnd ℂ (F z)) * J x z := by
      have hinner (u : V) : cMinus u * starRingEnd ℂ (cMinus u) =
          (((p ^ n : ℂ)⁻¹) * ((p ^ n : ℂ)⁻¹)) * ∑ x : V, ∑ z : V,
            (starRingEnd ℂ (F x) * starRingEnd ℂ (F z)) *
              (F (x + u) * F (z - u) * ZMod.stdAddChar (-(L u ⬝ᵥ (x - z)))) := by
        dsimp only [cMinus]
        rw [map_mul, map_inv₀, map_pow, Complex.conj_natCast]
        have h1 : (((p ^ n : ℂ)⁻¹) * ∑ x : V,
              F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))) *
            (((p ^ n : ℂ)⁻¹) * starRingEnd ℂ (∑ y : V,
              F (y + u) * starRingEnd ℂ (F y) * ZMod.stdAddChar (-(L u ⬝ᵥ y)))) =
            (((p ^ n : ℂ)⁻¹) * ((p ^ n : ℂ)⁻¹)) * ∑ x : V, ∑ y : V,
              (F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))) *
                starRingEnd ℂ
                  (F (y + u) * starRingEnd ℂ (F y) * ZMod.stdAddChar (-(L u ⬝ᵥ y))) := by
          rw [map_sum, mul_mul_mul_comm]
          congr 1
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine (Fintype.sum_equiv (Equiv.subRight u)
          (fun z ↦ (starRingEnd ℂ (F x) * starRingEnd ℂ (F z)) *
            (F (x + u) * F (z - u) * ZMod.stdAddChar (-(L u ⬝ᵥ (x - z)))))
          (fun y ↦ (F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))) *
            starRingEnd ℂ (F (y + u) * starRingEnd ℂ (F y) * ZMod.stdAddChar (-(L u ⬝ᵥ y))))
          fun z ↦ ?_).symm
        simp only [Equiv.subRight_apply, sub_add_cancel, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, conj_stdAddChar, neg_neg]
        have hexp : -(L u ⬝ᵥ (x - z)) = -(L u ⬝ᵥ x) + (L u ⬝ᵥ (z - u)) := by
          rw [dotProduct_sub, dotProduct_sub, hL_self u]
          ring
        rw [hexp, AddChar.map_add_eq_mul]
        ring
      dsimp only [J]
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    have hS_cs : S ^ 2 ≤ (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ x : V, ∑ z : V, ‖J x z‖ ^ 2 := by
      have hS_le : S ≤ (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ p_xz : V × V, 1 * ‖J p_xz.1 p_xz.2‖ := by
        rw [hS_re, hexp_S]
        have hre_le : (((p ^ n : ℂ)⁻¹) * ∑ x : V, ∑ z : V,
              (starRingEnd ℂ (F x) * starRingEnd ℂ (F z)) * J x z).re ≤
            ‖((p ^ n : ℂ)⁻¹) * ∑ x : V, ∑ z : V,
              (starRingEnd ℂ (F x) * starRingEnd ℂ (F z)) * J x z‖ :=
          Complex.re_le_norm _
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast] at hre_le
        refine (mul_le_mul_of_nonneg_left hre_le (by positivity)).trans ?_
        rw [← mul_assoc, ← sq, Fintype.sum_prod_type]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        have hbd : ‖F x‖ * ‖F z‖ ≤ 1 :=
          (mul_le_mul (hF x) (hF z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg (J x z))
      have hsq := pow_le_pow_left₀ hS_nonneg hS_le 2
      conv_rhs at hsq => rw [mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
        (fun _ ↦ (1 : ℝ)) (fun p_xz ↦ ‖J p_xz.1 p_xz.2‖)
      simp only [V, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
        Nat.cast_pow] at hcs
      have hexp_pow : ((((p : ℝ) ^ n)⁻¹ ^ 2)) ^ 2 * (((p : ℝ) ^ n * (p : ℝ) ^ n) *
            ∑ p_xz : V × V, ‖J p_xz.1 p_xz.2‖ ^ 2) =
          (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ x : V, ∑ z : V, ‖J x z‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        field_simp [hp_pos.ne']
      exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq hexp_pow)
    have hJ_bound : (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ x : V, ∑ z : V, ‖J x z‖ ^ 2 ≤
        (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by
      have hre (x z : V) : ‖J x z‖ ^ 2 = (J x z * starRingEnd ℂ (J x z)).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        simp
      let eWS : (V × V) ≃ (V × V) :=
        { toFun := fun p_ws ↦
            ((2 : ZMod p)⁻¹ • (p_ws.2 + p_ws.1), (2 : ZMod p)⁻¹ • (p_ws.2 - p_ws.1))
          invFun := fun p_uu ↦ (p_uu.1 - p_uu.2, p_uu.1 + p_uu.2)
          left_inv := fun ⟨w, s⟩ ↦ by
            have hsub : (s + w) - (s - w) = (2 : ZMod p) • w := by
              rw [two_smul]; abel
            have hadd : (s + w) + (s - w) = (2 : ZMod p) • s := by
              rw [two_smul]; abel
            refine Prod.ext ?_ ?_
            · dsimp only
              rw [← smul_sub, hsub, inv_smul_smul₀ h2_ne]
            · dsimp only
              rw [← smul_add, hadd, inv_smul_smul₀ h2_ne]
          right_inv := fun ⟨u₁, u₂⟩ ↦ by
            have h1 : (u₁ + u₂) + (u₁ - u₂) = (2 : ZMod p) • u₁ := by
              rw [two_smul]; abel
            have h2 : (u₁ + u₂) - (u₁ - u₂) = (2 : ZMod p) • u₂ := by
              rw [two_smul]; abel
            refine Prod.ext ?_ ?_
            · dsimp only
              rw [h1, inv_smul_smul₀ h2_ne]
            · dsimp only
              rw [h2, inv_smul_smul₀ h2_ne] }
      have hsum_J : (∑ x : V, ∑ z : V, J x z * starRingEnd ℂ (J x z)) =
          (((p ^ n : ℂ)⁻¹) * ((p ^ n : ℂ)⁻¹)) * ∑ w : V,
            (if L w = 0 then (p ^ n : ℂ) else 0) *
              ∑ x' : V, ∑ y' : V,
                F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                  ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y'))) := by
        have hterm (x z : V) : J x z * starRingEnd ℂ (J x z) =
            (((p ^ n : ℂ)⁻¹) * ((p ^ n : ℂ)⁻¹)) * ∑ u₁ : V, ∑ u₂ : V,
              F (x + u₁) * F (z - u₁) * starRingEnd ℂ (F (x + u₂)) *
                starRingEnd ℂ (F (z - u₂)) *
                  ZMod.stdAddChar (-(L (u₁ - u₂) ⬝ᵥ (x - z))) := by
          dsimp only [J]
          rw [map_mul, map_inv₀, map_pow, Complex.conj_natCast, map_sum, mul_mul_mul_comm]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
          simp only [map_mul, conj_stdAddChar, neg_neg]
          have hexp : -(L u₁ ⬝ᵥ (x - z)) + (L u₂ ⬝ᵥ (x - z)) = -(L (u₁ - u₂) ⬝ᵥ (x - z)) := by
            rw [map_sub, sub_dotProduct]; ring
          calc F (x + u₁) * F (z - u₁) * ZMod.stdAddChar (-(L u₁ ⬝ᵥ (x - z))) *
                (starRingEnd ℂ (F (x + u₂)) * starRingEnd ℂ (F (z - u₂)) *
                  ZMod.stdAddChar (L u₂ ⬝ᵥ (x - z)))
              = F (x + u₁) * F (z - u₁) * starRingEnd ℂ (F (x + u₂)) *
                  starRingEnd ℂ (F (z - u₂)) *
                  (ZMod.stdAddChar (-(L u₁ ⬝ᵥ (x - z))) *
                    ZMod.stdAddChar (L u₂ ⬝ᵥ (x - z))) := by ring
            _ = F (x + u₁) * F (z - u₁) * starRingEnd ℂ (F (x + u₂)) *
                  starRingEnd ℂ (F (z - u₂)) *
                  ZMod.stdAddChar (-(L (u₁ - u₂) ⬝ᵥ (x - z))) := by
                rw [← AddChar.map_add_eq_mul, hexp]
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have hswap : (∑ x : V, ∑ z : V, ∑ u₁ : V, ∑ u₂ : V,
              F (x + u₁) * F (z - u₁) * starRingEnd ℂ (F (x + u₂)) *
                starRingEnd ℂ (F (z - u₂)) * ZMod.stdAddChar (-(L (u₁ - u₂) ⬝ᵥ (x - z)))) =
            ∑ p_uu : V × V, ∑ x : V, ∑ z : V,
              F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                starRingEnd ℂ (F (z - p_uu.2)) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z))) := by
          rw [Fintype.sum_prod_type]
          conv_lhs =>
            arg 2
            ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          conv_lhs =>
            arg 2
            ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hswap]
        have hshift_xz (p_uu : V × V) :
            (∑ x : V, ∑ z : V,
              F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                starRingEnd ℂ (F (z - p_uu.2)) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z)))) =
            ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
              ∑ x' : V, ∑ y' : V,
                F (x' + (p_uu.1 - p_uu.2)) * F y' * starRingEnd ℂ (F x') *
                  starRingEnd ℂ (F (y' + (p_uu.1 - p_uu.2))) *
                    ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x' - y'))) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addRight p_uu.2)
            (fun x ↦ ∑ z : V,
              F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                starRingEnd ℂ (F (z - p_uu.2)) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z))))
            (fun x' ↦ ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
              ∑ y' : V,
                F (x' + (p_uu.1 - p_uu.2)) * F y' * starRingEnd ℂ (F x') *
                  starRingEnd ℂ (F (y' + (p_uu.1 - p_uu.2))) *
                    ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x' - y'))))
            fun x ↦ ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight p_uu.1)
            (fun z ↦ F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
              starRingEnd ℂ (F (z - p_uu.2)) *
                ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z))))
            (fun y' ↦ ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
              (F ((Equiv.addRight p_uu.2 x) + (p_uu.1 - p_uu.2)) * F y' *
                starRingEnd ℂ (F (Equiv.addRight p_uu.2 x)) *
                starRingEnd ℂ (F (y' + (p_uu.1 - p_uu.2))) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (Equiv.addRight p_uu.2 x - y')))))
            fun z ↦ ?_
          simp only [Equiv.coe_addRight, Equiv.subRight_apply]
          have ha1 : (x + p_uu.2) + (p_uu.1 - p_uu.2) = x + p_uu.1 := by abel
          have ha2 : (z - p_uu.1) + (p_uu.1 - p_uu.2) = z - p_uu.2 := by abel
          have ha3 : (x + p_uu.2) - (z - p_uu.1) = (x - z) + (p_uu.1 + p_uu.2) := by abel
          have hexp : (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) +
                -(L (p_uu.1 - p_uu.2) ⬝ᵥ ((x - z) + (p_uu.1 + p_uu.2))) =
              -(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z)) := by
            rw [dotProduct_add (L (p_uu.1 - p_uu.2)) (x - z) (p_uu.1 + p_uu.2)]; ring
          rw [ha1, ha2, ha3]
          calc F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                starRingEnd ℂ (F (z - p_uu.2)) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x - z)))
              = F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                  starRingEnd ℂ (F (z - p_uu.2)) *
                  (ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
                    ZMod.stdAddChar
                      (-(L (p_uu.1 - p_uu.2) ⬝ᵥ ((x - z) + (p_uu.1 + p_uu.2))))) := by
                rw [← AddChar.map_add_eq_mul, hexp]
            _ = ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
                  (F (x + p_uu.1) * F (z - p_uu.1) * starRingEnd ℂ (F (x + p_uu.2)) *
                    starRingEnd ℂ (F (z - p_uu.2)) *
                      ZMod.stdAddChar
                        (-(L (p_uu.1 - p_uu.2) ⬝ᵥ ((x - z) + (p_uu.1 + p_uu.2))))) := by ring
        simp_rw [hshift_xz]
        refine (Fintype.sum_equiv eWS
          (fun p_ws ↦ ZMod.stdAddChar (L p_ws.1 ⬝ᵥ p_ws.2) *
            ∑ x' : V, ∑ y' : V,
              F (x' + p_ws.1) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + p_ws.1)) *
                ZMod.stdAddChar (-(L p_ws.1 ⬝ᵥ (x' - y'))))
          (fun p_uu ↦ ZMod.stdAddChar (L (p_uu.1 - p_uu.2) ⬝ᵥ (p_uu.1 + p_uu.2)) *
            ∑ x' : V, ∑ y' : V,
              F (x' + (p_uu.1 - p_uu.2)) * F y' * starRingEnd ℂ (F x') *
                starRingEnd ℂ (F (y' + (p_uu.1 - p_uu.2))) *
                  ZMod.stdAddChar (-(L (p_uu.1 - p_uu.2) ⬝ᵥ (x' - y'))))
          fun ⟨w, s⟩ ↦ ?_).symm.trans ?_
        · have hinv := eWS.left_inv (w, s)
          have hw_eq : (eWS (w, s)).1 - (eWS (w, s)).2 = w := congr_arg Prod.fst hinv
          have hs_eq : (eWS (w, s)).1 + (eWS (w, s)).2 = s := congr_arg Prod.snd hinv
          rw [hw_eq, hs_eq]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          dsimp only
          rw [← Finset.sum_mul, ZMod.sum_stdAddChar_dotProduct]
      simp_rw [hre, ← Complex.re_sum]
      rw [hsum_J]
      refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)).trans ?_
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      let Wfin : Finset V := Finset.univ.filter (fun w : V ↦ L w = 0)
      have hWfin_card : Wfin.card = Nat.card W := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        rfl
      have hsum_norm : ‖∑ w : V, (if L w = 0 then (p ^ n : ℂ) else 0) *
            ∑ x' : V, ∑ y' : V,
              F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖ ≤
          (Nat.card W : ℝ) * (((p : ℝ) ^ n) ^ 3) := by
        have hfilt : (∑ w : V, (if L w = 0 then (p ^ n : ℂ) else 0) *
              ∑ x' : V, ∑ y' : V,
                F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                  ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))) =
            ∑ w ∈ Wfin, (p ^ n : ℂ) *
              ∑ x' : V, ∑ y' : V,
                F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                  ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y'))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> ring
        rw [hfilt]
        refine (norm_sum_le Wfin _).trans ?_
        calc ∑ w ∈ Wfin, ‖(p ^ n : ℂ) * ∑ x' : V, ∑ y' : V,
                F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                  ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖
            ≤ ∑ _w ∈ Wfin, (((p : ℝ) ^ n) ^ 3) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              rw [norm_mul, norm_pow, Complex.norm_natCast]
              have hxy : ‖∑ x' : V, ∑ y' : V,
                    F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                      ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖ ≤
                  ((p : ℝ) ^ n) * ((p : ℝ) ^ n) := by
                refine (norm_sum_le Finset.univ _).trans ?_
                calc ∑ x' : V, ‖∑ y' : V,
                        F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                          ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖
                    ≤ ∑ _x' : V, ((p : ℝ) ^ n) := by
                      refine Finset.sum_le_sum fun x' _ ↦ (norm_sum_le Finset.univ _).trans ?_
                      calc ∑ y' : V, ‖F (x' + w) * F y' * starRingEnd ℂ (F x') *
                              starRingEnd ℂ (F (y' + w)) *
                                ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖
                          ≤ ∑ _y' : V, (1 : ℝ) := by
                            refine Finset.sum_le_sum fun y' _ ↦ ?_
                            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
                              Complex.norm_conj, AddChar.norm_apply, mul_one]
                            have h1 : ‖F (x' + w)‖ * ‖F y'‖ ≤ 1 :=
                              (mul_le_mul (hF _) (hF _) (norm_nonneg _) zero_le_one).trans_eq
                                (mul_one 1)
                            have h2 : ‖F (x' + w)‖ * ‖F y'‖ * ‖F x'‖ ≤ 1 :=
                              (mul_le_mul h1 (hF _) (norm_nonneg _) zero_le_one).trans_eq
                                (mul_one 1)
                            exact (mul_le_mul h2 (hF _) (norm_nonneg _) zero_le_one).trans_eq
                              (mul_one 1)
                        _ = (p : ℝ) ^ n := by simp [V, ZMod.card, Fintype.card_fin]
                  _ = ((p : ℝ) ^ n) * ((p : ℝ) ^ n) := by
                      simp [V, ZMod.card, Fintype.card_fin]
              exact (mul_le_mul_of_nonneg_left hxy hp_pos.le).trans_eq (by ring)
          _ = (Nat.card W : ℝ) * (((p : ℝ) ^ n) ^ 3) := by
              rw [Finset.sum_const, hWfin_card, nsmul_eq_mul]
      calc (((p : ℝ) ^ n)⁻¹ ^ 2) * ((((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ n)⁻¹) *
              ‖∑ w : V, (if L w = 0 then (p ^ n : ℂ) else 0) *
                ∑ x' : V, ∑ y' : V,
                  F (x' + w) * F y' * starRingEnd ℂ (F x') * starRingEnd ℂ (F (y' + w)) *
                    ZMod.stdAddChar (-(L w ⬝ᵥ (x' - y')))‖)
          ≤ (((p : ℝ) ^ n)⁻¹ ^ 2) * ((((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ n)⁻¹) *
              ((Nat.card W : ℝ) * (((p : ℝ) ^ n) ^ 3))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_norm (by positivity)) (by positivity)
        _ = (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by
            field_simp [hp_pos.ne']
    exact hS_cs.trans hJ_bound
  have hS4_le_S2 : S ^ 4 ≤ S ^ 2 := by
    calc S ^ 4 = S ^ 2 * S ^ 2 := by ring
      _ ≤ S ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hS_nonneg hS_le_one) (sq_nonneg S)
      _ = S ^ 2 := mul_one _
  exact hS4_le_S2.trans hS_sq

/-- Symmetry lower bound on the kernel `W = ker L` (`[gt-inverseu3, §6, Step 2]`): if `L` is
skew-symmetric on `𝔽_p^n` (`p` odd prime) and `H''₀ ⊆ 𝔽_p^n` satisfies
`‖(p^n)⁻¹ ∑_x F(x + h) \overline{F(x)} e_p(-L h ⬝ᵥ x)‖ ≥ α` for all `h ∈ H''₀`, then
`((|H''₀| / p^n) * α)^16 ≤ |ker L| / p^n`. -/
theorem card_ker_sub_transpose_ge {p n : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hL_skew : ∀ u v : Fin n → ZMod p, L u ⬝ᵥ v = -(L v ⬝ᵥ u))
    (ξ₀ : Fin n → ZMod p)
    (F : (Fin n → ZMod p) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (H''₀ : Finset (Fin n → ZMod p)) {α : ℝ} (hα : 0 ≤ α)
    (hH''₀ : ∀ h ∈ H''₀, α ≤ ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-((L h + ξ₀) ⬝ᵥ x))‖) :
    (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α) ^ 16 ≤
      (Nat.card (LinearMap.ker L).toAddSubgroup : ℝ) / ((p : ℝ) ^ n) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_prime.pos) n
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    have hmod : p % 2 = 1 := Nat.odd_iff.mp hp
    omega
  have hL_self (v : Fin n → ZMod p) : L v ⬝ᵥ v = 0 := by
    have h1 : (2 : ZMod p) * (L v ⬝ᵥ v) = 0 := by
      calc (2 : ZMod p) * (L v ⬝ᵥ v) = (L v ⬝ᵥ v) + (L v ⬝ᵥ v) := two_mul _
        _ = 0 := eq_neg_iff_add_eq_zero.mp (hL_skew v v)
    exact (mul_eq_zero.mp h1).resolve_left h2_ne
  let c (u : Fin n → ZMod p) : ℂ :=
    ((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(L u ⬝ᵥ x))
  let c' (u : Fin n → ZMod p) : ℂ :=
    ((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      F (x + u) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-((L u + ξ₀) ⬝ᵥ x))
  let ω (h : Fin n → ZMod p) : ℂ :=
    if h ∈ H''₀ then (if c' h = 0 then 0 else starRingEnd ℂ (c' h) / (‖c' h‖ : ℂ)) else 0
  have hω_norm (h : Fin n → ZMod p) : ‖ω h‖ ≤ 1 := by
    dsimp only [ω]
    split_ifs with hh hc
    · norm_num
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hc)]
    · norm_num
  have hω_mul (h : Fin n → ZMod p) (hh : h ∈ H''₀) : ω h * c' h = (‖c' h‖ : ℂ) := by
    dsimp only [ω]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hh hn)]
    split_ifs with hc
    · simp [hc]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
  have hsum_ω : (H''₀.card : ℝ) * α ≤
      ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        (starRingEnd ℂ (F x) * ZMod.stdAddChar (-(ξ₀ ⬝ᵥ x))) *
        ∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ := by
    have h1 : (H''₀.card : ℝ) * α ≤ (∑ h ∈ H''₀, ω h * c' h).re := by
      calc (H''₀.card : ℝ) * α
          = ∑ _h ∈ H''₀, α := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ H''₀, ‖c' h‖ := Finset.sum_le_sum hH''₀
        _ = (∑ h ∈ H''₀, (‖c' h‖ : ℂ)).re := by simp [Complex.re_sum]
        _ = (∑ h ∈ H''₀, ω h * c' h).re := by
            congr 1
            exact Finset.sum_congr rfl fun h hh ↦ (hω_mul h hh).symm
    refine h1.trans ((Complex.re_le_norm _).trans_eq ?_)
    have hpull : (∑ h ∈ H''₀, ω h * c' h) =
        ((p ^ n : ℂ)⁻¹) * ∑ h ∈ H''₀, ∑ x : Fin n → ZMod p,
          ω h * (F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-((L h + ξ₀) ⬝ᵥ x))) := by
      dsimp only [c']
      simp_rw [← mul_assoc, mul_comm (ω _) ((p ^ n : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
    rw [hpull]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hexp : -((L h + ξ₀) ⬝ᵥ x) = -(L h ⬝ᵥ x) + -(ξ₀ ⬝ᵥ x) := by
      rw [add_dotProduct]; ring
    rw [hexp, AddChar.map_add_eq_mul]
    ring
  have hstep1 : (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α) ^ 2 ≤
      (((p : ℝ) ^ n)⁻¹ ^ 3) * ∑ x : Fin n → ZMod p,
        ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2 := by
    have hle1 : ((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α ≤
        (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ x : Fin n → ZMod p,
          1 * ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ := by
      rw [div_mul_eq_mul_div, div_eq_inv_mul]
      refine (mul_le_mul_of_nonneg_left hsum_ω (inv_nonneg.mpr hp_pos.le)).trans ?_
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← mul_assoc, ← sq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
      exact mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)
    have hnonneg_hle1 : 0 ≤ ((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp_pos.le) hα
    have hsq := pow_le_pow_left₀ hnonneg_hle1 hle1 2
    conv_rhs at hsq => rw [mul_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod p))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
    have hexp : ((((p : ℝ) ^ n)⁻¹ ^ 2)) ^ 2 * (((p : ℝ) ^ n) * ∑ x : Fin n → ZMod p,
          ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2) =
        (((p : ℝ) ^ n)⁻¹ ^ 3) * ∑ x : Fin n → ZMod p,
          ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2 := by
      field_simp [hp_pos.ne']
    exact hsq.trans
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg (((p : ℝ) ^ n)⁻¹ ^ 2))).trans_eq hexp)
  let N (u : Fin n → ZMod p) : ℕ :=
    ((H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u)).card
  have hstep2 : (((p : ℝ) ^ n)⁻¹ ^ 3) * ∑ x : Fin n → ZMod p,
        ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2 ≤
      (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ u : Fin n → ZMod p, (N u : ℝ) * ‖c u‖ := by
    have hre (x : Fin n → ZMod p) :
        ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2 =
          ((∑ h₁ ∈ H''₀, ω h₁ * F (x + h₁) * ZMod.stdAddChar (-(L h₁ ⬝ᵥ x))) *
            starRingEnd ℂ
              (∑ h₂ ∈ H''₀, ω h₂ * F (x + h₂) * ZMod.stdAddChar (-(L h₂ ⬝ᵥ x)))).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      simp
    have hexp_x : (∑ x : Fin n → ZMod p,
          (∑ h₁ ∈ H''₀, ω h₁ * F (x + h₁) * ZMod.stdAddChar (-(L h₁ ⬝ᵥ x))) *
            starRingEnd ℂ (∑ h₂ ∈ H''₀, ω h₂ * F (x + h₂) * ZMod.stdAddChar (-(L h₂ ⬝ᵥ x)))) =
        (p ^ n : ℂ) * ∑ u : Fin n → ZMod p,
          ∑ p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u),
            ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2) *
              c u := by
      have hterm (x : Fin n → ZMod p) :
          (∑ h₁ ∈ H''₀, ω h₁ * F (x + h₁) * ZMod.stdAddChar (-(L h₁ ⬝ᵥ x))) *
            starRingEnd ℂ (∑ h₂ ∈ H''₀, ω h₂ * F (x + h₂) * ZMod.stdAddChar (-(L h₂ ⬝ᵥ x))) =
          ∑ h₁ ∈ H''₀, ∑ h₂ ∈ H''₀,
            (ω h₁ * starRingEnd ℂ (ω h₂) * ZMod.stdAddChar (L h₁ ⬝ᵥ h₂)) *
              (F ((x + h₂) + (h₁ - h₂)) * starRingEnd ℂ (F (x + h₂)) *
                ZMod.stdAddChar (-(L (h₁ - h₂) ⬝ᵥ (x + h₂)))) := by
        rw [Finset.sum_mul, map_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
        simp only [map_mul, conj_stdAddChar, neg_neg]
        have ha : (x + h₂) + (h₁ - h₂) = x + h₁ := by abel
        have hexp : -(L h₁ ⬝ᵥ x) + (L h₂ ⬝ᵥ x) =
            (L h₁ ⬝ᵥ h₂) + -(L (h₁ - h₂) ⬝ᵥ (x + h₂)) := by
          rw [map_sub, sub_dotProduct, dotProduct_add, dotProduct_add, hL_self h₂]
          ring
        rw [ha]
        calc ω h₁ * F (x + h₁) * ZMod.stdAddChar (-(L h₁ ⬝ᵥ x)) *
              (starRingEnd ℂ (ω h₂) * starRingEnd ℂ (F (x + h₂)) *
                ZMod.stdAddChar (L h₂ ⬝ᵥ x))
            = (ω h₁ * starRingEnd ℂ (ω h₂)) * (F (x + h₁) * starRingEnd ℂ (F (x + h₂))) *
                (ZMod.stdAddChar (-(L h₁ ⬝ᵥ x)) * ZMod.stdAddChar (L h₂ ⬝ᵥ x)) := by ring
          _ = (ω h₁ * starRingEnd ℂ (ω h₂)) * (F (x + h₁) * starRingEnd ℂ (F (x + h₂))) *
                (ZMod.stdAddChar (L h₁ ⬝ᵥ h₂) *
                  ZMod.stdAddChar (-(L (h₁ - h₂) ⬝ᵥ (x + h₂)))) := by
              rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_add_eq_mul]
          _ = (ω h₁ * starRingEnd ℂ (ω h₂) * ZMod.stdAddChar (L h₁ ⬝ᵥ h₂)) *
                (F (x + h₁) * starRingEnd ℂ (F (x + h₂)) *
                  ZMod.stdAddChar (-(L (h₁ - h₂) ⬝ᵥ (x + h₂)))) := by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap2 : (∑ h₁ ∈ H''₀, ∑ x : Fin n → ZMod p, ∑ h₂ ∈ H''₀,
            (ω h₁ * starRingEnd ℂ (ω h₂) * ZMod.stdAddChar (L h₁ ⬝ᵥ h₂)) *
              (F ((x + h₂) + (h₁ - h₂)) * starRingEnd ℂ (F (x + h₂)) *
                ZMod.stdAddChar (-(L (h₁ - h₂) ⬝ᵥ (x + h₂))))) =
          ∑ p_hh ∈ H''₀ ×ˢ H''₀,
            (ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2)) *
              ((p ^ n : ℂ) * c (p_hh.1 - p_hh.2)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [c]
        have hp_c : (p ^ n : ℂ) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
        rw [← mul_assoc, mul_inv_cancel₀ hp_c, one_mul]
        exact Fintype.sum_equiv (Equiv.addRight h₂) _ _ fun _ ↦ rfl
      rw [hswap2]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p_hh : (Fin n → ZMod p) × (Fin n → ZMod p) ↦
            p_hh.1 - p_hh.2) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p_hh hp_hh ↦ ?_
      have hu_eq : p_hh.1 - p_hh.2 = u := (Finset.mem_filter.mp hp_hh).2
      rw [hu_eq]
      ring
    have hre_le : (((p : ℝ) ^ n)⁻¹ ^ 3) * ∑ x : Fin n → ZMod p,
          ‖∑ h ∈ H''₀, ω h * F (x + h) * ZMod.stdAddChar (-(L h ⬝ᵥ x))‖ ^ 2 ≤
        (((p : ℝ) ^ n)⁻¹ ^ 2) *
          ‖∑ u : Fin n → ZMod p,
            ∑ p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u),
              ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2) *
                c u‖ := by
      simp_rw [hre, ← Complex.re_sum]
      rw [hexp_x]
      have hre_mul : ((p ^ n : ℂ) * ∑ u : Fin n → ZMod p,
            ∑ p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u),
              ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2) *
                c u).re =
          ((p : ℝ) ^ n) * (∑ u : Fin n → ZMod p,
            ∑ p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u),
              ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2) *
                c u).re := by
        have hcast : ((p ^ n : ℂ)) = (((p : ℝ) ^ n : ℝ) : ℂ) := by simp
        rw [hcast, Complex.re_ofReal_mul]
      rw [hre_mul]
      have hexp_pow : (((p : ℝ) ^ n)⁻¹ ^ 3) * ((p : ℝ) ^ n) = (((p : ℝ) ^ n)⁻¹ ^ 2) := by
        field_simp [hp_pos.ne']
      rw [← mul_assoc, hexp_pow]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
    refine hre_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u),
            ‖ω p_hh.1 * starRingEnd ℂ (ω p_hh.2) * ZMod.stdAddChar (L p_hh.1 ⬝ᵥ p_hh.2) * c u‖
        ≤ ∑ _p_hh ∈ (H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u), ‖c u‖ := by
          refine Finset.sum_le_sum fun p_hh _ ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
          have hbd : ‖ω p_hh.1‖ * ‖ω p_hh.2‖ ≤ 1 := by
            calc ‖ω p_hh.1‖ * ‖ω p_hh.2‖ ≤ 1 * 1 :=
                  mul_le_mul (hω_norm p_hh.1) (hω_norm p_hh.2) (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          exact mul_le_of_le_one_left (norm_nonneg _) hbd
      _ = (N u : ℝ) * ‖c u‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hstep3 : (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ u : Fin n → ZMod p, (N u : ℝ) * ‖c u‖ ≤
      (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hN_sum : (∑ u : Fin n → ZMod p, (N u : ℝ) ^ 2) ≤ ((p : ℝ) ^ n) ^ 3 := by
      have hN_le (u : Fin n → ZMod p) : (N u : ℝ) ≤ (p : ℝ) ^ n := by
        have hnat : N u ≤ p ^ n := by
          have hsub : ((H''₀ ×ˢ H''₀).filter (fun p_hh ↦ p_hh.1 - p_hh.2 = u)).card ≤
              (Finset.univ : Finset (Fin n → ZMod p)).card := by
            refine Finset.card_le_card_of_injOn (fun p_hh ↦ p_hh.2)
              (fun _ _ ↦ Finset.mem_univ _) ?_
            intro p₁ hp₁ p₂ hp₂ h2
            dsimp only at h2
            have hu1 : p₁.1 - p₁.2 = u := (Finset.mem_filter.mp hp₁).2
            have hu2 : p₂.1 - p₂.2 = u := (Finset.mem_filter.mp hp₂).2
            refine Prod.ext ?_ h2
            calc p₁.1 = (p₁.1 - p₁.2) + p₁.2 := (sub_add_cancel _ _).symm
              _ = u + p₂.2 := by rw [hu1, h2]
              _ = (p₂.1 - p₂.2) + p₂.2 := by rw [hu2]
              _ = p₂.1 := sub_add_cancel _ _
          simpa [ZMod.card, Fintype.card_fin] using hsub
        exact_mod_cast hnat
      calc (∑ u : Fin n → ZMod p, (N u : ℝ) ^ 2)
          ≤ ∑ _u : Fin n → ZMod p, ((p : ℝ) ^ n) ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hN_le u) 2
        _ = ((p : ℝ) ^ n) ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod p))
      (fun u ↦ (N u : ℝ)) (fun u ↦ ‖c u‖)
    have hcs2 : (∑ u : Fin n → ZMod p, (N u : ℝ) * ‖c u‖) ^ 2 ≤
        (((p : ℝ) ^ n) ^ 4) * (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2) := by
      refine hcs.trans ?_
      have hexp : (((p : ℝ) ^ n) ^ 4) * (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2) =
          (((p : ℝ) ^ n) ^ 3) * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2 := by
        field_simp [hp_pos.ne']
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hN_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul_sq : ((((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ u : Fin n → ZMod p, (N u : ℝ) * ‖c u‖) ^ 2 ≤
        ((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (((p : ℝ) ^ n)⁻¹ ^ 2))).trans_eq ?_
      field_simp [hp_pos.ne']
    have hsqrt := Real.sqrt_le_sqrt hmul_sq
    have hnonneg_lhs : 0 ≤ (((p : ℝ) ^ n)⁻¹ ^ 2) * ∑ u : Fin n → ZMod p, (N u : ℝ) * ‖c u‖ :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (norm_nonneg _))
    rw [Real.sqrt_sq hnonneg_lhs, Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt
  have hcomb : (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α) ^ 2 ≤
      (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2) ^ (1 / 2 : ℝ) :=
    hstep1.trans (hstep2.trans hstep3)
  have hpow8 : (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α) ^ 16 ≤
      (((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2) ^ 4 := by
    have hnonneg_base : 0 ≤ (((H''₀.card : ℝ) / ((p : ℝ) ^ n)) * α) ^ 2 := sq_nonneg _
    have hnonneg_sum : 0 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ‖c u‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hp_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h8 := pow_le_pow_left₀ hnonneg_base hcomb 8
    conv_lhs at h8 => rw [← pow_mul]
    conv_rhs at h8 => rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg_sum]
    have h16 : (2 * 8 : ℕ) = 16 := rfl
    have h4 : (1 / 2 : ℝ) * (8 : ℕ) = 4 := by norm_num
    rw [h16, h4, Real.rpow_ofNat] at h8
    exact h8
  exact hpow8.trans (expect_norm_skew_mulDeriv_sq_pow_four_le hp L hL_skew F hF)

/-- Coset Fourier concentration (`[gt-inverseu3, §6, Step 3]`): if `W ≤ ker L` is a
`ZMod p`-submodule and `H''₀ ⊆ 𝔽_p^n` has density `≥ δ₁` and fiber correlation `≥ α`, then there
exist a coset `y₀ + W` and a frequency `ξ₁ ∈ 𝔽_p^n` such that
`‖(|W|)⁻¹ ∑_{w ∈ W} F(y₀ + w) e_p(-ξ₁ ⬝ᵥ w)‖ ≥ δ₁ * α`. -/
theorem exists_coset_char_corr_ge_of_fiber_corr {p n : ℕ} [Fact (Nat.Prime p)]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hWL : W ≤ LinearMap.ker L)
    (ξ₀ : Fin n → ZMod p)
    (F : (Fin n → ZMod p) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (H''₀ : Finset (Fin n → ZMod p)) {δ₁ α : ℝ} (hδ₁ : 0 ≤ δ₁) (hα : 0 ≤ α)
    (hH''₀_card : δ₁ * ((p : ℝ) ^ n) ≤ (H''₀.card : ℝ))
    (hH''₀ : ∀ h ∈ H''₀, α ≤ ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
      F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-((L h + ξ₀) ⬝ᵥ x))‖) :
    ∃ y₀ ξ₁ : Fin n → ZMod p,
      δ₁ * α ≤
        ‖((Nat.card W.toAddSubgroup : ℂ)⁻¹) *
          ∑ w ∈ (Set.toFinite (W.toAddSubgroup : Set (Fin n → ZMod p))).toFinset,
            F (y₀ + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_prime.pos) n
  let Wadd : AddSubgroup (Fin n → ZMod p) := W.toAddSubgroup
  let Wfin : Finset (Fin n → ZMod p) := (Set.toFinite (Wadd : Set (Fin n → ZMod p))).toFinset
  have hWfin_card : Wfin.card = Nat.card Wadd := by
    have hf : Wfin = Finset.univ.filter (fun w : Fin n → ZMod p ↦ w ∈ Wadd) := by
      ext w; simp [Wfin]
    rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hW_pos : (0 : ℝ) < (Nat.card Wadd : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  -- Step 1: Pigeonhole a coset `h₀ + W` containing at least `δ₁ * |W|` elements of `H''₀`
  let π : (Fin n → ZMod p) → (Fin n → ZMod p) ⧸ Wadd := QuotientAddGroup.mk
  have hquot_card : Nat.card ((Fin n → ZMod p) ⧸ Wadd) * Nat.card Wadd = p ^ n := by
    rw [← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Wadd,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsum_fib : ∑ q : (Fin n → ZMod p) ⧸ Wadd,
      (H''₀.filter (fun h : Fin n → ZMod p ↦ π h = q)).card = H''₀.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext h
      simp
    · intro q₁ _ q₂ _ hq
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro h ⟨_, rfl⟩ ⟨_, h2⟩
      exact hq h2
  have hex_q : ∃ q₀ : (Fin n → ZMod p) ⧸ Wadd,
      H''₀.card ≤ Nat.card ((Fin n → ZMod p) ⧸ Wadd) *
        (H''₀.filter (fun h : Fin n → ZMod p ↦ π h = q₀)).card := by
    by_contra hno
    push Not at hno
    have hlt : (∑ q : (Fin n → ZMod p) ⧸ Wadd,
          Nat.card ((Fin n → ZMod p) ⧸ Wadd) *
            (H''₀.filter (fun h : Fin n → ZMod p ↦ π h = q)).card) <
        ∑ _q : (Fin n → ZMod p) ⧸ Wadd, H''₀.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hno q
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨q₀, hq₀⟩ := hex_q
  let h₀ : Fin n → ZMod p := Quotient.out q₀
  have hh₀_mk : QuotientAddGroup.mk h₀ = q₀ := Quotient.out_eq q₀
  let W₀ : Finset (Fin n → ZMod p) := Wfin.filter (fun w : Fin n → ZMod p ↦ h₀ + w ∈ H''₀)
  have hW₀_sub : W₀ ⊆ Wfin := Finset.filter_subset _ _
  have hW₀_card_eq : W₀.card = (H''₀.filter (fun h : Fin n → ZMod p ↦ π h = q₀)).card := by
    refine Finset.card_bij (fun w _ ↦ h₀ + w) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.2, ?_⟩
      have hwW : w ∈ Wadd := (Set.Finite.mem_toFinset _).mp hw.1
      change QuotientAddGroup.mk (h₀ + w) = q₀
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hwW, add_zero, hh₀_mk]
    · intro h hh
      rw [Finset.mem_filter] at hh
      have hh_mk : QuotientAddGroup.mk h = q₀ := hh.2
      have hwW : -h₀ + h ∈ Wadd := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
          hh₀_mk, hh_mk, neg_add_cancel]
      refine ⟨-h₀ + h, ?_, add_neg_cancel_left h₀ h⟩
      rw [Finset.mem_filter]
      exact ⟨(Set.Finite.mem_toFinset _).mpr hwW, by simpa [add_neg_cancel_left] using hh.1⟩
  have hW₀_ge : δ₁ * (Nat.card Wadd : ℝ) ≤ (W₀.card : ℝ) := by
    have hq₀_real : (H''₀.card : ℝ) ≤
        (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) * (W₀.card : ℝ) := by
      rw [hW₀_card_eq]
      exact_mod_cast hq₀
    have hquot_real : (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) * (Nat.card Wadd : ℝ) =
        (p : ℝ) ^ n := by exact_mod_cast hquot_card
    have h1 : (δ₁ * (Nat.card Wadd : ℝ)) * (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) ≤
        (W₀.card : ℝ) * (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) := by
      calc (δ₁ * (Nat.card Wadd : ℝ)) * (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ)
          = δ₁ * ((Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) * (Nat.card Wadd : ℝ)) := by ring
        _ = δ₁ * ((p : ℝ) ^ n) := by rw [hquot_real]
        _ ≤ (H''₀.card : ℝ) := hH''₀_card
        _ ≤ (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) * (W₀.card : ℝ) := hq₀_real
        _ = (W₀.card : ℝ) * (Nat.card ((Fin n → ZMod p) ⧸ Wadd) : ℝ) := by ring
    exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr Nat.card_pos)
  -- Step 2: Average over `w ∈ W₀` and decompose `x ∈ V` into cosets `y + W`
  let v₀ : Fin n → ZMod p := L h₀ + ξ₀
  let Φ (y z : Fin n → ZMod p) : ℂ :=
    F (y + z + h₀) * ZMod.stdAddChar (-(v₀ ⬝ᵥ (y + z)))
  let Ψ (y z : Fin n → ZMod p) : ℂ := F (y + z)
  have hw_coset (w : Fin n → ZMod p) (hw : w ∈ W₀) :
      α ≤ ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
        ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖ := by
    have hwW : w ∈ Wadd := (Set.Finite.mem_toFinset _).mp (hW₀_sub hw)
    have hh_mem : h₀ + w ∈ H''₀ := (Finset.mem_filter.mp hw).2
    have hLw : L w = 0 := hWL hwW
    have hL_eq : L (h₀ + w) + ξ₀ = v₀ := by
      dsimp only [v₀]
      rw [map_add, hLw, add_zero]
    have h1 := hH''₀ (h₀ + w) hh_mem
    rw [hL_eq] at h1
    have hsplit (g : (Fin n → ZMod p) → ℂ) :
        (∑ x : Fin n → ZMod p, g x) =
          ((Nat.card Wadd : ℂ)⁻¹) * ∑ y : Fin n → ZMod p, ∑ z ∈ Wfin, g (y + z) := by
      have hswap : (∑ y : Fin n → ZMod p, ∑ z ∈ Wfin, g (y + z)) =
          ∑ z ∈ Wfin, ∑ y : Fin n → ZMod p, g (y + z) := Finset.sum_comm
      have hshift (z : Fin n → ZMod p) :
          (∑ y : Fin n → ZMod p, g (y + z)) = ∑ x : Fin n → ZMod p, g x :=
        Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl
      rw [hswap]
      simp_rw [hshift]
      rw [Finset.sum_const, hWfin_card, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    rw [hsplit] at h1
    refine h1.trans ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp_pos.le)
    rw [Finset.mul_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    have hphase_eq :
        ((Nat.card Wadd : ℂ)⁻¹ *
          ∑ z ∈ Wfin, F (y + z + (h₀ + w)) * starRingEnd ℂ (F (y + z)) *
            ZMod.stdAddChar (-(v₀ ⬝ᵥ (y + z)))) =
        ZMod.stdAddChar (v₀ ⬝ᵥ w) *
          ((Nat.card Wadd : ℂ)⁻¹ * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)) := by
      dsimp only [Φ, Ψ]
      rw [← mul_assoc, mul_comm (ZMod.stdAddChar (v₀ ⬝ᵥ w)) ((Nat.card Wadd : ℂ)⁻¹), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have ha : y + z + (h₀ + w) = y + (z + w) + h₀ := by abel
      have hexp : -(v₀ ⬝ᵥ (y + z)) = (v₀ ⬝ᵥ w) + -(v₀ ⬝ᵥ (y + (z + w))) := by
        rw [dotProduct_add v₀ y z, dotProduct_add v₀ y (z + w),
          dotProduct_add v₀ z w]
        ring
      rw [ha]
      calc F (y + (z + w) + h₀) * starRingEnd ℂ (F (y + z)) *
            ZMod.stdAddChar (-(v₀ ⬝ᵥ (y + z)))
          = F (y + (z + w) + h₀) * starRingEnd ℂ (F (y + z)) *
              (ZMod.stdAddChar (v₀ ⬝ᵥ w) * ZMod.stdAddChar (-(v₀ ⬝ᵥ (y + (z + w))))) := by
            rw [← AddChar.map_add_eq_mul, hexp]
        _ = ZMod.stdAddChar (v₀ ⬝ᵥ w) *
              (F (y + (z + w) + h₀) * ZMod.stdAddChar (-(v₀ ⬝ᵥ (y + (z + w)))) *
                starRingEnd ℂ (F (y + z))) := by ring
    rw [hphase_eq, norm_mul, AddChar.norm_apply, one_mul]
  have hex_y₀ : ∃ y₀ : Fin n → ZMod p,
      δ₁ * α ≤ (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
        ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y₀ (z + w) * starRingEnd ℂ (Ψ y₀ z)‖ := by
    have hsum_w : (W₀.card : ℝ) * α ≤
        (Nat.card Wadd : ℝ) * (((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
          (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
            ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖) := by
      calc (W₀.card : ℝ) * α
          = ∑ _w ∈ W₀, α := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W₀, ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
              ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖ :=
            Finset.sum_le_sum hw_coset
        _ ≤ ∑ w ∈ Wfin, ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
              ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hW₀_sub fun _ _ _ ↦ by positivity
        _ = (Nat.card Wadd : ℝ) * (((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
              (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
                ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            field_simp [hW_pos.ne', hp_pos.ne']
    have havg_y : δ₁ * α ≤ ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
        (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
          ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖ := by
      have h1 : (δ₁ * α) * (Nat.card Wadd : ℝ) ≤
          (((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
            (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
              ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖) *
            (Nat.card Wadd : ℝ) := by
        calc (δ₁ * α) * (Nat.card Wadd : ℝ)
            = (δ₁ * (Nat.card Wadd : ℝ)) * α := by ring
          _ ≤ (W₀.card : ℝ) * α := mul_le_mul_of_nonneg_right hW₀_ge hα
          _ ≤ _ := hsum_w
          _ = _ := by ring
      exact le_of_mul_le_mul_right h1 hW_pos
    by_contra hno
    push Not at hno
    have hlt : (∑ y : Fin n → ZMod p, (Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
          ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y (z + w) * starRingEnd ℂ (Ψ y z)‖) <
        ∑ _y : Fin n → ZMod p, δ₁ * α :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hno y
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hp_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at hmul
    exact not_lt.mpr havg_y hmul
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  -- Step 3: Plancherel on `W ≃ₗ[ZMod p] (Fin d → ZMod p)` and character extension to `V`
  let d : ℕ := Module.finrank (ZMod p) W
  let eW : W ≃ₗ[ZMod p] (Fin d → ZMod p) := (Module.finBasis (ZMod p) W).equivFun
  have hcardW_pd : Nat.card Wadd = p ^ d := by
    have h1 : Fintype.card W = Fintype.card (Fin d → ZMod p) := Fintype.card_congr eW.toEquiv
    rw [Nat.card_eq_fintype_card]
    change Fintype.card W = p ^ d
    simpa [ZMod.card, Fintype.card_fin] using h1
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hp_prime.pos) d
  let φ' : (Fin d → ZMod p) → ℂ := fun u ↦ Φ y₀ (eW.symm u : Fin n → ZMod p)
  let ψ' : (Fin d → ZMod p) → ℂ := fun u ↦ Ψ y₀ (eW.symm u : Fin n → ZMod p)
  have hφ'_bound (u : Fin d → ZMod p) : ‖φ' u‖ ≤ 1 := by
    dsimp only [φ', Φ]
    rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hF _
  have hψ'_bound (u : Fin d → ZMod p) : ‖ψ' u‖ ≤ 1 := hF _
  have hW_to_Fd (w : W) :
      (∑ z ∈ Wfin, Φ y₀ (z + (w : Fin n → ZMod p)) * starRingEnd ℂ (Ψ y₀ z)) =
        ∑ u : Fin d → ZMod p, φ' (u + eW w) * starRingEnd ℂ (ψ' u) := by
    have hsub_sum : (∑ z ∈ Wfin, Φ y₀ (z + (w : Fin n → ZMod p)) * starRingEnd ℂ (Ψ y₀ z)) =
        ∑ z : W, Φ y₀ ((z : Fin n → ZMod p) + (w : Fin n → ZMod p)) *
          starRingEnd ℂ (Ψ y₀ (z : Fin n → ZMod p)) := by
      refine Finset.sum_bij (fun z hz ↦ ⟨z, (Set.Finite.mem_toFinset _).mp hz⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h) ?_
        (fun _ _ ↦ rfl)
      intro z _
      exact ⟨(z : Fin n → ZMod p), (Set.Finite.mem_toFinset _).mpr z.2, by ext; rfl⟩
    rw [hsub_sum]
    refine Fintype.sum_equiv eW.toEquiv _ _ fun z ↦ ?_
    simp [φ', ψ']
  have hex_γ : ∃ γ : Fin d → ZMod p,
      (δ₁ * α) ^ 2 ≤
        ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ ^ 2 := by
    have hcs_w : (δ₁ * α) ^ 2 ≤ ((p : ℝ) ^ d)⁻¹ * ∑ v : Fin d → ZMod p,
        ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖ ^ 2 := by
      have hrew : ((Nat.card Wadd : ℝ)⁻¹ * ∑ w ∈ Wfin,
            ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y₀ (z + w) * starRingEnd ℂ (Ψ y₀ z)‖) =
          ((p : ℝ) ^ d)⁻¹ * ∑ v : Fin d → ZMod p,
            ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖ := by
        rw [hcardW_pd, Nat.cast_pow]
        congr 1
        have hsub_sum : (∑ w ∈ Wfin,
              ‖(((p ^ d : ℕ) : ℂ)⁻¹) * ∑ z ∈ Wfin, Φ y₀ (z + w) * starRingEnd ℂ (Ψ y₀ z)‖) =
            ∑ w : W, ‖(((p ^ d : ℕ) : ℂ)⁻¹) *
              ∑ z ∈ Wfin, Φ y₀ (z + (w : Fin n → ZMod p)) * starRingEnd ℂ (Ψ y₀ z)‖ := by
          refine Finset.sum_bij (fun w hw ↦ ⟨w, (Set.Finite.mem_toFinset _).mp hw⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h) ?_
            (fun _ _ ↦ rfl)
          intro w _
          exact ⟨(w : Fin n → ZMod p), (Set.Finite.mem_toFinset _).mpr w.2, by ext; rfl⟩
        rw [hsub_sum]
        refine Fintype.sum_equiv eW.toEquiv _ _ fun w ↦ ?_
        simp [hW_to_Fd w]
      rw [hrew] at hy₀
      have hsq := pow_le_pow_left₀ (mul_nonneg hδ₁ hα) hy₀ 2
      conv_rhs at hsq => rw [mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → ZMod p))
        (fun _ ↦ (1 : ℝ))
        (fun v ↦ ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖)
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, one_mul] at hcs
      have hexp : (((p : ℝ) ^ d)⁻¹ ^ 2) * (((p : ℝ) ^ d) * ∑ v : Fin d → ZMod p,
            ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖ ^ 2) =
          ((p : ℝ) ^ d)⁻¹ * ∑ v : Fin d → ZMod p,
            ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖ ^ 2 := by
        field_simp [hpd_pos.ne']
      exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg ((p : ℝ) ^ d)⁻¹)).trans_eq hexp)
    -- Plancherel on `Fin d → ZMod p`
    let sd : ℂ := (((p : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
    have hsd_sq : sd * sd * (p ^ d : ℂ) = 1 := by
      have hp1 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_c : (p : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
      have h1 : ((p : ℝ) ^ (-(d : ℝ) / 2)) * ((p : ℝ) ^ (-(d : ℝ) / 2)) = ((p : ℝ) ^ d)⁻¹ := by
        rw [← Real.rpow_add hp1, show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring,
          Real.rpow_neg hp1.le, Real.rpow_natCast]
      dsimp only [sd]
      rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast, inv_mul_cancel₀ hp_c]
    have hconv_dft (v : Fin d → ZMod p) :
        (∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)) =
          ∑ γ : Fin d → ZMod p,
            ZMod.prodDFT φ' γ * starRingEnd ℂ (ZMod.prodDFT ψ' γ) * ZMod.stdAddChar (γ ⬝ᵥ v) := by
      have hphi_shift : (∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)) =
          ∑ u : Fin d → ZMod p, ∑ α : Fin d → ZMod p, ∑ β : Fin d → ZMod p,
            (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
              ZMod.stdAddChar (α ⬝ᵥ v) * ZMod.stdAddChar ((α - β) ⬝ᵥ u)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [add_comm u v, ← ZMod.sum_prodDFT_mul_stdAddChar φ' (v + u),
          ← ZMod.sum_prodDFT_mul_stdAddChar ψ' u]
        rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal, conj_stdAddChar]
        have hexp : α ⬝ᵥ (v + u) + -(β ⬝ᵥ u) = (α ⬝ᵥ v) + ((α - β) ⬝ᵥ u) := by
          rw [dotProduct_add, sub_dotProduct]; ring
        calc (sd * (ZMod.prodDFT φ' α * ZMod.stdAddChar (α ⬝ᵥ (v + u))) * sd) *
              (starRingEnd ℂ (ZMod.prodDFT ψ' β) * ZMod.stdAddChar (-(β ⬝ᵥ u)))
            = (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                (ZMod.stdAddChar (α ⬝ᵥ (v + u)) * ZMod.stdAddChar (-(β ⬝ᵥ u)))) := by ring
          _ = (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                (ZMod.stdAddChar (α ⬝ᵥ v) * ZMod.stdAddChar ((α - β) ⬝ᵥ u))) := by
              rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_add_eq_mul]
          _ = (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                ZMod.stdAddChar (α ⬝ᵥ v) * ZMod.stdAddChar ((α - β) ⬝ᵥ u)) := by ring
      rw [hphi_shift, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner (β : Fin d → ZMod p) :
          (∑ u : Fin d → ZMod p,
            (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
              ZMod.stdAddChar (α ⬝ᵥ v) * ZMod.stdAddChar ((α - β) ⬝ᵥ u))) =
          if α = β then
            ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) * ZMod.stdAddChar (α ⬝ᵥ v)
          else 0 := by
        simp_rw [← Finset.mul_sum]
        rw [ZMod.sum_stdAddChar_dotProduct]
        simp only [sub_eq_zero]
        split_ifs with hβ
        · calc (sd * sd) * (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                ZMod.stdAddChar (α ⬝ᵥ v) * (p ^ d : ℂ))
              = (ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                  ZMod.stdAddChar (α ⬝ᵥ v)) * (sd * sd * (p ^ d : ℂ)) := by ring
            _ = ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) *
                  ZMod.stdAddChar (α ⬝ᵥ v) := by rw [hsd_sq, mul_one]
        · simp
      rw [Finset.sum_congr rfl fun β _ ↦ hinner β]
      exact Fintype.sum_ite_eq α
        (fun β ↦ ZMod.prodDFT φ' α * starRingEnd ℂ (ZMod.prodDFT ψ' β) * ZMod.stdAddChar (α ⬝ᵥ v))
    have hpl_v : ((p : ℝ) ^ d)⁻¹ * ∑ v : Fin d → ZMod p,
          ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, φ' (u + v) * starRingEnd ℂ (ψ' u)‖ ^ 2 =
        (((p : ℝ) ^ d)⁻¹ ^ 2) * ∑ γ : Fin d → ZMod p,
          ‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 := by
      simp_rw [hconv_dft, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow,
        ← Finset.mul_sum]
      have hre (v : Fin d → ZMod p) :
          ‖∑ γ : Fin d → ZMod p,
              ZMod.prodDFT φ' γ * starRingEnd ℂ (ZMod.prodDFT ψ' γ) *
                ZMod.stdAddChar (γ ⬝ᵥ v)‖ ^ 2 =
            ((∑ γ₁ : Fin d → ZMod p,
                ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) *
                  ZMod.stdAddChar (γ₁ ⬝ᵥ v)) *
              starRingEnd ℂ (∑ γ₂ : Fin d → ZMod p,
                ZMod.prodDFT φ' γ₂ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₂) *
                  ZMod.stdAddChar (γ₂ ⬝ᵥ v))).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        simp
      simp_rw [hre, ← Complex.re_sum]
      have hexp_v : (∑ v : Fin d → ZMod p,
            (∑ γ₁ : Fin d → ZMod p,
              ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) *
                ZMod.stdAddChar (γ₁ ⬝ᵥ v)) *
            starRingEnd ℂ (∑ γ₂ : Fin d → ZMod p,
              ZMod.prodDFT φ' γ₂ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₂) *
                ZMod.stdAddChar (γ₂ ⬝ᵥ v))) =
          (p ^ d : ℂ) * ∑ γ : Fin d → ZMod p,
            ((‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 : ℝ) : ℂ) := by
        have hterm (v : Fin d → ZMod p) :
            (∑ γ₁ : Fin d → ZMod p,
              ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) *
                ZMod.stdAddChar (γ₁ ⬝ᵥ v)) *
            starRingEnd ℂ (∑ γ₂ : Fin d → ZMod p,
              ZMod.prodDFT φ' γ₂ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₂) *
                ZMod.stdAddChar (γ₂ ⬝ᵥ v)) =
            ∑ γ₁ : Fin d → ZMod p, ∑ γ₂ : Fin d → ZMod p,
              (ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT φ' γ₂) *
                (starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) * ZMod.prodDFT ψ' γ₂)) *
                ZMod.stdAddChar ((γ₁ - γ₂) ⬝ᵥ v) := by
          simp_rw [Finset.sum_mul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_stdAddChar]
          have hexp : (γ₁ ⬝ᵥ v) + -(γ₂ ⬝ᵥ v) = (γ₁ - γ₂) ⬝ᵥ v := by
            rw [sub_dotProduct]; ring
          calc ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) *
                ZMod.stdAddChar (γ₁ ⬝ᵥ v) *
                (starRingEnd ℂ (ZMod.prodDFT φ' γ₂) * ZMod.prodDFT ψ' γ₂ *
                  ZMod.stdAddChar (-(γ₂ ⬝ᵥ v)))
              = (ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT φ' γ₂) *
                  (starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) * ZMod.prodDFT ψ' γ₂)) *
                  (ZMod.stdAddChar (γ₁ ⬝ᵥ v) * ZMod.stdAddChar (-(γ₂ ⬝ᵥ v))) := by ring
            _ = (ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT φ' γ₂) *
                  (starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) * ZMod.prodDFT ψ' γ₂)) *
                  ZMod.stdAddChar ((γ₁ - γ₂) ⬝ᵥ v) := by
                rw [← AddChar.map_add_eq_mul, hexp]
        simp_rw [hterm]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ZMod.sum_stdAddChar_dotProduct, sub_eq_zero]
        have hinner (γ₂ : Fin d → ZMod p) :
            (ZMod.prodDFT φ' γ₁ * starRingEnd ℂ (ZMod.prodDFT φ' γ₂) *
              (starRingEnd ℂ (ZMod.prodDFT ψ' γ₁) * ZMod.prodDFT ψ' γ₂)) *
              (if γ₁ = γ₂ then (p ^ d : ℂ) else 0) =
            if γ₁ = γ₂ then
              (p ^ d : ℂ) * ((‖ZMod.prodDFT φ' γ₁‖ ^ 2 * ‖ZMod.prodDFT ψ' γ₁‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
          by_cases hγ : γ₁ = γ₂
          · subst hγ
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            rw [Complex.mul_conj', Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow,
              Complex.ofReal_pow]
            ring
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hγ),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hγ), mul_zero]
        simp_rw [hinner]
        rw [Fintype.sum_ite_eq γ₁]
      rw [hexp_v]
      have hre_sum : (∑ γ : Fin d → ZMod p,
            ((‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 : ℝ) : ℂ)).re =
          ∑ γ : Fin d → ZMod p, ‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
      have hre_mul : ((p ^ d : ℂ) * ∑ γ : Fin d → ZMod p,
            ((‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 : ℝ) : ℂ)).re =
          ((p : ℝ) ^ d) * ∑ γ : Fin d → ZMod p,
            ‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 := by
        rw [show (p ^ d : ℂ) = (((p : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, hre_sum]
      rw [hre_mul]
      field_simp [hpd_pos.ne']
    have hdft_ψ (γ : Fin d → ZMod p) :
        ((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT ψ' γ‖ ^ 2 =
          ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ ^ 2 := by
      rw [ZMod.prodDFT_apply, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        mul_pow, mul_pow]
      have hp1 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hrpow : ((p : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((p : ℝ) ^ d)⁻¹ := by
        rw [sq, ← Real.rpow_add hp1, show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring,
          Real.rpow_neg hp1.le, Real.rpow_natCast]
      rw [hrpow]
      field_simp [hpd_pos.ne']
    have hφ'_mass : ((p : ℝ) ^ d)⁻¹ * ∑ γ : Fin d → ZMod p, ‖ZMod.prodDFT φ' γ‖ ^ 2 ≤ 1 := by
      rw [ZMod.sum_norm_prodDFT_sq φ']
      calc ((p : ℝ) ^ d)⁻¹ * ∑ u : Fin d → ZMod p, ‖φ' u‖ ^ 2
          ≤ ((p : ℝ) ^ d)⁻¹ * ∑ _u : Fin d → ZMod p, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun u _ ↦ pow_le_one₀ (norm_nonneg _) (hφ'_bound u))
              (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
            exact inv_mul_cancel₀ hpd_pos.ne'
    rcases eq_or_lt_of_le (mul_nonneg hδ₁ hα) with h0 | hpos_da
    · refine ⟨0, ?_⟩
      rw [← h0, zero_pow two_ne_zero]
      exact sq_nonneg _
    by_contra hno
    push Not at hno
    have hlt : (((p : ℝ) ^ d)⁻¹ ^ 2) * ∑ γ : Fin d → ZMod p,
          ‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2 < (δ₁ * α) ^ 2 := by
      have hterm_le (γ : Fin d → ZMod p) :
          (((p : ℝ) ^ d)⁻¹ ^ 2) * (‖ZMod.prodDFT φ' γ‖ ^ 2 * ‖ZMod.prodDFT ψ' γ‖ ^ 2) =
            (((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2) *
              ‖((p ^ d : ℂ)⁻¹) *
                ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ ^ 2 := by
        rw [← hdft_ψ γ]
        field_simp [hpd_pos.ne']
      rw [Finset.mul_sum]
      simp_rw [hterm_le]
      by_cases hex_pos : ∃ γ : Fin d → ZMod p, 0 < ((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2
      · obtain ⟨γ₀, hγ₀⟩ := hex_pos
        calc (∑ γ : Fin d → ZMod p, (((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2) *
                ‖((p ^ d : ℂ)⁻¹) *
                  ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ ^ 2)
            < ∑ γ : Fin d → ZMod p,
                (((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2) * (δ₁ * α) ^ 2 :=
              Finset.sum_lt_sum
                (fun γ _ ↦ mul_le_mul_of_nonneg_left (hno γ).le (by positivity))
                ⟨γ₀, Finset.mem_univ γ₀, mul_lt_mul_of_pos_left (hno γ₀) hγ₀⟩
          _ = (((p : ℝ) ^ d)⁻¹ * ∑ γ : Fin d → ZMod p, ‖ZMod.prodDFT φ' γ‖ ^ 2) *
                (δ₁ * α) ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ 1 * (δ₁ * α) ^ 2 := mul_le_mul_of_nonneg_right hφ'_mass (sq_nonneg _)
          _ = (δ₁ * α) ^ 2 := one_mul _
      · push Not at hex_pos
        have hzero : (∑ γ : Fin d → ZMod p, (((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2) *
              ‖((p ^ d : ℂ)⁻¹) *
                ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have hw0 : ((p : ℝ) ^ d)⁻¹ * ‖ZMod.prodDFT φ' γ‖ ^ 2 = 0 :=
            le_antisymm (hex_pos γ) (by positivity)
          rw [hw0, zero_mul]
        rw [hzero]
        exact sq_pos_of_pos hpos_da
    exact not_lt.mpr (hcs_w.trans_eq hpl_v) hlt
  obtain ⟨γ, hγ⟩ := hex_γ
  -- Extend linear functional `w ↦ γ ⬝ᵥ eW w` on `W` to `x ↦ ξ₁ ⬝ᵥ x` on `Fin n → ZMod p`
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let πW : (Fin n → ZMod p) →ₗ[ZMod p] W := W.projectionOnto U hWU
  let ξ₁ : Fin n → ZMod p := fun i ↦ γ ⬝ᵥ eW (πW (Pi.single i 1))
  have hξ₁_dot (w : W) : ξ₁ ⬝ᵥ (w : Fin n → ZMod p) = γ ⬝ᵥ eW w := by
    have hw_pi : πW (w : Fin n → ZMod p) = w := Submodule.projectionOnto_apply_left hWU w
    have hx : (w : Fin n → ZMod p) =
        ∑ i : Fin n, (w : Fin n → ZMod p) i • Pi.single i (1 : ZMod p) :=
      pi_eq_sum_univ' (w : Fin n → ZMod p)
    conv_rhs => rw [← hw_pi, hx, map_sum, map_sum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, ξ₁,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨y₀, ξ₁, ?_⟩
  have hnorm_eq :
      ‖((Nat.card Wadd : ℂ)⁻¹) * ∑ w ∈ Wfin, F (y₀ + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ =
        ‖((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u))‖ := by
    rw [hcardW_pd, Nat.cast_pow]
    congr 2
    have hsub_sum : (∑ w ∈ Wfin, F (y₀ + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) =
        ∑ w : W, F (y₀ + (w : Fin n → ZMod p)) *
          ZMod.stdAddChar (-(ξ₁ ⬝ᵥ (w : Fin n → ZMod p))) := by
      refine Finset.sum_bij (fun w hw ↦ ⟨w, (Set.Finite.mem_toFinset _).mp hw⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h) ?_
        (fun _ _ ↦ rfl)
      intro w _
      exact ⟨(w : Fin n → ZMod p), (Set.Finite.mem_toFinset _).mpr w.2, by ext; rfl⟩
    rw [hsub_sum]
    refine Fintype.sum_equiv eW.toEquiv _ _ fun w ↦ ?_
    dsimp only [ψ', Ψ]
    simp [hξ₁_dot w]
  rw [hnorm_eq]
  nlinarith [norm_nonneg
    (((p ^ d : ℂ)⁻¹) * ∑ u : Fin d → ZMod p, ψ' u * ZMod.stdAddChar (-(γ ⬝ᵥ u)))]

end SkewKernelSymmetry

end Papers.arxiv_2404_02244

end
