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

public import Papers.arxiv_2411_16379.BlockAnalysis

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Characteristic $2$ Degree-$1$ Lifting and the Generic Non-Lifting Case ($1 \le n \le p - 3$)

Formalization of `Theorem \label{p=2case}` (lines 324--329) and
`Proposition \label{the generic case}` (lines 368--380) of Parker--van Beek (`arXiv:2411.16379`).

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadicInt_polyRepFp_two_one_one`,
  `Papers.arxiv_2411_16379.liftsToPadic_polyRepFp_two_one_one`,
  `Papers.arxiv_2411_16379.liftsModPow_polyRepFp_two_one_one`: $V_1(2)$ lifts to $\mathbb{Z}_2$,
  $\mathbb{Q}_2$, and $\mathbb{Z}/2^s\mathbb{Z}$ for all $s \ge 1$.
- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_charTwo_degOne`,
  `Papers.arxiv_2411_16379.charTwo_degreeOne_lifting_iff`: $V_1(2^r)$ lifts to
  $\mathbb{Z}/2^s\mathbb{Z}$ ($s > 1$) if and only if $r = 1$.
- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_generic`,
  `Papers.arxiv_2411_16379.not_liftsModPow_polyRepFp_generic`,
  `Papers.arxiv_2411_16379.not_liftsToPadic_polyRepFp_generic`: for odd primes $p > 3$ and
  $1 \le n \le p - 3$, $V_n(p^r)$ does not lift.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4, `Theorem \label{p=2case}`
  (lines 324--329) and `Proposition \label{the generic case}` (lines 368--380).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section CharTwoDegreeOne

/-- $V_1(2)$ is projective over $\mathbb{F}_2\mathrm{SL}_2(2)$ and hence lifts to
$\mathbb{Z}_2$. -/
theorem liftsToPadicInt_polyRepFp_two_one_one :
    LiftsToPadicInt 2 (polyRepFp 2 1 1) := by
  have : Module.Finite (GaloisField 2 1) (PolySpace 2 1 1) :=
    Module.Finite.of_basis (polyMonomialBasis 2 1 1)
  have : Module.Finite (ZMod 2) (PolySpace 2 1 1) := Module.Finite.trans (GaloisField 2 1) _
  have : Module.Projective (MonoidAlgebra (ZMod 2) (SL2 2 1))
      (polyRepFp 2 1 1).asModule := by
    simpa using polyRepFp_projective_steinberg 2
  exact liftsToPadicInt_of_projective (polyRepFp 2 1 1)

/-- $V_1(2)$ lifts to a $\mathbb{Q}_2\mathrm{SL}_2(2)$-representation
(`LiftingRepresentations.tex`). -/
theorem liftsToPadic_polyRepFp_two_one_one :
    LiftsToPadic 2 (polyRepFp 2 1 1) :=
  liftsToPadic_of_liftsToPadicInt liftsToPadicInt_polyRepFp_two_one_one

/-- $V_1(2)$ lifts to $\mathbb{Z}/2^s\mathbb{Z}$ for all $s \ge 1$. -/
theorem liftsModPow_polyRepFp_two_one_one (s : ℕ) (hs : 1 ≤ s) :
    LiftsModPow 2 s (polyRepFp 2 1 1) :=
  liftsToPadicInt_implies_liftsModPow liftsToPadicInt_polyRepFp_two_one_one s hs

private lemma blockEntry_lower_tri_mul_one_one {R : Type*} [CommRing R] (r : ℕ)
    (A B : Matrix (Fin (2 * r)) (Fin (2 * r)) R)
    (hA01 : blockEntry 1 r A 0 1 = 0) (hB01 : blockEntry 1 r B 0 1 = 0) :
    blockEntry 1 r (A * B) 0 1 = 0 ∧
      blockEntry 1 r (A * B) 0 0 = blockEntry 1 r A 0 0 * blockEntry 1 r B 0 0 ∧
      blockEntry 1 r (A * B) 1 1 = blockEntry 1 r A 1 1 * blockEntry 1 r B 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blockEntry_mul, Fin.sum_univ_two, hA01, hB01, zero_mul, mul_zero, add_zero]
  · rw [blockEntry_mul, Fin.sum_univ_two, hA01, zero_mul, add_zero]
  · rw [blockEntry_mul, Fin.sum_univ_two, hB01, mul_zero, zero_add]

/-- For $r \ge 2$, $V_1(2^r)$ does not lift to $\mathbb{Z}/4\mathbb{Z}$. -/
theorem not_liftsModPow_two_polyRepFp_charTwo_degOne {r : ℕ} (hr : 2 ≤ r) :
    ¬ LiftsModPow 2 2 (polyRepFp 2 r 1) := by
  classical
  intro hLift
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨lam, hlam_ord, _⟩ := exists_primitive_fieldMulMatrixGL 2 r hr1
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := 2) (r := r) (n := 1) hr1 lam hLift
  have hQ01 : blockEntry 1 r D.Q 0 1 = 0 := by
    have h0 := D.orderP_row0 0
    rw [Fin.sum_univ_two, show 2 - 1 = 1 by decide, pow_one,
      pascalSubOne_apply_of_le (ZMod 2) (le_refl 0),
      pascalSubOne_apply_of_lt (ZMod 2) (by decide : (0 : Fin 2).1 < (1 : Fin 2).1)] at h0
    simpa using h0
  have hQdiag : (1 : Matrix (Fin r) (Fin r) (ZMod 2)) +
      blockEntry 1 r D.Q 0 0 + blockEntry 1 r D.Q 1 1 = 0 := by
    have h1 := D.orderP_row1 le_rfl 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simp only [↓reduceIte, show 2 - 2 = 0 by decide, show 2 - 1 = 1 by decide,
      pow_zero, pow_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_smul, mul_zero, add_zero, one_smul, mul_one] at h1
    rw [pascalSubOne_apply_of_le (ZMod 2) (by decide : (0 : Fin 2).1 ≤ (0 : Fin 2).1),
      pascalSubOne_apply_of_lt (ZMod 2) (by decide : (0 : Fin 2).1 < (1 : Fin 2).1)] at h1
    simp only [zero_smul, mul_zero] at h1
    simpa [add_assoc] using h1
  have hpi_sum : (1 : GaloisField 2 r) + pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) +
      pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) = 0 := by
    have h := congrArg (pi0 2 r hr1) hQdiag
    rw [map_add, map_add, map_zero, pi0_one] at h
    exact h
  have hlam2_ne : lam.1 ^ 2 ≠ 1 := by
    intro h1
    have hsq : lam ^ 2 = 1 := Units.ext (by simpa using h1)
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    rw [hlam_ord] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have h4 : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  have h1lam_ne : 1 + lam.1 ^ 2 ≠ 0 := by
    intro h0
    apply hlam2_ne
    have h2 : (2 : GaloisField 2 r) = 0 := CharP.cast_eq_zero (GaloisField 2 r) 2
    calc lam.1 ^ 2 = 0 + lam.1 ^ 2 := (zero_add _).symm
      _ = (1 + 1) + lam.1 ^ 2 := by rw [← two_mul, mul_one, h2]
      _ = 1 + (1 + lam.1 ^ 2) := by ring
      _ = 1 := by rw [h0, add_zero]
  let u : (GaloisField 2 r)ˣ := Units.mk0 (1 + lam.1 ^ 2) h1lam_ne
  have hlam2_ord : orderOf (lam ^ 2) = 2 ^ r - 1 := by
    rw [orderOf_pow' lam (by decide), hlam_ord]
    have hcop : Nat.Coprime (2 ^ r - 1) 2 := by
      refine Nat.coprime_of_dvd fun q hqp hqd1 hqd2 ↦ ?_
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqd2
      subst hq2
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      rw [← Nat.sub_add_cancel hpow] at h2dvd
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hqd1).mp h2dvd)
    rw [hcop.gcd_eq_one, Nat.div_one]
  have hcard : Nat.card (GaloisField 2 r)ˣ = 2 ^ r - 1 := by
    rw [Nat.card_units, GaloisField.card 2 r (by omega)]
  have hgen : Subgroup.zpowers (lam ^ 2) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hlam2_ord, hcard])
  have hu_mem : u ∈ Subgroup.zpowers (lam ^ 2) := hgen.symm ▸ Subgroup.mem_top u
  obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
  let N0 : ℕ := 2 ^ r - 1
  have hN0 : 0 < N0 := Nat.sub_pos_of_lt (by
    have h4 : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega)
  let m : ℕ := (k0 % (N0 : ℤ)).toNat
  have hm_nat : (lam ^ 2) ^ m = u := by
    have hmod_nonneg : 0 ≤ k0 % (N0 : ℤ) := Int.emod_nonneg k0 (Int.ofNat_ne_zero.mpr hN0.ne')
    have hmod_eq : (m : ℤ) = k0 % (N0 : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hord_pow : (lam ^ 2) ^ N0 = 1 := by
      dsimp only [N0]; rw [← hlam2_ord]; exact pow_orderOf_eq_one _
    calc (lam ^ 2) ^ m = (lam ^ 2) ^ (m : ℤ) := (zpow_natCast _ _).symm
      _ = (lam ^ 2) ^ (k0 % (N0 : ℤ)) := by rw [hmod_eq]
      _ = (lam ^ 2) ^ ((N0 : ℤ) * (k0 / N0) + k0 % N0) := by
          rw [zpow_add, zpow_mul, zpow_natCast, hord_pow, one_zpow, one_mul]
      _ = (lam ^ 2) ^ k0 := by rw [Int.mul_ediv_add_emod]
      _ = u := hk0
  have hm_val : (lam.1 ^ 2) ^ m = 1 + lam.1 ^ 2 := by
    simpa [u] using congrArg Units.val hm_nat
  let g : ℕ → SL2 2 r := fun k ↦ (gammaSL 2 r lam)⁻¹ ^ k * alphaSL 2 r * gammaSL 2 r lam ^ k
  have hg_prod : g 0 * g 1 * g m = 1 := by
    simp only [g, gammaSL_inv_pow_mul_alphaSL_mul_gammaSL_pow, sl2L_mul, pow_zero, pow_one, hm_val]
    have h2 : (2 : GaloisField 2 r) = 0 := CharP.cast_eq_zero (GaloisField 2 r) 2
    have hzero : 1 + lam.1 ^ 2 + (1 + lam.1 ^ 2) = 0 := by
      calc 1 + lam.1 ^ 2 + (1 + lam.1 ^ 2) = 2 * (1 + lam.1 ^ 2) := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [hzero, sl2L_zero]
  have hθ_prod : (D.θ (g 0) * D.θ (g 1) * D.θ (g m) :
      Matrix.GeneralLinearGroup (Fin ((1 + 1) * r)) (ZMod (2 ^ 2))).1 = 1 := by
    rw [← map_mul, ← map_mul, hg_prod, map_one, Units.val_one]
  let c : Matrix.GeneralLinearGroup (Fin ((1 + 1) * r)) (ZMod (2 ^ 2)) := D.θ (gammaSL 2 r lam)
  have hc_val : c.1 = blockDiagMat 1 r fun u ↦ (D.C ^ ((1 : ℤ) - 2 * (u.1 : ℤ))).1 := D.hθ_gamma
  have hcinv_val : c⁻¹.1 = blockDiagMat 1 r fun u ↦ (D.C ^ (-((1 : ℤ) - 2 * (u.1 : ℤ)))).1 := by
    let B := blockDiagMat 1 r fun u ↦ (D.C ^ (-((1 : ℤ) - 2 * (u.1 : ℤ)))).1
    have hmul : c.1 * B = 1 := by
      rw [hc_val, blockDiagMat_mul]; simp [← Units.val_mul, ← zpow_add]
    calc c⁻¹.1 = c⁻¹.1 * (c.1 * B) := by rw [hmul, mul_one]
      _ = (c⁻¹ * c).1 * B := by rw [← Matrix.mul_assoc, Units.val_mul]
      _ = B := by rw [inv_mul_cancel, Units.val_one, one_mul]
  let π := ZMod.castHom (dvd_pow_self 2 (by decide : 2 ≠ 0)) (ZMod 2)
  let Cbar := fieldMulMatrixGL 2 r hr1 lam
  have hCpow : ∀ e : ℤ, ((D.C ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod (2 ^ 2))).1).map π =
      (Cbar ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod 2)).1 := fun e ↦ by
    have hm := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin r) (ZMod 2) ↦ (M : Matrix (Fin r) (Fin r) (ZMod 2)))
      (map_zpow (glReduceModPow 2 2 r (by decide)) D.C e)
    rw [D.hC_red] at hm
    ext a b; rw [Matrix.map_apply]
    have hpt := congrFun (congrFun hm a) b
    rw [glReduceModPow_apply_entry] at hpt
    exact hpt
  let a₀ : Matrix (Fin ((1 + 1) * r)) (Fin ((1 + 1) * r)) (ZMod (2 ^ 2)) :=
    blockKron 1 r (pascalSubOne (ZMod (2 ^ 2)) 2) 1
  have ha₀_01 : blockEntry 1 r a₀ 0 1 = 0 := by
    dsimp only [a₀]; rw [blockEntry_blockKron, pascalSubOne_apply_of_le _ (by decide), zero_smul]
  have ha₀_00 : blockEntry 1 r a₀ 0 0 = 0 := by
    dsimp only [a₀]; rw [blockEntry_blockKron, pascalSubOne_apply_of_le _ (le_refl 0), zero_smul]
  have ha₀_11 : blockEntry 1 r a₀ 1 1 = 0 := by
    dsimp only [a₀]; rw [blockEntry_blockKron, pascalSubOne_apply_of_le _ (le_refl 1), zero_smul]
  have hc_pow : ∀ k : ℕ, (c ^ k).1 =
      blockDiagMat 1 r fun u ↦ (D.C ^ (((1 : ℤ) - 2 * (u.1 : ℤ)) * k)).1 := fun k ↦ by
    induction k with
    | zero => simp [blockDiagMat_one]
    | succ k ih =>
      rw [pow_succ _ k, Units.val_mul, ih, hc_val, blockDiagMat_mul]
      congr 1; funext u; rw [← Units.val_mul, ← zpow_add]
      exact congrArg (fun e : ℤ ↦ (D.C ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod (2 ^ 2))).1)
        (by push_cast; ring)
  have hcinv_pow : ∀ k : ℕ, (c⁻¹ ^ k).1 =
      blockDiagMat 1 r fun u ↦ (D.C ^ (-((1 : ℤ) - 2 * (u.1 : ℤ)) * k)).1 := fun k ↦ by
    induction k with
    | zero => simp [blockDiagMat_one]
    | succ k ih =>
      rw [pow_succ _ k, Units.val_mul, ih, hcinv_val, blockDiagMat_mul]
      congr 1; funext u; rw [← Units.val_mul, ← zpow_add]
      exact congrArg (fun e : ℤ ↦ (D.C ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod (2 ^ 2))).1)
        (by push_cast; ring)
  have hM_form : ∀ k : ℕ,
      let X0 (k : ℕ) := (Cbar ^ (-(k : ℤ))).1 * blockEntry 1 r D.Q 0 0 * (Cbar ^ (k : ℤ)).1
      let X1 (k : ℕ) := (Cbar ^ (k : ℤ)).1 * blockEntry 1 r D.Q 1 1 * (Cbar ^ (-(k : ℤ))).1
      let Mk : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod (2 ^ 2)) := (D.θ (g k)).1
      blockEntry 1 r Mk 0 1 = 0 ∧
        blockEntry 1 r Mk 0 0 = 1 + pMulLift 2 (X0 k) ∧
        blockEntry 1 r Mk 1 1 = 1 + pMulLift 2 (X1 k) := fun k ↦ by
    have hMk : (D.θ (g k)).1 = (c⁻¹ ^ k).1 * (1 + a₀ + pMulLift 2 D.Q) * (c ^ k).1 := by
      dsimp only [g, c]
      rw [map_mul, map_mul, map_pow, map_pow, map_inv, Units.val_mul, Units.val_mul, D.hθ_alpha]
    have hblk : ∀ (u v : Fin 2),
        blockEntry 1 r ((D.θ (g k)).1) u v =
          (D.C ^ (-((1 : ℤ) - 2 * (u.1 : ℤ)) * k)).1 *
            (blockEntry 1 r (1 + a₀ + pMulLift 2 D.Q) u v) *
            (D.C ^ (((1 : ℤ) - 2 * (v.1 : ℤ)) * k)).1 := fun u v ↦ by
      rw [hMk, Matrix.mul_assoc, hcinv_pow, hc_pow, blockEntry_blockDiagMat_mul,
        blockEntry_mul_blockDiagMat, ← Matrix.mul_assoc]
    have hinv_block : ∀ (u : Fin 2),
        (D.C ^ (-((1 : ℤ) - 2 * (u.1 : ℤ)) * k)).1 *
          (D.C ^ (((1 : ℤ) - 2 * (u.1 : ℤ)) * k)).1 = 1 := fun u ↦ by
      rw [← Units.val_mul, ← zpow_add, neg_mul, neg_add_cancel, zpow_zero, Units.val_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hblk 0 1, blockEntry_add, blockEntry_add, blockEntry_one]
      simp only [Fin.reduceEq, ↓reduceIte, ha₀_01, pMulLift_blockEntry, hQ01,
        pMulLift_zero, add_zero, mul_zero, zero_mul]
    · rw [hblk 0 0, blockEntry_add, blockEntry_add, blockEntry_one]
      simp only [↓reduceIte, ha₀_00, add_zero, pMulLift_blockEntry]
      rw [mul_add, add_mul, mul_one, hinv_block 0, Matrix.mul_assoc, pMulLift_mul_right,
        mul_pMulLift_left, hCpow, hCpow]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul, neg_mul]
      rw [Matrix.mul_assoc]
    · rw [hblk 1 1, blockEntry_add, blockEntry_add, blockEntry_one]
      simp only [↓reduceIte, ha₀_11, add_zero, pMulLift_blockEntry]
      rw [mul_add, add_mul, mul_one, hinv_block 1, Matrix.mul_assoc, pMulLift_mul_right,
        mul_pMulLift_left, hCpow, hCpow]
      simp only [Fin.val_one, Nat.cast_one, mul_one, show (1 : ℤ) - 2 = -1 by decide,
        neg_neg, neg_one_mul, one_mul]
      rw [Matrix.mul_assoc]
  obtain ⟨h01_0, h00_0, h11_0⟩ := hM_form 0
  obtain ⟨h01_1, h00_1, h11_1⟩ := hM_form 1
  obtain ⟨h01_m, h00_m, h11_m⟩ := hM_form m
  have hM01 := blockEntry_lower_tri_mul_one_one r (D.θ (g 0)).1 (D.θ (g 1)).1 h01_0 h01_1
  have hM01m := blockEntry_lower_tri_mul_one_one r ((D.θ (g 0)).1 * (D.θ (g 1)).1) (D.θ (g m)).1
    hM01.1 h01_m
  have hprod_00 : blockEntry 1 r ((D.θ (g 0)).1 * (D.θ (g 1)).1 * (D.θ (g m)).1) 0 0 = 1 := by
    have := congrArg (fun M ↦ blockEntry 1 r M 0 0) hθ_prod
    simpa [Units.val_mul] using this
  have hprod_11 : blockEntry 1 r ((D.θ (g 0)).1 * (D.θ (g 1)).1 * (D.θ (g m)).1) 1 1 = 1 := by
    have := congrArg (fun M ↦ blockEntry 1 r M 1 1) hθ_prod
    simpa [Units.val_mul] using this
  let X0 (k : ℕ) := (Cbar ^ (-(k : ℤ))).1 * blockEntry 1 r D.Q 0 0 * (Cbar ^ (k : ℤ)).1
  let X1 (k : ℕ) := (Cbar ^ (k : ℤ)).1 * blockEntry 1 r D.Q 1 1 * (Cbar ^ (-(k : ℤ))).1
  have h3_mul : ∀ (A B C : Matrix (Fin r) (Fin r) (ZMod 2)),
      (1 + pMulLift 2 A) * (1 + pMulLift 2 B) * (1 + pMulLift 2 C) = 1 →
      A + B + C = 0 := fun A B C hmul ↦ by
    have hAB := (pMulLift_isPMultipleMatrix 2 A).mul_eq_zero (pMulLift_isPMultipleMatrix 2 B)
    have hAC := (pMulLift_isPMultipleMatrix 2 A).mul_eq_zero (pMulLift_isPMultipleMatrix 2 C)
    have hBC := (pMulLift_isPMultipleMatrix 2 B).mul_eq_zero (pMulLift_isPMultipleMatrix 2 C)
    have h12 : (1 + pMulLift 2 A) * (1 + pMulLift 2 B) = 1 + (pMulLift 2 A + pMulLift 2 B) := by
      simp [mul_add, add_mul, hAB, add_assoc]
    have h123 : (1 + (pMulLift 2 A + pMulLift 2 B)) * (1 + pMulLift 2 C) =
        1 + pMulLift 2 (A + B + C) := by
      rw [pMulLift_add, pMulLift_add]
      simp [mul_add, add_mul, hAC, hBC, add_assoc]
    rw [h12, h123] at hmul
    exact pMulLift_inj 2 ((add_eq_left.mp hmul).trans (pMulLift_zero 2).symm)
  have hX0_sum : X0 0 + X0 1 + X0 m = 0 :=
    h3_mul (X0 0) (X0 1) (X0 m)
      (by rw [← h00_0, ← h00_1, ← h00_m, ← hM01.2.1, ← hM01m.2.1]; exact hprod_00)
  have hX1_sum : X1 0 + X1 1 + X1 m = 0 :=
    h3_mul (X1 0) (X1 1) (X1 m)
      (by rw [← h11_0, ← h11_1, ← h11_m, ← hM01.2.2, ← hM01m.2.2]; exact hprod_11)
  have hpi_X0 : ∀ k : ℕ, pi0 2 r hr1 (X0 k) = pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) := fun k ↦ by
    have h := pi0_fieldMulMatrixGL_zpow_mul 2 r hr1 lam (-(k : ℤ)) (k : ℤ) (blockEntry 1 r D.Q 0 0)
    simpa [X0, Cbar] using h
  have hpi_X1 : ∀ k : ℕ, pi0 2 r hr1 (X1 k) = pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) := fun k ↦ by
    have h := pi0_fieldMulMatrixGL_zpow_mul 2 r hr1 lam (k : ℤ) (-(k : ℤ)) (blockEntry 1 r D.Q 1 1)
    simpa [X1, Cbar] using h
  have h2F : (2 : GaloisField 2 r) = 0 := CharP.cast_eq_zero (GaloisField 2 r) 2
  have hq00_zero : pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) = 0 := by
    have h := congrArg (pi0 2 r hr1) hX0_sum
    rw [map_add, map_add, map_zero, hpi_X0 0, hpi_X0 1, hpi_X0 m] at h
    calc pi0 2 r hr1 (blockEntry 1 r D.Q 0 0)
        = (1 + 2) * pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) := by rw [h2F, add_zero, one_mul]
      _ = pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) + pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) +
          pi0 2 r hr1 (blockEntry 1 r D.Q 0 0) := by ring
      _ = 0 := h
  have hq11_zero : pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) = 0 := by
    have h := congrArg (pi0 2 r hr1) hX1_sum
    rw [map_add, map_add, map_zero, hpi_X1 0, hpi_X1 1, hpi_X1 m] at h
    calc pi0 2 r hr1 (blockEntry 1 r D.Q 1 1)
        = (1 + 2) * pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) := by rw [h2F, add_zero, one_mul]
      _ = pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) + pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) +
          pi0 2 r hr1 (blockEntry 1 r D.Q 1 1) := by ring
      _ = 0 := h
  rw [hq00_zero, hq11_zero, add_zero, add_zero] at hpi_sum
  exact one_ne_zero hpi_sum

/-- **Theorem (`\label{p=2case}`, `LiftingRepresentations.tex`, lines 324--329)**: for $r \ge 1$
and $s > 1$, $V_1(2^r)$ lifts to $\mathbb{Z}/2^s\mathbb{Z}$ if and only if $r = 1$. Moreover,
$V_1(2)$ lifts to $\mathbb{Q}_2$. -/
theorem charTwo_degreeOne_lifting_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) :
    (LiftsModPow 2 s (polyRepFp 2 r 1) ↔ r = 1) ∧ LiftsToPadic 2 (polyRepFp 2 1 1) := by
  refine ⟨⟨fun hLift ↦ ?_, fun hr1 ↦ ?_⟩, liftsToPadic_polyRepFp_two_one_one⟩
  · by_contra hr_ne
    exact not_liftsModPow_two_polyRepFp_charTwo_degOne (by omega)
      (liftsModPow_two_of_liftsModPow hs hLift)
  · subst hr1; exact liftsModPow_polyRepFp_two_one_one s (by omega)

end CharTwoDegreeOne

section GenericCase

/-- For an odd prime $p > 3$, $r \ge 1$, and $1 \le n \le p - 3$, $V_n(p^r)$ does not lift to
$\mathbb{Z}/p^2\mathbb{Z}$ (`LiftingRepresentations.tex`, lines
368--380). -/
theorem not_liftsModPow_two_polyRepFp_generic {p r n : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 < p) (hr : 1 ≤ r) (hn1 : 1 ≤ n) (hn3 : n ≤ p - 3) :
    ¬ LiftsModPow p 2 (polyRepFp p r n) := by
  intro hLift
  obtain ⟨lam, _, _⟩ := exists_primitive_fieldMulMatrixGL p r hr
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := p) (r := r) (n := n) hr lam hLift
  have hrow1 := D.orderP_row1 hn1 0
  have hsum1 : (∑ k : Fin (n + 1), blockEntry n r D.Q 0 k *
      (((pascalSubOne (ZMod p) (n + 1) ^ (p - 2)) k 0 : ZMod p) •
        (1 : Matrix (Fin r) (Fin r) (ZMod p)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (n + 1) (p - 2) k 0
        (by have := k.isLt; simp; omega), zero_smul, mul_zero]
  have hsum2 : (∑ k : Fin (n + 1), blockEntry n r D.Q 1 k *
      (((pascalSubOne (ZMod p) (n + 1) ^ (p - 1)) k 0 : ZMod p) •
        (1 : Matrix (Fin r) (Fin r) (ZMod p)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (n + 1) (p - 1) k 0
        (by have := k.isLt; simp; omega), zero_smul, mul_zero]
  rw [hsum1, hsum2, add_zero, add_zero] at hrow1
  simp only [↓reduceIte] at hrow1
  have h00 := congrFun (congrFun hrow1 ⟨0, hr⟩) ⟨0, hr⟩
  simp only [Matrix.one_apply_eq, Matrix.zero_apply] at h00
  exact one_ne_zero h00

/-- For an odd prime $p > 3$, $r \ge 1$, $1 \le n \le p - 3$, and $s \ge 2$, $V_n(p^r)$ does not
lift to $\mathbb{Z}/p^s\mathbb{Z}$. -/
theorem not_liftsModPow_polyRepFp_generic {p r n s : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hr : 1 ≤ r) (hn1 : 1 ≤ n) (hn3 : n ≤ p - 3) (hs : 2 ≤ s) :
    ¬ LiftsModPow p s (polyRepFp p r n) := fun h ↦
  not_liftsModPow_two_polyRepFp_generic hp3 hr hn1 hn3 (liftsModPow_two_of_liftsModPow hs h)

/-- For an odd prime $p > 3$, $r \ge 1$, and $1 \le n \le p - 3$, $V_n(p^r)$ does not lift to
$\mathbb{Z}_p$ or $\mathbb{Q}_p$. -/
theorem not_liftsToPadic_polyRepFp_generic {p r n : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hr : 1 ≤ r) (hn1 : 1 ≤ n) (hn3 : n ≤ p - 3) :
    ¬ LiftsToPadicInt p (polyRepFp p r n) ∧ ¬ LiftsToPadic p (polyRepFp p r n) :=
  ⟨fun h ↦ not_liftsModPow_two_polyRepFp_generic hp3 hr hn1 hn3
      (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
   fun h ↦ not_liftsModPow_two_polyRepFp_generic hp3 hr hn1 hn3
      (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide))⟩

end GenericCase

end Papers.arxiv_2411_16379
