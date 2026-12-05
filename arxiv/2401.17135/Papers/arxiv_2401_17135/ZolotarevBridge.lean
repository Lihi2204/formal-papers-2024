module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.Zolotarev
public import Papers.arxiv_2401_17135.BilliardReciprocity
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zolotarev Permutation-Sign and Jacobi-Symbol Bridge (Wästlund, arXiv:2401.17135v1)

This module formalizes Remarks 2 and 4 of Section 4 of Johan Wästlund's paper *Billiards,
Checkers, and Quadratic Reciprocity* (`arXiv:2401.17135v1`) under standard Lean axioms, identifying
the generalized billiard symbol `billiardSym m n` with Zolotarev's permutation sign for all
coprime positive integers `m, n` (both odd and even denominators), deducing agreement with the
Jacobi symbol for all odd denominators, and proving the Remark 4 contrast with
`TauCeti.kroneckerSym`.

## Main declarations

* `Papers.arxiv_2401_17135.billiardSym_eq_zolotarevHom_of_odd`: equality
  `billiardSym m n = (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ)` for all positive `m`
  and odd positive `n` with `Nat.Coprime m n`, proved by matching multiplication by `m` on the
  paired residue decomposition `{±2k}` of `ZMod n` with the horizontal billiard bounce permutation.
* `Papers.arxiv_2401_17135.zolotarevHom_unitOfCoprime_of_even`: evaluation of Zolotarev's
  permutation sign for odd `m` and even `n > 0` coprime to `m` via mixed-radix decomposition on
  `ZMod 2 × ZMod (n / 2)`.
* `Papers.arxiv_2401_17135.billiardSym_eq_zolotarevHom_of_even`,
  `Papers.arxiv_2401_17135.billiardSym_eq_zolotarevHom`: full identification of `billiardSym m n`
  with Zolotarev's permutation sign for all coprime positive `m, n : ℕ`, plus the unit-residue
  form `Papers.arxiv_2401_17135.zolotarevHom_eq_billiardSym_val`.
* `Papers.arxiv_2401_17135.billiardSym_eq_jacobiSym`: equality `billiardSym m n = jacobiSym m n`
  for all positive `m` and odd positive `n`, deduced from
  `ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym`.
* `Papers.arxiv_2401_17135.kroneckerSym_five_eight_eq_neg_one`,
  `Papers.arxiv_2401_17135.billiardSym_five_eight_ne_kroneckerSym`: Remark 4 evaluation
  `TauCeti.kroneckerSym 5 8 = -1` contrasted with `billiardSym 5 8 = 1`.
* `Papers.arxiv_2401_17135.kroneckerSym_almost_reciprocity_counterexample`: counterexample at
  `(5, 13)` showing that Proposition 7 fails for `TauCeti.kroneckerSym`.
* `Papers.arxiv_2401_17135.kroneckerSym_mod4_counterexample`: counterexamples at `(5, 8)` and
  `(5, 2)` showing that Lemma 8 fails for `TauCeti.kroneckerSym` in both even-denominator residue
  classes modulo `4`.
* `Papers.arxiv_2401_17135.zolotarev_five_eight_witness`,
  `Papers.arxiv_2401_17135.zolotarev_three_four_contrast`,
  `Papers.arxiv_2401_17135.zolotarev_kronecker_contrast_witnesses`: concrete witnesses at
  `(5, 8)`, `(3, 4)`, `(5, 7)`, `(2, 15)`, and `(3, 15)` verifying even-denominator agreement
  with Zolotarev's sign, contrast with `TauCeti.kroneckerSym` and `jacobiSym`, and odd-modulus
  agreement.

## Source correspondence

* Section 4, Remark 2 (agreement with the Jacobi symbol for odd denominators):
  `billiardSym_eq_jacobiSym`.
* Section 4, Remark 4 (agreement with Zolotarev's permutation-sign symbol for
  all coprime positive `m, n`, contrast with `TauCeti.kroneckerSym` at `(5, 8)` and `(3, 4)`, and
  failure of Proposition 7 and Lemma 8 for
  `TauCeti.kroneckerSym`): `billiardSym_eq_zolotarevHom`, `kroneckerSym_five_eight_eq_neg_one`,
  `billiardSym_five_eight_ne_kroneckerSym`, `kroneckerSym_almost_reciprocity_counterexample`,
  `kroneckerSym_mod4_counterexample`, `zolotarev_five_eight_witness`,
  `zolotarev_three_four_contrast`, `zolotarev_kronecker_contrast_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17135

/-! ### 1. Odd-Denominator Equivalence with Zolotarev's Permutation Sign -/

private lemma odd_eq_two_mul_half_add_one {n : ℕ} (hn : Odd n) :
    n = 2 * ((n - 1) / 2) + 1 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma billiardCoord_even_bounds {m n j : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hj1 : 1 ≤ j) (hjR : j ≤ (n - 1) / 2) :
    0 < billiardCoord n (2 * j * m) ∧ billiardCoord n (2 * j * m) < n ∧
      billiardCoord n (2 * j * m) % 2 = 0 := by
  have h2jn : 0 < 2 * j ∧ 2 * j < n := by omega
  have hndvd_n : ¬ n ∣ 2 * j * m := by
    intro hdvd
    have hdvd' : n ∣ 2 * j := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle : n ≤ 2 * j := Nat.le_of_dvd h2jn.1 hdvd'
    omega
  have hndvd_2n : ¬ 2 * n ∣ 2 * j * m := fun h ↦ hndvd_n (dvd_trans ⟨2, by ring⟩ h)
  refine ⟨billiardCoord_pos hn hndvd_2n, billiardCoord_lt hn hndvd_n, ?_⟩
  rw [billiardCoord_mod_two hn, mul_assoc, Nat.mul_mod_right]

private lemma oddZMod_neg_two_mul_cast {n a : ℕ} (ha : 2 * a ≤ n) :
    -((2 * a : ℕ) : ZMod n) = ((n - 2 * a : ℕ) : ZMod n) := by
  rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

private def oddZModEquiv (n : ℕ) [NeZero n] (hn : Odd n) :
    (Fin ((n - 1) / 2) × Bool) ⊕ Unit ≃ ZMod n where
  toFun
    | Sum.inl (i, false) => ((2 * (i.1 + 1) : ℕ) : ZMod n)
    | Sum.inl (i, true) => -((2 * (i.1 + 1) : ℕ) : ZMod n)
    | Sum.inr () => 0
  invFun x :=
    if hx0 : x.val = 0 then Sum.inr ()
    else if hxev : x.val % 2 = 0 then
      Sum.inl (⟨x.val / 2 - 1, by
        have hlt := ZMod.val_lt x
        have hnq := odd_eq_two_mul_half_add_one hn
        omega⟩, false)
    else
      Sum.inl (⟨(n - x.val) / 2 - 1, by
        have hlt := ZMod.val_lt x
        have hnq := odd_eq_two_mul_half_add_one hn
        omega⟩, true)
  left_inv x := by
    have hnq := odd_eq_two_mul_half_add_one hn
    rcases x with ⟨i, b⟩ | ⟨⟩
    · cases b
      · have hlt : 2 * (i.1 + 1) < n := by omega
        have hval : ((2 * (i.1 + 1) : ℕ) : ZMod n).val = 2 * (i.1 + 1) :=
          ZMod.val_natCast_of_lt hlt
        have hne0 : ((2 * (i.1 + 1) : ℕ) : ZMod n).val ≠ 0 := by omega
        have hev : ((2 * (i.1 + 1) : ℕ) : ZMod n).val % 2 = 0 := by omega
        dsimp
        simp only [hne0, ↓reduceDIte, hev]
        congr 2
        ext
        simp only [hval]
        omega
      · have hle : 2 * (i.1 + 1) ≤ n := by omega
        have hlt : n - 2 * (i.1 + 1) < n := by omega
        have hcast : -((2 * (i.1 + 1) : ℕ) : ZMod n) = ((n - 2 * (i.1 + 1) : ℕ) : ZMod n) :=
          oddZMod_neg_two_mul_cast hle
        have hval : (-((2 * (i.1 + 1) : ℕ) : ZMod n)).val = n - 2 * (i.1 + 1) := by
          rw [hcast, ZMod.val_natCast_of_lt hlt]
        have hne0 : (-((2 * (i.1 + 1) : ℕ) : ZMod n)).val ≠ 0 := by omega
        have hodd : (-((2 * (i.1 + 1) : ℕ) : ZMod n)).val % 2 ≠ 0 := by omega
        dsimp
        simp only [hne0, ↓reduceDIte, hodd]
        congr 2
        ext
        simp only [hval]
        omega
    · have hval0 : (0 : ZMod n).val = 0 := ZMod.val_zero
      dsimp
      simp [hval0]
  right_inv x := by
    have hlt := ZMod.val_lt x
    have hnq := odd_eq_two_mul_half_add_one hn
    by_cases hx0 : x.val = 0
    · dsimp only
      simp only [hx0, ↓reduceDIte]
      exact (ZMod.val_eq_zero x).mp hx0 |>.symm
    · by_cases hxev : x.val % 2 = 0
      · dsimp only
        simp only [hx0, ↓reduceDIte, hxev]
        have heq : 2 * (x.val / 2 - 1 + 1) = x.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
      · dsimp only
        simp only [hx0, ↓reduceDIte, hxev]
        have heq : 2 * ((n - x.val) / 2 - 1 + 1) = n - x.val := by omega
        rw [heq, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, neg_neg,
          ZMod.natCast_zmod_val]

private lemma oddZModEquiv_inl_false {n : ℕ} [NeZero n] (hn : Odd n)
    (i : Fin ((n - 1) / 2)) :
    oddZModEquiv n hn (Sum.inl (i, false)) = ((2 * (i.1 + 1) : ℕ) : ZMod n) :=
  rfl

private lemma oddZModEquiv_inl_true {n : ℕ} [NeZero n] (hn : Odd n)
    (i : Fin ((n - 1) / 2)) :
    oddZModEquiv n hn (Sum.inl (i, true)) = -((2 * (i.1 + 1) : ℕ) : ZMod n) :=
  rfl

private lemma oddZModEquiv_inr {n : ℕ} [NeZero n] (hn : Odd n) :
    oddZModEquiv n hn (Sum.inr ()) = 0 :=
  rfl

private lemma prod_fin_succ_eq_Icc {R : ℕ} (f : ℕ → ℤ) :
    (∏ i : Fin R, f (i.1 + 1)) = ∏ j ∈ Finset.Icc 1 R, f j := by
  refine Finset.prod_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ heq
    ext
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _
    rfl

/-- For every positive `m` and odd positive `n` with `Nat.Coprime m n`, the generalized billiard
symbol `billiardSym m n` equals Zolotarev's permutation sign of left multiplication by `m` on
`ZMod n`. -/
theorem billiardSym_eq_zolotarevHom_of_odd {m n : ℕ} (hm : 0 < m) [NeZero n]
    (hn : Odd n) (hcop : Nat.Coprime m n) :
    billiardSym m n = (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ) := by
  have hn_pos : 0 < n := NeZero.pos n
  let R := (n - 1) / 2
  let f : Fin R → Fin R := fun i ↦
    ⟨billiardCoord n (2 * (i.1 + 1) * m) / 2 - 1, by
      have hi : i.1 < (n - 1) / 2 := i.isLt
      have hb := billiardCoord_even_bounds hn_pos hcop (j := i.1 + 1) (by omega) (by omega)
      have hnq := odd_eq_two_mul_half_add_one hn
      change billiardCoord n (2 * (i.1 + 1) * m) / 2 - 1 < (n - 1) / 2
      omega⟩
  have hf_val : ∀ i : Fin R, 2 * ((f i).1 + 1) = billiardCoord n (2 * (i.1 + 1) * m) := by
    intro i
    have hi : i.1 < (n - 1) / 2 := i.isLt
    have hb := billiardCoord_even_bounds hn_pos hcop (j := i.1 + 1) (by omega) (by omega)
    change 2 * (billiardCoord n (2 * (i.1 + 1) * m) / 2 - 1 + 1) = _
    omega
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hi
    have hcoord : billiardCoord n (2 * (i₁.1 + 1) * m) = billiardCoord n (2 * (i₂.1 + 1) * m) := by
      rw [← hf_val i₁, ← hf_val i₂, hi]
    have hi₁ : i₁.1 < (n - 1) / 2 := i₁.isLt
    have hi₂ : i₂.1 < (n - 1) / 2 := i₂.isLt
    have hb₁ := billiardCoord_even_bounds hn_pos hcop (j := i₁.1 + 1) (by omega) (by omega)
    have hnq := odd_eq_two_mul_half_add_one hn
    have h21 : 2 * (i₁.1 + 1) < n := by omega
    have h22 : 2 * (i₂.1 + 1) < n := by omega
    have hlcm : Nat.lcm m n = m * n := hcop.lcm_eq_mul
    have hm₁ : billiardCoord m (2 * (i₁.1 + 1) * m) = 0 :=
      (billiardCoord_eq_zero_iff hm).mpr ⟨i₁.1 + 1, by ring⟩
    have hm₂ : billiardCoord m (2 * (i₂.1 + 1) * m) = 0 :=
      (billiardCoord_eq_zero_iff hm).mpr ⟨i₂.1 + 1, by ring⟩
    have ht_eq : 2 * (i₁.1 + 1) * m = 2 * (i₂.1 + 1) * m :=
      billiardPos_eq_bottom_unique hm hn_pos hb₁.1 hb₁.2.1
        (by nlinarith) (by rw [hlcm]; nlinarith)
        (by nlinarith) (by rw [hlcm]; nlinarith)
        (by simp [billiardPos_def, hm₁]) (by simp [billiardPos_def, ← hcoord, hm₂])
    have heq2 : 2 * (i₁.1 + 1) = 2 * (i₂.1 + 1) := Nat.eq_of_mul_eq_mul_right hm ht_eq
    ext
    omega
  let σ : Equiv.Perm (Fin R) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let ε : Fin R → Bool := fun i ↦ decide (billiardDir n (2 * (i.1 + 1) * m) = -1)
  let flipPerm : Equiv.Perm (Fin R × Bool) :=
    Equiv.prodCongrRight fun i ↦ if ε i then Equiv.swap false true else 1
  let permF : Equiv.Perm ((Fin R × Bool) ⊕ Unit) :=
    Equiv.Perm.sumCongr (Equiv.prodCongrLeft fun _ : Bool ↦ σ) 1
  let permFlip : Equiv.Perm ((Fin R × Bool) ⊕ Unit) :=
    Equiv.Perm.sumCongr flipPerm 1
  set u := ZMod.unitOfCoprime m hcop
  have hconj :
      Equiv.Perm.sign (permF * permFlip) = Equiv.Perm.sign (ZMod.mulLeftPerm n u) := by
    refine Equiv.Perm.sign_eq_sign_of_equiv (permF * permFlip) (ZMod.mulLeftPerm n u)
      (oddZModEquiv n hn) ?_
    intro x
    rcases x with ⟨i, b⟩ | ⟨⟩
    · have hperm :
          (permF * permFlip) (Sum.inl (i, b)) = Sum.inl (σ i, if ε i then !b else b) := by
        change permF (permFlip (Sum.inl (i, b))) = _
        simp only [permFlip, permF, flipPerm, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          Equiv.prodCongrRight_apply, Equiv.prodCongrLeft_apply]
        by_cases hε : ε i
        · simp [hε]
          cases b <;> simp
        · simp [hε]
      have hzmod : ((2 * ((σ i).1 + 1) : ℕ) : ZMod n) =
          (billiardDir n (2 * (i.1 + 1) * m) : ZMod n) * ((2 * (i.1 + 1) * m : ℕ) : ZMod n) := by
        have hσ : (σ i).1 = (f i).1 := rfl
        rw [hσ, hf_val i]
        exact billiardCoord_zmod_eq hn_pos
      have hmul_dir : ZMod.mulLeftPerm n u ((2 * (i.1 + 1) : ℕ) : ZMod n) =
          (billiardDir n (2 * (i.1 + 1) * m) : ZMod n) * ((2 * ((σ i).1 + 1) : ℕ) : ZMod n) := by
        rw [hzmod, ← mul_assoc, ← Int.cast_mul, billiardDir_mul_self, Int.cast_one, one_mul,
          ZMod.mulLeftPerm_apply, ZMod.coe_unitOfCoprime]
        push_cast
        ring
      rw [hperm]
      rcases billiardDir_eq_one_or_neg_one n (2 * (i.1 + 1) * m) with hdir | hdir
      · have hε : ε i = false := by simp [ε, hdir]
        cases b
        · simp only [hε, Bool.false_eq_true, ↓reduceIte]
          change ((2 * ((σ i).1 + 1) : ℕ) : ZMod n) =
            ZMod.mulLeftPerm n u ((2 * (i.1 + 1) : ℕ) : ZMod n)
          rw [hmul_dir, hdir, Int.cast_one, one_mul]
        · simp only [hε, Bool.false_eq_true, ↓reduceIte]
          change -((2 * ((σ i).1 + 1) : ℕ) : ZMod n) =
            ZMod.mulLeftPerm n u (-((2 * (i.1 + 1) : ℕ) : ZMod n))
          rw [ZMod.mulLeftPerm_apply, mul_neg, ← ZMod.mulLeftPerm_apply, hmul_dir, hdir,
            Int.cast_one, one_mul]
      · have hε : ε i = true := by simp [ε, hdir]
        cases b
        · simp only [hε, ↓reduceIte, Bool.not_false]
          change -((2 * ((σ i).1 + 1) : ℕ) : ZMod n) =
            ZMod.mulLeftPerm n u ((2 * (i.1 + 1) : ℕ) : ZMod n)
          rw [hmul_dir, hdir, Int.cast_neg, Int.cast_one, neg_one_mul]
        · simp only [hε, ↓reduceIte, Bool.not_true]
          change ((2 * ((σ i).1 + 1) : ℕ) : ZMod n) =
            ZMod.mulLeftPerm n u (-((2 * (i.1 + 1) : ℕ) : ZMod n))
          rw [ZMod.mulLeftPerm_apply, mul_neg, ← ZMod.mulLeftPerm_apply, hmul_dir, hdir,
            Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]
    · have hperm : (permF * permFlip) (Sum.inr ()) = Sum.inr () := by
        change permF (permFlip (Sum.inr ())) = _
        simp [permF, permFlip]
      rw [hperm, oddZModEquiv_inr, ZMod.mulLeftPerm_zero]
  have hsignF : Equiv.Perm.sign permF = 1 := by
    dsimp only [permF]
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, Equiv.Perm.sign_prodCongrLeft,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool, Int.units_sq]
  have hsignFlip :
      (Equiv.Perm.sign permFlip : ℤ) = ∏ i : Fin R, billiardDir n (2 * (i.1 + 1) * m) := by
    dsimp only [permFlip, flipPerm]
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, Equiv.Perm.sign_prodCongrRight,
      Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases billiardDir_eq_one_or_neg_one n (2 * (i.1 + 1) * m) with hdir | hdir
    · have hε : ε i = false := by simp [ε, hdir]
      simp [hε, hdir]
    · have hε : ε i = true := by simp [ε, hdir]
      simp [hε, hdir, Equiv.Perm.sign_swap (by decide : false ≠ true)]
  rw [ZMod.zolotarevHom_apply, ← hconj, Equiv.Perm.sign_mul, hsignF, one_mul, hsignFlip,
    prod_fin_succ_eq_Icc (fun j ↦ billiardDir n (2 * j * m)),
    billiardSym_eq_prod_times hm hn_pos hcop]

/-! ### 2. Even-Denominator Equivalence via Mixed-Radix Parity -/

private def zolotarevTwoProdEquiv {n : ℕ} [NeZero n] (hn : Even n) :
    ZMod 2 × ZMod (n / 2) ≃ ZMod n where
  toFun qr := ((n / 2 * qr.1.val + qr.2.val : ℕ) : ZMod n)
  invFun x := (((x.val / (n / 2) : ℕ) : ZMod 2), ((x.val % (n / 2) : ℕ) : ZMod (n / 2)))
  left_inv := by
    rintro ⟨j, r⟩
    have hq_pos : 0 < n / 2 := by
      have hn0 : n ≠ 0 := NeZero.ne n
      rcases hn with ⟨k, rfl⟩
      omega
    have : NeZero (n / 2) := ⟨hq_pos.ne'⟩
    have hnq : 2 * (n / 2) = n := by
      rcases hn with ⟨k, rfl⟩
      omega
    have hlt : n / 2 * j.val + r.val < n := by
      have hj : j.val < 2 := ZMod.val_lt j
      have hr : r.val < n / 2 := ZMod.val_lt r
      nlinarith
    dsimp only
    ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (ZMod.val_lt r),
        add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt r),
        ZMod.natCast_zmod_val]
  right_inv x := by
    have hq_pos : 0 < n / 2 := by
      have hn0 : n ≠ 0 := NeZero.ne n
      rcases hn with ⟨k, rfl⟩
      omega
    have : NeZero (n / 2) := ⟨hq_pos.ne'⟩
    have hnq : 2 * (n / 2) = n := by
      rcases hn with ⟨k, rfl⟩
      omega
    have hdiv_lt : x.val / (n / 2) < 2 := by
      have hx := ZMod.val_lt x
      exact Nat.div_lt_of_lt_mul (by omega)
    have hmod_lt : x.val % (n / 2) < n / 2 := Nat.mod_lt x.val hq_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt hmod_lt,
      Nat.div_add_mod, ZMod.natCast_zmod_val]

private lemma zolotarevTwoProdEquiv_apply {n : ℕ} [NeZero n] (hn : Even n)
    (j : ZMod 2) (r : ZMod (n / 2)) :
    zolotarevTwoProdEquiv hn (j, r) = ((n / 2 * j.val + r.val : ℕ) : ZMod n) :=
  rfl

private lemma half_mul_val_natCast_eq {n x : ℕ} (hn : Even n) :
    ((n / 2 * ((x : ZMod 2).val) : ℕ) : ZMod n) = ((n / 2 * x : ℕ) : ZMod n) := by
  have hnq : 2 * (n / 2) = n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hx : n / 2 * (x % 2) + n * (x / 2) = n / 2 * x := by
    calc
      n / 2 * (x % 2) + n * (x / 2) = n / 2 * (x % 2) + (2 * (n / 2)) * (x / 2) := by rw [hnq]
      _ = n / 2 * (2 * (x / 2) + x % 2) := by ring
      _ = n / 2 * x := by rw [Nat.div_add_mod]
  calc
    ((n / 2 * ((x : ZMod 2).val) : ℕ) : ZMod n)
      = ((n / 2 * (x % 2) : ℕ) : ZMod n) := by rw [ZMod.val_natCast]
    _ = ((n / 2 * (x % 2) + n * (x / 2) : ℕ) : ZMod n) := by
      rw [Nat.cast_add, Nat.cast_mul n, ZMod.natCast_self, zero_mul, add_zero]
    _ = ((n / 2 * x : ℕ) : ZMod n) := by rw [hx]

private lemma zmod_two_of_odd {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add,
    Nat.cast_one]

private lemma sign_addRight_zmod_two (c : ℕ) :
    Equiv.Perm.sign (Equiv.addRight ((c : ℕ) : ZMod 2)) = (-1 : ℤˣ) ^ c := by
  rcases Nat.even_or_odd c with hc | hc
  · have hc0 : ((c : ℕ) : ZMod 2) = 0 := by
      rcases hc with ⟨k, rfl⟩
      rw [Nat.cast_add, show (k : ZMod 2) + k = 2 * (k : ZMod 2) by ring,
        show (2 : ZMod 2) = 0 by decide, zero_mul]
    rw [hc0, hc.neg_one_pow]
    have hone : Equiv.addRight (0 : ZMod 2) = 1 := by
      ext x
      simp
    rw [hone, Equiv.Perm.sign_one]
  · have hc1 : ((c : ℕ) : ZMod 2) = 1 := zmod_two_of_odd hc
    rw [hc1, hc.neg_one_pow, ZMod.sign_addRight_one_zmod_two]

private lemma sum_zmod_eq_sum_range (q : ℕ) [NeZero q] (f : ℕ → ℕ) :
    (∑ r : ZMod q, f r.val) = ∑ r ∈ Finset.range q, f r := by
  refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_range.mpr (ZMod.val_lt r)
  · intro r₁ _ r₂ _ heq
    exact ZMod.val_injective q heq
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
  · intro _ _
    rfl

private lemma mul_div_add_mul_sub_div {m q r : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hcop : Nat.Coprime m q) (hr1 : 1 ≤ r) (hrq : r < q) :
    m * r / q + m * (q - r) / q = m - 1 := by
  have hndvd : ¬ q ∣ m * r := by
    intro hdvd
    have hdvd' : q ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hle : q ≤ r := Nat.le_of_dvd (by omega) hdvd'
    omega
  have hmod_pos : 0 < (m * r) % q :=
    Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (m * r) % q < q := Nat.mod_lt (m * r) hq
  have hdm : q * (m * r / q) + (m * r) % q = m * r := Nat.div_add_mod (m * r) q
  have hdiv_lt : m * r / q < m := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  have hsub_eq : m * (q - r) = q * (m - 1 - m * r / q) + (q - (m * r) % q) := by
    have h1 : m * r ≤ m * q := Nat.mul_le_mul_left m hrq.le
    zify [hrq.le, show 1 ≤ m by omega, show m * r / q ≤ m - 1 by omega, hmod_lt.le, h1]
    have hdm_z : (q : ℤ) * ((m * r / q : ℕ) : ℤ) + (((m * r) % q : ℕ) : ℤ) =
        (m : ℤ) * (r : ℤ) := by
      exact_mod_cast hdm
    linarith
  have hq_rem_lt : q - (m * r) % q < q := by omega
  have hdiv_sub : m * (q - r) / q = m - 1 - m * r / q := by
    rw [hsub_eq, Nat.mul_add_div hq, Nat.div_eq_of_lt hq_rem_lt, add_zero]
  omega

private lemma sum_Icc_pair_split (f : ℕ → ℕ) (a b : ℕ) :
    ∑ k ∈ Finset.Icc 1 (a + b), f k =
      (∑ k ∈ Finset.Icc 1 a, f k) + ∑ j ∈ Finset.Icc 1 b, f (a + j) := by
  induction b with
  | zero =>
    simp only [add_zero, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega), show a + b + 1 = a + (b + 1) by omega]
    ring

private lemma sum_Icc_add_mid (f : ℕ → ℕ) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc 1 (a + b), f k =
      (∑ k ∈ Finset.Icc 1 (a - 1), f k) + f a + ∑ j ∈ Finset.Icc 1 b, f (a + j) := by
  rw [sum_Icc_pair_split]
  have hsub : a - 1 + 1 = a := by omega
  nth_rw 1 [← hsub]
  rw [Finset.sum_Icc_succ_top (by omega), hsub]

private lemma sum_Icc_rev_eq (r : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ∈ Finset.Icc 1 r, f (r + 1 - j) = g j) :
    ∑ j ∈ Finset.Icc 1 r, f j = ∑ j ∈ Finset.Icc 1 r, g j := by
  symm
  refine Finset.sum_bij (fun j _ ↦ r + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    exact ⟨r + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    exact (h j hj).symm

private lemma neg_one_pow_sum_div {m q : ℕ} (hm : Odd m) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    (-1 : ℤ) ^ (∑ r ∈ Finset.range q, m * r / q) =
      if (2 * q) % 4 = 2 then 1 else (-1) ^ ((m - 1) / 2) := by
  have hm_pos : 0 < m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have hm_even : Even (m - 1) := by
    rcases hm with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hsum0 :
      ∑ r ∈ Finset.range q, m * r / q = ∑ r ∈ Finset.Icc 1 (q - 1), m * r / q := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, mul_zero, Nat.zero_div,
      zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hsum0]
  rcases Nat.even_or_odd q with hq_ev | hq_odd
  · have hmod4 : (2 * q) % 4 ≠ 2 := by
      rcases hq_ev with ⟨h, rfl⟩
      omega
    simp only [hmod4, ↓reduceIte]
    set h := q / 2
    have hq_eq : q = 2 * h := by
      rcases hq_ev with ⟨r, rfl⟩
      omega
    have hh1 : 1 ≤ h := by omega
    have hq1 : q - 1 = h + (h - 1) := by omega
    rw [hq1, sum_Icc_add_mid _ h (h - 1) hh1]
    have hrev :
        ∑ j ∈ Finset.Icc 1 (h - 1), m * (h + j) / q =
          ∑ j ∈ Finset.Icc 1 (h - 1), m * (q - j) / q := by
      refine sum_Icc_rev_eq (h - 1) (fun j ↦ m * (h + j) / q) (fun j ↦ m * (q - j) / q) ?_
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_eq : h + ((h - 1) + 1 - j) = q - j := by omega
      rw [hj_eq]
    have hpair :
        (∑ r ∈ Finset.Icc 1 (h - 1), m * r / q) +
            ∑ j ∈ Finset.Icc 1 (h - 1), m * (h + j) / q =
          (h - 1) * (m - 1) := by
      rw [hrev, ← Finset.sum_add_distrib]
      have hterm' : ∀ j ∈ Finset.Icc 1 (h - 1), m * j / q + m * (q - j) / q = m - 1 := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        exact mul_div_add_mul_sub_div hm_pos hq hcop hj1 (by omega)
      rw [Finset.sum_congr rfl hterm', Finset.sum_const, Nat.card_Icc]
      have hcard : h - 1 + 1 - 1 = h - 1 := by omega
      rw [hcard, smul_eq_mul]
    have hmid : m * h / q = (m - 1) / 2 := by
      have hm_eq : m = 2 * ((m - 1) / 2) + 1 := odd_eq_two_mul_half_add_one hm
      have hmh : m * h = q * ((m - 1) / 2) + h := by
        calc
          m * h = (2 * ((m - 1) / 2) + 1) * h := by nth_rw 1 [hm_eq]
          _ = (2 * h) * ((m - 1) / 2) + h := by ring
          _ = q * ((m - 1) / 2) + h := by rw [← hq_eq]
      rw [hmh, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : h < q), add_zero]
    have htot :
        (∑ k ∈ Finset.Icc 1 (h - 1), m * k / q) + m * h / q +
            ∑ j ∈ Finset.Icc 1 (h - 1), m * (h + j) / q =
          (h - 1) * (m - 1) + (m - 1) / 2 := by
      omega
    rw [htot, pow_add, (hm_even.mul_left (h - 1)).neg_one_pow, one_mul]
  · have hmod4 : (2 * q) % 4 = 2 := by
      rcases hq_odd with ⟨h, rfl⟩
      omega
    simp only [hmod4, ↓reduceIte]
    set h := (q - 1) / 2
    have hq_eq : q = 2 * h + 1 := odd_eq_two_mul_half_add_one hq_odd
    have hq1 : q - 1 = h + h := by omega
    rw [hq1, sum_Icc_pair_split]
    have hrev :
        ∑ j ∈ Finset.Icc 1 h, m * (h + j) / q = ∑ j ∈ Finset.Icc 1 h, m * (q - j) / q := by
      refine sum_Icc_rev_eq h (fun j ↦ m * (h + j) / q) (fun j ↦ m * (q - j) / q) ?_
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_eq : h + (h + 1 - j) = q - j := by omega
      rw [hj_eq]
    rw [hrev, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.Icc 1 h, m * j / q + m * (q - j) / q = m - 1 := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      exact mul_div_add_mul_sub_div hm_pos hq hcop hj1 (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    have hcard : h + 1 - 1 = h := by omega
    rw [hcard, smul_eq_mul]
    exact (hm_even.mul_left h).neg_one_pow

/-- Evaluation of Zolotarev's permutation sign for odd `m` and even positive `n` coprime to `m`:
the sign is `1` when `n ≡ 2 (mod 4)` and `(-1) ^ ((m - 1) / 2)` when `n ≡ 0 (mod 4)`. -/
theorem zolotarevHom_unitOfCoprime_of_even {m n : ℕ} (hm : Odd m) [NeZero n]
    (hn : Even n) (hcop : Nat.Coprime m n) :
    (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ) =
      if n % 4 = 2 then 1 else (-1) ^ ((m - 1) / 2) := by
  set q := n / 2
  have hq_pos : 0 < q := by
    have hn0 : n ≠ 0 := NeZero.ne n
    rcases hn with ⟨k, rfl⟩
    omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hnq : 2 * q = n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hcop_q : Nat.Coprime m q := hcop.coprime_dvd_right ⟨2, by omega⟩
  set u := ZMod.unitOfCoprime m hcop
  set uq := ZMod.unitOfCoprime m hcop_q
  let τ₁ : Equiv.Perm (ZMod 2 × ZMod q) :=
    Equiv.prodCongrLeft fun r : ZMod q ↦ Equiv.addRight (((m * r.val / q : ℕ) : ZMod 2))
  let τ₂ : Equiv.Perm (ZMod 2 × ZMod q) :=
    Equiv.prodCongrRight fun _ : ZMod 2 ↦ ZMod.mulLeftPerm q uq
  have hconj :
      Equiv.Perm.sign (τ₂ * τ₁) = Equiv.Perm.sign (ZMod.mulLeftPerm n u) := by
    refine Equiv.Perm.sign_eq_sign_of_equiv (τ₂ * τ₁) (ZMod.mulLeftPerm n u)
      (zolotarevTwoProdEquiv hn) ?_
    rintro ⟨j, r⟩
    have hj' :
        j + ((m * r.val / q : ℕ) : ZMod 2) = ((m * j.val + m * r.val / q : ℕ) : ZMod 2) := by
      rw [Nat.cast_add, Nat.cast_mul, zmod_two_of_odd hm, one_mul, ZMod.natCast_zmod_val]
    have hr' : (ZMod.mulLeftPerm q uq r).val = (m * r.val) % q := by
      have hmr : ZMod.mulLeftPerm q uq r = ((m * r.val : ℕ) : ZMod q) := by
        simp [uq]
      rw [hmr, ZMod.val_natCast]
    have hdiv : q * (m * j.val + m * r.val / q) + (m * r.val) % q = m * (q * j.val + r.val) := by
      calc
        q * (m * j.val + m * r.val / q) + (m * r.val) % q
          = m * (q * j.val) + (q * (m * r.val / q) + (m * r.val) % q) := by ring
        _ = m * (q * j.val) + m * r.val := by rw [Nat.div_add_mod]
        _ = m * (q * j.val + r.val) := by ring
    change zolotarevTwoProdEquiv hn
        (j + ((m * r.val / q : ℕ) : ZMod 2), ZMod.mulLeftPerm q uq r) =
      ZMod.mulLeftPerm n u (zolotarevTwoProdEquiv hn (j, r))
    rw [zolotarevTwoProdEquiv_apply, zolotarevTwoProdEquiv_apply, hj', hr', Nat.cast_add,
      half_mul_val_natCast_eq hn, ← Nat.cast_add, hdiv, Nat.cast_mul, ZMod.mulLeftPerm_apply,
      ZMod.coe_unitOfCoprime]
  have hsign₂ : Equiv.Perm.sign τ₂ = 1 := by
    dsimp only [τ₂]
    rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, ZMod.card,
      Int.units_sq]
  have hsign₁ :
      Equiv.Perm.sign τ₁ = (-1 : ℤˣ) ^ ∑ r ∈ Finset.range q, m * r / q := by
    dsimp only [τ₁]
    rw [Equiv.Perm.sign_prodCongrLeft]
    have hterm : ∀ r : ZMod q,
        Equiv.Perm.sign (Equiv.addRight (((m * r.val / q : ℕ) : ZMod 2))) =
          (-1 : ℤˣ) ^ (m * r.val / q) :=
      fun r ↦ sign_addRight_zmod_two (m * r.val / q)
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum, sum_zmod_eq_sum_range q (fun r ↦ m * r / q)]
  rw [ZMod.zolotarevHom_apply, ← hconj, Equiv.Perm.sign_mul, hsign₂, hsign₁, one_mul]
  push_cast
  rw [neg_one_pow_sum_div hm hq_pos hcop_q, hnq]

/-- For every `m` and even positive `n` with `Nat.Coprime m n`, the generalized billiard symbol
`billiardSym m n` equals Zolotarev's permutation sign of left multiplication by `m` on `ZMod n`. -/
theorem billiardSym_eq_zolotarevHom_of_even {m n : ℕ} [NeZero n]
    (hn : Even n) (hcop : Nat.Coprime m n) :
    billiardSym m n = (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ) := by
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hm_ev
    have h2m : 2 ∣ m := even_iff_two_dvd.mp hm_ev
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hn
    have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2m h2n
    omega
  rw [billiardSym_even_denom hm_odd hn (NeZero.pos n) hcop,
    zolotarevHom_unitOfCoprime_of_even hm_odd hn hcop]

/-! ### 3. Unified Zolotarev–Billiard Bridge and Jacobi-Symbol Corollary -/

/-- For **all** positive `m, n : ℕ` with `Nat.Coprime m n` (whether `n` is odd or even), the
generalized billiard symbol `billiardSym m n` equals Zolotarev's permutation sign
`(ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ)`. -/
theorem billiardSym_eq_zolotarevHom {m n : ℕ} (hm : 0 < m) [NeZero n]
    (hcop : Nat.Coprime m n) :
    billiardSym m n = (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hcop) : ℤ) := by
  rcases Nat.even_or_odd n with hn_ev | hn_odd
  · exact billiardSym_eq_zolotarevHom_of_even hn_ev hcop
  · exact billiardSym_eq_zolotarevHom_of_odd hm hn_odd hcop

/-- Unit-residue form of the Zolotarev–billiard identification for `n > 1`: for any
`u : (ZMod n)ˣ`, `(ZMod.zolotarevHom n u : ℤ) = billiardSym (u : ZMod n).val n`. -/
theorem zolotarevHom_eq_billiardSym_val {n : ℕ} [NeZero n] (hn : 1 < n) (u : (ZMod n)ˣ) :
    (ZMod.zolotarevHom n u : ℤ) = billiardSym (u : ZMod n).val n := by
  have hcop : (u : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime u
  have hval_pos : 0 < (u : ZMod n).val := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hu0 : (u : ZMod n) = 0 := (ZMod.val_eq_zero (u : ZMod n)).mp h0
    have : Fact (1 < n) := ⟨hn⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial n
    exact u.ne_zero hu0
  have hu : u = ZMod.unitOfCoprime (u : ZMod n).val hcop := by
    ext
    simp
  nth_rw 1 [hu]
  exact (billiardSym_eq_zolotarevHom hval_pos hcop).symm

/-- Agreement with the Jacobi symbol for odd denominators: for every positive `m : ℕ` and odd
positive `n : ℕ`, `billiardSym m n = jacobiSym m n`. -/
theorem billiardSym_eq_jacobiSym {m n : ℕ} (hm : 0 < m) (hn : Odd n) :
    billiardSym m n = jacobiSym m n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  by_cases hcop : Nat.Coprime m n
  · rw [billiardSym_eq_zolotarevHom hm hcop,
      ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym hn hcop]
  · have hgcd : ((m : ℤ).gcd n) ≠ 1 := by
      simpa [Nat.coprime_iff_gcd_eq_one] using hcop
    rw [billiardSym_eq_zero_of_not_coprime hcop,
      (jacobiSym.eq_zero_iff_not_coprime.mpr hgcd).symm]

/-! ### 4. Concrete Witnesses and Kronecker-Symbol Contrast -/

private lemma kroneckerSym_five_two_eq_neg_one : TauCeti.kroneckerSym 5 2 = -1 := by
  rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

private lemma kroneckerSym_three_four_eq_one : TauCeti.kroneckerSym 3 4 = 1 := by
  rw [show (4 : ℤ) = 2 ^ 2 by norm_num, TauCeti.kroneckerSym_pow_right,
    TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

/-- Remark 4 Kronecker symbol evaluation at `(5, 8)`: `TauCeti.kroneckerSym 5 8 = -1`, since
`(5 / 2)_K = χ₈ 5 = -1` and `8 = 2 ^ 3`. -/
theorem kroneckerSym_five_eight_eq_neg_one : TauCeti.kroneckerSym 5 8 = -1 := by
  rw [show (8 : ℤ) = 2 ^ 3 by norm_num, TauCeti.kroneckerSym_pow_right,
    kroneckerSym_five_two_eq_neg_one]
  norm_num

/-- Remark 4 contrast at `(5, 8)`: `billiardSym 5 8 = 1` whereas `TauCeti.kroneckerSym 5 8 = -1`,
so the generalized billiard symbol differs from the Kronecker symbol at `(5, 8)`. -/
theorem billiardSym_five_eight_ne_kroneckerSym :
    billiardSym 5 8 = 1 ∧
      TauCeti.kroneckerSym 5 8 = -1 ∧
      billiardSym 5 8 ≠ TauCeti.kroneckerSym 5 8 := by
  have hbs : billiardSym 5 8 = 1 := billiardSym_five_eight_witness
  have hk : TauCeti.kroneckerSym 5 8 = -1 := kroneckerSym_five_eight_eq_neg_one
  exact ⟨hbs, hk, by omega⟩

/-- Counterexample showing that Proposition 7 fails for the
Kronecker symbol: for odd `m = 5 < 13 = n`,
`(5 / 13)_K * (13 / 5)_K = (-1) * (-1) = 1` while `(5 / (13 - 5))_K = (5 / 8)_K = -1`, whereas
`billiardSym 5 13 * billiardSym 13 5 = 1 = billiardSym 5 (13 - 5)`. -/
theorem kroneckerSym_almost_reciprocity_counterexample :
    Odd (5 : ℕ) ∧ Odd (13 : ℕ) ∧ (5 : ℕ) < 13 ∧
      TauCeti.kroneckerSym 5 13 * TauCeti.kroneckerSym 13 5 = 1 ∧
      TauCeti.kroneckerSym 5 (13 - 5) = -1 ∧
      TauCeti.kroneckerSym 5 13 * TauCeti.kroneckerSym 13 5 ≠
        TauCeti.kroneckerSym 5 (13 - 5) ∧
      billiardSym 5 13 * billiardSym 13 5 = billiardSym 5 (13 - 5) ∧
      billiardSym 5 (13 - 5) = 1 ∧
      ¬ (∀ m n : ℕ, Odd m → Odd n → m < n →
        TauCeti.kroneckerSym m n * TauCeti.kroneckerSym n m =
          TauCeti.kroneckerSym m ((n - m : ℕ) : ℤ)) := by
  have h5_13_bs : billiardSym 5 13 = -1 := by
    rw [billiardSym_eq_prod_times (by decide) (by decide) (by decide)]
    decide
  have h13_5_bs : billiardSym 13 5 = -1 := by
    rw [billiardSym_eq_prod_times (by decide) (by decide) (by decide)]
    decide
  have h5_13_k : TauCeti.kroneckerSym 5 13 = -1 := by
    have hj := billiardSym_eq_jacobiSym (m := 5) (n := 13) (by decide) ⟨6, by decide⟩
    rw [show TauCeti.kroneckerSym 5 13 = jacobiSym (5 : ℤ) 13 from
      TauCeti.kroneckerSym_eq_jacobiSym 5 ⟨6, by decide⟩]
    simpa [h5_13_bs] using hj.symm
  have h13_5_k : TauCeti.kroneckerSym 13 5 = -1 := by
    have hj := billiardSym_eq_jacobiSym (m := 13) (n := 5) (by decide) ⟨2, by decide⟩
    rw [show TauCeti.kroneckerSym 13 5 = jacobiSym (13 : ℤ) 5 from
      TauCeti.kroneckerSym_eq_jacobiSym 13 ⟨2, by decide⟩]
    simpa [h13_5_bs] using hj.symm
  have hk_lhs : TauCeti.kroneckerSym 5 13 * TauCeti.kroneckerSym 13 5 = 1 := by
    rw [h5_13_k, h13_5_k]
    norm_num
  have hk_rhs : TauCeti.kroneckerSym 5 (13 - 5) = -1 := by
    rw [show (13 - 5 : ℤ) = 8 by norm_num]
    exact kroneckerSym_five_eight_eq_neg_one
  have hk_ne : TauCeti.kroneckerSym 5 13 * TauCeti.kroneckerSym 13 5 ≠
      TauCeti.kroneckerSym 5 (13 - 5) := by
    rw [hk_lhs, hk_rhs]
    decide
  have hbs_eq : billiardSym 5 13 * billiardSym 13 5 = billiardSym 5 (13 - 5) :=
    billiardSym_almost_reciprocity ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have hbs_rhs : billiardSym 5 (13 - 5) = 1 := by
    change billiardSym 5 8 = 1
    exact billiardSym_five_eight_witness
  have hnot : ¬ (∀ m n : ℕ, Odd m → Odd n → m < n →
      TauCeti.kroneckerSym m n * TauCeti.kroneckerSym n m =
        TauCeti.kroneckerSym m ((n - m : ℕ) : ℤ)) := by
    intro h
    have hbad := h 5 13 ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
    norm_num at hbad
    rw [hk_lhs, kroneckerSym_five_eight_eq_neg_one] at hbad
    norm_num at hbad
  exact ⟨⟨2, by decide⟩, ⟨6, by decide⟩, by decide, hk_lhs, hk_rhs, hk_ne, hbs_eq, hbs_rhs, hnot⟩

/-- Counterexample showing that Lemma 8 fails for the Kronecker symbol in both
even-denominator residue classes modulo `4`:
* at `m = 5, d = 8` (`d % 4 = 0`), `(5 / 8)_K = -1 ≠ 1 = (-1) ^ ((5 - 1) / 2)`, whereas
  `billiardSym 5 8 = (-1) ^ ((5 - 1) / 2)`;
* at `m = 5, d = 2` (`d % 4 = 2`), `(5 / 2)_K = -1 ≠ 1`, whereas `billiardSym 5 2 = 1`. -/
theorem kroneckerSym_mod4_counterexample :
    ((8 : ℕ) % 4 = 0 ∧
        TauCeti.kroneckerSym 5 8 = -1 ∧
        (-1 : ℤ) ^ ((5 - 1) / 2) = 1 ∧
        TauCeti.kroneckerSym 5 8 ≠ (-1 : ℤ) ^ ((5 - 1) / 2) ∧
        billiardSym 5 8 = (-1 : ℤ) ^ ((5 - 1) / 2)) ∧
      ((2 : ℕ) % 4 = 2 ∧
        TauCeti.kroneckerSym 5 2 = -1 ∧
        TauCeti.kroneckerSym 5 2 ≠ 1 ∧
        billiardSym 5 2 = 1) ∧
      ¬ (∀ m d : ℕ, Odd m → Even d → 0 < d → Nat.Coprime m d →
        TauCeti.kroneckerSym m d = if d % 4 = 2 then 1 else (-1) ^ ((m - 1) / 2)) := by
  have hk58 : TauCeti.kroneckerSym 5 8 = -1 := kroneckerSym_five_eight_eq_neg_one
  have hpow : (-1 : ℤ) ^ ((5 - 1) / 2) = 1 := by norm_num
  have hne58 : TauCeti.kroneckerSym 5 8 ≠ (-1 : ℤ) ^ ((5 - 1) / 2) := by
    rw [hk58, hpow]
    decide
  have hbs58 : billiardSym 5 8 = (-1 : ℤ) ^ ((5 - 1) / 2) := by
    rw [billiardSym_five_eight_witness, hpow]
  have hk52 : TauCeti.kroneckerSym 5 2 = -1 := kroneckerSym_five_two_eq_neg_one
  have hne52 : TauCeti.kroneckerSym 5 2 ≠ 1 := by
    rw [hk52]
    decide
  have hbs52 : billiardSym 5 2 = 1 := by
    rw [billiardSym_even_denom ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)]
    decide
  have hnot : ¬ (∀ m d : ℕ, Odd m → Even d → 0 < d → Nat.Coprime m d →
      TauCeti.kroneckerSym m d = if d % 4 = 2 then 1 else (-1) ^ ((m - 1) / 2)) := by
    intro h
    have hbad := h 5 8 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
    norm_num [hk58] at hbad
  exact ⟨⟨by decide, hk58, hpow, hne58, hbs58⟩, ⟨by decide, hk52, hne52, hbs52⟩, hnot⟩

/-- Even-modulus witness at `m = 5, n = 8`: both `billiardSym 5 8` and Zolotarev's permutation
sign modulo `8` equal `1`, whereas `TauCeti.kroneckerSym 5 8 = -1` (since `(5 / 2)_K = -1` and
`8 = 2 ^ 3`), and almost-reciprocity `(5 | 13)(13 | 5) = (5 | 8)` requires the value `1`. -/
theorem zolotarev_five_eight_witness :
    billiardSym 5 8 = 1 ∧
      (ZMod.zolotarevHom 8 (ZMod.unitOfCoprime 5 (by decide)) : ℤ) = 1 ∧
      TauCeti.kroneckerSym 5 8 = -1 ∧
      billiardSym 5 8 ≠ TauCeti.kroneckerSym 5 8 ∧
      billiardSym 5 13 * billiardSym 13 5 = billiardSym 5 8 := by
  have h58 : billiardSym 5 8 = 1 := billiardSym_five_eight_witness
  have hzol : (ZMod.zolotarevHom 8 (ZMod.unitOfCoprime 5 (by decide)) : ℤ) = 1 := by
    rw [← billiardSym_eq_zolotarevHom (by decide) (by decide), h58]
  have hk58 : TauCeti.kroneckerSym 5 8 = -1 := kroneckerSym_five_eight_eq_neg_one
  have hne : billiardSym 5 8 ≠ TauCeti.kroneckerSym 5 8 := by
    rw [h58, hk58]
    decide
  have halmost : billiardSym 5 13 * billiardSym 13 5 = billiardSym 5 8 :=
    billiardSym_almost_reciprocity ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  exact ⟨h58, hzol, hk58, hne, halmost⟩

/-- Even-modulus contrast witness at `m = 3, n = 4`: `billiardSym 3 4 = -1` agrees with
Zolotarev's permutation sign `(ZMod.zolotarevHom 4 (-1) : ℤ) = -1` and
`(ZMod.zolotarevHom 4 (ZMod.unitOfCoprime 3 _) : ℤ) = -1`, whereas `jacobiSym 3 4 = 1` and
`TauCeti.kroneckerSym 3 4 = (-1) ^ 2 = 1`. -/
theorem zolotarev_three_four_contrast :
    billiardSym 3 4 = -1 ∧
      (ZMod.zolotarevHom 4 (-1) : ℤ) = -1 ∧
      (ZMod.zolotarevHom 4 (ZMod.unitOfCoprime 3 (by decide)) : ℤ) = -1 ∧
      jacobiSym 3 4 = 1 ∧
      TauCeti.kroneckerSym 3 4 = 1 ∧
      billiardSym 3 4 ≠ jacobiSym 3 4 ∧
      billiardSym 3 4 ≠ TauCeti.kroneckerSym 3 4 := by
  have h34 : billiardSym 3 4 = -1 := by
    rw [billiardSym_even_denom ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)]
    decide
  have hzol_neg1 : (ZMod.zolotarevHom 4 (-1) : ℤ) = -1 := by
    rw [ZMod.zolotarevHom_four_neg_one]
    rfl
  have hzol_3 : (ZMod.zolotarevHom 4 (ZMod.unitOfCoprime 3 (by decide)) : ℤ) = -1 := by
    rw [← billiardSym_eq_zolotarevHom (by decide) (by decide), h34]
  have hsharp := ZMod.coe_zolotarevHom_four_sharpness
  have hjac : jacobiSym 3 4 = 1 := hsharp.2.2.1
  have hk34 : TauCeti.kroneckerSym 3 4 = 1 := kroneckerSym_three_four_eq_one
  have hne_jac : billiardSym 3 4 ≠ jacobiSym 3 4 := by
    rw [h34, hjac]
    decide
  have hne_kr : billiardSym 3 4 ≠ TauCeti.kroneckerSym 3 4 := by
    rw [h34, hk34]
    decide
  exact ⟨h34, hzol_neg1, hzol_3, hjac, hk34, hne_jac, hne_kr⟩

/-- Combined witness suite contrasting the even-modulus behavior at `(5, 8)` and `(3, 4)` (where
`billiardSym` agrees with `ZMod.zolotarevHom` and differs from `TauCeti.kroneckerSym`) with
prime, composite, and non-coprime odd-modulus agreement at `(5, 7)`, `(2, 15)`, and `(3, 15)`. -/
theorem zolotarev_kronecker_contrast_witnesses :
    (billiardSym 5 8 = 1 ∧
        (ZMod.zolotarevHom 8 (ZMod.unitOfCoprime 5 (by decide)) : ℤ) = 1 ∧
        TauCeti.kroneckerSym 5 8 = -1 ∧
        billiardSym 5 8 ≠ TauCeti.kroneckerSym 5 8) ∧
      (billiardSym 3 4 = -1 ∧
        (ZMod.zolotarevHom 4 (-1) : ℤ) = -1 ∧
        jacobiSym 3 4 = 1 ∧
        TauCeti.kroneckerSym 3 4 = 1 ∧
        billiardSym 3 4 ≠ TauCeti.kroneckerSym 3 4) ∧
      (billiardSym 5 7 = (ZMod.zolotarevHom 7 (ZMod.unitOfCoprime 5 (by decide)) : ℤ) ∧
        billiardSym 5 7 = jacobiSym 5 7 ∧
        billiardSym 5 7 = TauCeti.kroneckerSym 5 7 ∧
        billiardSym 5 7 = -1) ∧
      (billiardSym 2 15 = 1 ∧
        (ZMod.zolotarevHom 15 (ZMod.unitOfCoprime 2 (by decide)) : ℤ) = 1 ∧
        jacobiSym 2 15 = 1 ∧
        TauCeti.kroneckerSym 2 15 = 1) ∧
      (billiardSym 3 15 = 0 ∧ jacobiSym 3 15 = 0 ∧ TauCeti.kroneckerSym 3 15 = 0) := by
  have h58 := zolotarev_five_eight_witness
  have h34 := zolotarev_three_four_contrast
  have h57_zol :
      billiardSym 5 7 = (ZMod.zolotarevHom 7 (ZMod.unitOfCoprime 5 (by decide)) : ℤ) :=
    billiardSym_eq_zolotarevHom (by decide) (by decide)
  have h57_jac : billiardSym 5 7 = jacobiSym 5 7 :=
    billiardSym_eq_jacobiSym (by decide) ⟨3, by decide⟩
  have h57_kr : billiardSym 5 7 = TauCeti.kroneckerSym 5 7 := by
    rw [h57_jac, show TauCeti.kroneckerSym 5 7 = jacobiSym 5 7 from
      TauCeti.kroneckerSym_eq_jacobiSym 5 (b := 7) ⟨3, by decide⟩]
  have h57_val : billiardSym 5 7 = -1 := billiardSym_five_seven_witness.1
  have h15_sharp := ZMod.zolotarevHom_fifteen_two_sharpness
  have h215_zol : (ZMod.zolotarevHom 15 (ZMod.unitOfCoprime 2 (by decide)) : ℤ) = 1 := by
    rw [h15_sharp.1]
    rfl
  have h215_bs : billiardSym 2 15 = 1 := by
    rw [billiardSym_eq_zolotarevHom (by decide) (by decide), h215_zol]
  have h215_jac : jacobiSym 2 15 = 1 := h15_sharp.2.1
  have h215_kr : TauCeti.kroneckerSym 2 15 = 1 := by
    rw [show TauCeti.kroneckerSym 2 15 = jacobiSym 2 15 from
      TauCeti.kroneckerSym_eq_jacobiSym 2 (b := 15) ⟨7, by decide⟩, h215_jac]
  have h315_bs : billiardSym 3 15 = 0 := billiardSym_eq_zero_of_not_coprime (by decide)
  have h315_jac : jacobiSym 3 15 = 0 := by
    have h := billiardSym_eq_jacobiSym (m := 3) (n := 15) (by decide) ⟨7, by decide⟩
    simpa [h315_bs] using h.symm
  have h315_kr : TauCeti.kroneckerSym 3 15 = 0 := by
    rw [show TauCeti.kroneckerSym 3 15 = jacobiSym 3 15 from
      TauCeti.kroneckerSym_eq_jacobiSym 3 (b := 15) ⟨7, by decide⟩, h315_jac]
  exact ⟨⟨h58.1, h58.2.1, h58.2.2.1, h58.2.2.2.1⟩,
    ⟨h34.1, h34.2.1, h34.2.2.2.1, h34.2.2.2.2.1, h34.2.2.2.2.2.2⟩,
    ⟨h57_zol, h57_jac, h57_kr, h57_val⟩,
    ⟨h215_bs, h215_zol, h215_jac, h215_kr⟩,
    ⟨h315_bs, h315_jac, h315_kr⟩⟩

end Papers.arxiv_2401_17135
