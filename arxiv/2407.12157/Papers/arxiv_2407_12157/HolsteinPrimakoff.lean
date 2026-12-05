module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v1),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12157.DeformedNumbers
public import Papers.arxiv_2407_12157.SingleModeWigner
public import Papers.arxiv_2407_12157.JordanSchwinger
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Complex.Basic

public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Holstein-Primakoff Realization of `sl(2, R)` and `sl_ν(2, R)`

Ordinary (`ν = 0`) and parity-deformed Holstein-Primakoff realizations on single-mode Fock space
`Fock1`, intertwining with the spin-`j` matrix realization (`spinJ0`, `spinJp`, `spinJm`,
`spinRJ`) on the `(twoJ + 1)`-dimensional truncated subspace `span {fockKet n | n ≤ twoJ}`,
together with the counterexamples and sharp parity repair for odd `twoJ` (Section 4.2). All
results use standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12157».hpSpinEquiv`, `hpTruncSubspace`: embedding of `Fin (twoJ + 1) → ℂ`
  into `Fock1` onto `{u | ∀ n > twoJ, u n = 0}`.
* `Papers.«arxiv-2407.12157».hpSqrtFactor`, `hpOrdJp`, `hpOrdJm`, `hpOrdJ0`,
  `hpOrd_preserves_trunc`, `hpOrd_isSl2Triple`: ordinary Holstein-Primakoff realization and
  `IsSl2Triple` on the truncated Fock subspace and on `Fin (twoJ + 1) → ℂ`.
* `Papers.«arxiv-2407.12157».hpRadicand`, `hpRadicand_eq_dunklGamma_of_even`,
  `hpDeformedRadOp`, `hpDefJp`, `hpDefJm`, `hpDefJ0`, `hpDefR`: paper's deformed HP formula
  and verification for even `twoJ` and `-1 / 2 < ν`.
* `Papers.«arxiv-2407.12157».hpRadicand_odd_at_top`, `erratum_hp_odd_pos_no_trunc`,
  `erratum_hp_odd_neg_radicand`, `erratum_hp_odd_comm_false`,
  `erratum_hp_odd_comm_succ_false`, `erratum_hp_odd_slNu2_comm_false`: odd-`2j` failure.
* `Papers.«arxiv-2407.12157».hpRepairedRadOp`, `hpRepairedJp`, `hpRepairedJm`,
  `hpRepaired_isSlNu2`, `dunklGamma_sub_eq_pow`: sharp repair accounting for `R₁ = (-1)^{2j} R₂`
  for all `twoJ : ℕ`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v1`), Section 4.2 (eqs. (595)–(614),
lines 591–615).

## Formalization notes

* Note 4 (`main.tex:599, 608–613`): assuming `R₁ = R₂ = R` fails for odd `twoJ` (`R₁ = -R₂`),
  giving `hpRadicand twoJ ν twoJ = 2ν`: for `0 < ν` it fails truncation at `|twoJ⟩`; for
  `-1 / 2 < ν`, `ν < 0` the radicand is negative and eq. (603) fails at `|twoJ⟩`; and for all
  `-1 / 2 < ν`, `ν ≠ 0` eq. (603) fails at `|twoJ + 1⟩` and the odd-`2j` `sl_ν(2, R)` relation
  fails at `|twoJ⟩`. Replacing `R` by `(-1)^{2j} R` yields `[twoJ - N]_ν` for all `twoJ`.
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial
open scoped Matrix

section HpEmbedding

/-- Linear embedding of `Fin (twoJ + 1) → ℂ` into `Fock1` sending `Pi.single k 1` to
`fockKet k.val`. -/
noncomputable def hpSpinEquiv (twoJ : ℕ) : (Fin (twoJ + 1) → ℂ) →ₗ[ℂ] Fock1 where
  toFun v := ∑ k : Fin (twoJ + 1), v k • fockKet k.val
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `hpSpinEquiv`. -/
theorem hpSpinEquiv_def (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ v = ∑ k : Fin (twoJ + 1), v k • fockKet k.val := by rfl

/-- `hpSpinEquiv twoJ` sends `Pi.single k 1` to `fockKet k.val`. -/
@[simp]
theorem hpSpinEquiv_single (twoJ : ℕ) (k : Fin (twoJ + 1)) :
    hpSpinEquiv twoJ (Pi.single k 1) = fockKet k.val := by
  rw [hpSpinEquiv_def, Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem finsupp_sum_eval {ι : Type*} (s : Finset ι) (g : ι → Fock1) (n : ℕ) :
    (∑ k ∈ s, g k) n = ∑ k ∈ s, g k n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi _ => simp [Finset.sum_insert hi]

/-- Coordinate formula for `hpSpinEquiv twoJ v` at `n : ℕ`. -/
theorem hpSpinEquiv_apply_nat (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) (n : ℕ) :
    hpSpinEquiv twoJ v n = if h : n < twoJ + 1 then v ⟨n, h⟩ else 0 := by
  rw [hpSpinEquiv_def, finsupp_sum_eval]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk; simp [show k.val ≠ n from fun h ↦ hk (Fin.ext h)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.val ≠ n by omega]

private theorem hpSpinEquiv_apply_fin (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) (k : Fin (twoJ + 1)) :
    hpSpinEquiv twoJ v k.val = v k := by
  rw [hpSpinEquiv_apply_nat, dite_eq_left k.isLt]

/-- `hpSpinEquiv twoJ` is injective. -/
theorem hpSpinEquiv_injective (twoJ : ℕ) : Function.Injective (hpSpinEquiv twoJ) := by
  intro u v h; ext k
  have hu := congrArg (fun f : Fock1 ↦ f k.val) h
  simpa [hpSpinEquiv_apply_fin] using hu

/-- The `(twoJ + 1)`-dimensional truncated Fock subspace spanned by `{fockKet n | n ≤ twoJ}`. -/
def hpTruncSubspace (twoJ : ℕ) : Submodule ℂ Fock1 where
  carrier := {u : Fock1 | ∀ n > twoJ, u n = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  smul_mem' _ _ hx n hn := by simp [hx n hn]

/-- Membership characterization of `hpTruncSubspace twoJ`. -/
@[simp]
theorem mem_hpTruncSubspace (twoJ : ℕ) (u : Fock1) :
    u ∈ hpTruncSubspace twoJ ↔ ∀ n > twoJ, u n = 0 := by rfl

/-- `fockKet n` belongs to `hpTruncSubspace twoJ` whenever `n ≤ twoJ`. -/
theorem fockKet_mem_hpTruncSubspace {twoJ n : ℕ} (hn : n ≤ twoJ) :
    fockKet n ∈ hpTruncSubspace twoJ := fun _ hm ↦ by
  rw [fockKet_apply, ite_eq_right (by omega)]

/-- Every vector in the image of `hpSpinEquiv twoJ` lies in `hpTruncSubspace twoJ`. -/
theorem hpSpinEquiv_mem_hpTruncSubspace (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ v ∈ hpTruncSubspace twoJ := fun _ hn ↦ by
  rw [hpSpinEquiv_apply_nat, dite_eq_right (by omega)]

/-- Any vector `u : Fock1` supported on `0..twoJ` equals `hpSpinEquiv twoJ (fun k ↦ u k.val)`. -/
theorem eq_hpSpinEquiv_of_trunc {twoJ : ℕ} {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    u = hpSpinEquiv twoJ (fun k ↦ u k.val) := by
  ext n; rw [hpSpinEquiv_apply_nat]
  split_ifs with hn
  · rfl
  · exact hu n (by omega)

private noncomputable def hpTruncEquiv (twoJ : ℕ) :
    (Fin (twoJ + 1) → ℂ) ≃ₗ[ℂ] hpTruncSubspace twoJ where
  toFun v := ⟨hpSpinEquiv twoJ v, hpSpinEquiv_mem_hpTruncSubspace twoJ v⟩
  invFun u := fun k ↦ u.1 k.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by ext k; exact hpSpinEquiv_apply_fin twoJ v k
  right_inv u := Subtype.ext (eq_hpSpinEquiv_of_trunc u.2).symm

private noncomputable def hpTruncAlgEquiv (twoJ : ℕ) :
    Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ≃ₐ[ℂ] Module.End ℂ (hpTruncSubspace twoJ) where
  toFun M := (hpTruncEquiv twoJ).toLinearMap.comp
    ((Matrix.toLinAlgEquiv' M : Module.End ℂ (Fin (twoJ + 1) → ℂ)).comp
      (hpTruncEquiv twoJ).symm.toLinearMap)
  invFun f := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (twoJ + 1))).symm
    ((hpTruncEquiv twoJ).symm.toLinearMap.comp (f.comp (hpTruncEquiv twoJ).toLinearMap))
  left_inv M := by
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (twoJ + 1))).injective
    dsimp only
    rw [AlgEquiv.apply_symm_apply]
    refine LinearMap.ext fun v ↦ ?_
    simp [LinearMap.comp_apply, LinearEquiv.symm_apply_apply]
  right_inv f := by
    refine LinearMap.ext fun u ↦ ?_
    change hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' ((Matrix.toLinAlgEquiv' (R := ℂ)
      (n := Fin (twoJ + 1))).symm ((hpTruncEquiv twoJ).symm.toLinearMap.comp
      (f.comp (hpTruncEquiv twoJ).toLinearMap))) ((hpTruncEquiv twoJ).symm u)) = f u
    rw [AlgEquiv.apply_symm_apply]
    change hpTruncEquiv twoJ ((hpTruncEquiv twoJ).symm (f (hpTruncEquiv twoJ
      ((hpTruncEquiv twoJ).symm u)))) = f u
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_mul' M₁ M₂ := by
    refine LinearMap.ext fun u ↦ ?_
    change hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' (M₁ * M₂) ((hpTruncEquiv twoJ).symm u)) =
      hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' M₁ ((hpTruncEquiv twoJ).symm
        (hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' M₂ ((hpTruncEquiv twoJ).symm u)))))
    rw [LinearEquiv.symm_apply_apply, map_mul, mul_apply_eq_comp]
  map_add' M₁ M₂ := by
    refine LinearMap.ext fun u ↦ ?_
    change hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' (M₁ + M₂) ((hpTruncEquiv twoJ).symm u)) =
      hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' M₁ ((hpTruncEquiv twoJ).symm u)) +
      hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' M₂ ((hpTruncEquiv twoJ).symm u))
    rw [map_add, LinearMap.add_apply, map_add]
  commutes' c := by
    refine LinearMap.ext fun u ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change hpTruncEquiv twoJ (Matrix.toLinAlgEquiv' (c • (1 : Matrix _ _ ℂ))
      ((hpTruncEquiv twoJ).symm u)) = c • u
    rw [map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self, map_smul,
      LinearEquiv.apply_symm_apply]

private def HPIntertwines (twoJ : ℕ) (M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ)
    (T : Module.End ℂ Fock1) : Prop :=
  ∀ v : Fin (twoJ + 1) → ℂ, hpSpinEquiv twoJ (M *ᵥ v) = T (hpSpinEquiv twoJ v)

private theorem hpIntertwines_of_single {twoJ : ℕ}
    {M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T : Module.End ℂ Fock1}
    (h : ∀ k : Fin (twoJ + 1), hpSpinEquiv twoJ (M *ᵥ Pi.single k 1) = T (fockKet k.val)) :
    HPIntertwines twoJ M T := by
  intro v
  have hv : v = ∑ k : Fin (twoJ + 1), v k • Pi.single k 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, hpSpinEquiv_single, h]

private theorem hpIntertwines_diagonal {twoJ : ℕ} {d : Fin (twoJ + 1) → ℂ}
    {T : Module.End ℂ Fock1}
    (h : ∀ k : Fin (twoJ + 1), T (fockKet k.val) = d k • fockKet k.val) :
    HPIntertwines twoJ (Matrix.diagonal d) T := by
  refine hpIntertwines_of_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, mul_one,
    show Pi.single k (d k) = d k • Pi.single k (1 : ℂ) from by ext i; simp [Pi.single_apply],
    map_smul, hpSpinEquiv_single, h k]

private theorem hpIntertwines_one (twoJ : ℕ) : HPIntertwines twoJ 1 1 := fun _ ↦ by simp

private theorem hpIntertwines_add {twoJ : ℕ}
    {M₁ M₂ : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T₁ T₂ : Module.End ℂ Fock1}
    (h₁ : HPIntertwines twoJ M₁ T₁) (h₂ : HPIntertwines twoJ M₂ T₂) :
    HPIntertwines twoJ (M₁ + M₂) (T₁ + T₂) := fun v ↦ by
  rw [Matrix.add_mulVec, map_add, LinearMap.add_apply, h₁ v, h₂ v]

private theorem hpIntertwines_sub {twoJ : ℕ}
    {M₁ M₂ : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T₁ T₂ : Module.End ℂ Fock1}
    (h₁ : HPIntertwines twoJ M₁ T₁) (h₂ : HPIntertwines twoJ M₂ T₂) :
    HPIntertwines twoJ (M₁ - M₂) (T₁ - T₂) := fun v ↦ by
  rw [Matrix.sub_mulVec, map_sub, LinearMap.sub_apply, h₁ v, h₂ v]

private theorem hpIntertwines_neg {twoJ : ℕ}
    {M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T : Module.End ℂ Fock1}
    (h : HPIntertwines twoJ M T) : HPIntertwines twoJ (-M) (-T) := fun v ↦ by
  rw [Matrix.neg_mulVec, map_neg, LinearMap.neg_apply, h v]

private theorem hpIntertwines_smul {twoJ : ℕ} (c : ℂ)
    {M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T : Module.End ℂ Fock1}
    (h : HPIntertwines twoJ M T) : HPIntertwines twoJ (c • M) (c • T) := fun v ↦ by
  rw [Matrix.smul_mulVec, map_smul, LinearMap.smul_apply, h v]

private theorem hpIntertwines_mul {twoJ : ℕ}
    {M₁ M₂ : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T₁ T₂ : Module.End ℂ Fock1}
    (h₁ : HPIntertwines twoJ M₁ T₁) (h₂ : HPIntertwines twoJ M₂ T₂) :
    HPIntertwines twoJ (M₁ * M₂) (T₁ * T₂) := fun v ↦ by
  rw [← Matrix.mulVec_mulVec, h₁, h₂, mul_apply_eq_comp]

private theorem hpIntertwines_preserves_trunc {twoJ : ℕ}
    {M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T : Module.End ℂ Fock1}
    (h : HPIntertwines twoJ M T) {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    ∀ n > twoJ, T u n = 0 := fun n hn ↦ by
  rw [eq_hpSpinEquiv_of_trunc hu, ← h, hpSpinEquiv_apply_nat, dite_eq_right (by omega)]

private theorem hpIntertwines_eq_on_trunc {twoJ : ℕ}
    {M₁ M₂ : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T₁ T₂ : Module.End ℂ Fock1}
    (h₁ : HPIntertwines twoJ M₁ T₁) (h₂ : HPIntertwines twoJ M₂ T₂) (hM : M₁ = M₂)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) : T₁ u = T₂ u := by
  rw [eq_hpSpinEquiv_of_trunc hu, ← h₁, ← h₂, hM]

private theorem hpTruncAlgEquiv_apply_eq_restrict {twoJ : ℕ}
    {M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ} {T : Module.End ℂ Fock1}
    (h : HPIntertwines twoJ M T)
    (hS : ∀ u ∈ hpTruncSubspace twoJ, T u ∈ hpTruncSubspace twoJ) :
    hpTruncAlgEquiv twoJ M = T.restrict hS := by
  refine LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext ?_
  change hpSpinEquiv twoJ (Matrix.toLinAlgEquiv' M (fun k ↦ u k.val)) = T u
  rw [Matrix.toLinAlgEquiv'_apply, h, ← eq_hpSpinEquiv_of_trunc hu]

private theorem hpIntertwines_diag_A {twoJ : ℕ} {ν : ℝ} {d : ℕ → ℂ}
    (hd : ∀ k : Fin (twoJ + 1), 0 < k.val →
      d (k.val - 1) = (Real.sqrt (dunklGamma ν (twoJ - k.val + 1)) : ℂ)) :
    HPIntertwines twoJ (spinJp twoJ ν) (fockDiag d * fockA ν) := by
  refine hpIntertwines_of_single fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    rw [spinJp_mulVec_single_zero, map_zero, Fin.val_zero, mul_apply_eq_comp, fockA_ket_zero,
      map_zero]
  · rw [mul_apply_eq_comp, fockA_ket, map_smul, fockDiag_ket, smul_smul, hd k hkpos]
    ext n
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply, hpSpinEquiv_apply_nat,
      Matrix.mulVec_single_one, Matrix.col_apply]
    split_ifs with hn hlt
    · rw [spinJp_apply]; dsimp only; rw [ite_eq_left (by omega)]
      rw [show twoJ - n = twoJ - k.val + 1 by omega, show n + 1 = k.val by omega]
      push_cast; ring
    · rw [spinJp_apply]; dsimp only; rw [ite_eq_right (by omega)]; ring
    · exact absurd (by omega) hn
    · simp

private theorem hpIntertwines_Ad_diag {twoJ : ℕ} {ν : ℝ} {d : ℕ → ℂ} (htop : d twoJ = 0)
    (hd : ∀ k : Fin (twoJ + 1), k.val < twoJ →
      d k.val = (Real.sqrt (dunklGamma ν (twoJ - k.val)) : ℂ)) :
    HPIntertwines twoJ (spinJm twoJ ν) (fockAd ν * fockDiag d) := by
  refine hpIntertwines_of_single fun k ↦ ?_
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp k.isLt) with hk | hk
  · have hkl : k = ⟨twoJ, Nat.lt_succ_self twoJ⟩ := Fin.ext hk
    subst hkl
    rw [spinJm_mulVec_single_last, map_zero, mul_apply_eq_comp, fockDiag_ket, htop, zero_smul,
      map_zero]
  · rw [mul_apply_eq_comp, fockDiag_ket, map_smul, fockAd_ket, smul_smul, hd k hk]
    ext n
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply, hpSpinEquiv_apply_nat,
      Matrix.mulVec_single_one, Matrix.col_apply]
    split_ifs with hn hlt
    · rw [spinJm_apply]; dsimp only; rw [ite_eq_left (by omega)]; push_cast; ring
    · rw [spinJm_apply]; dsimp only; rw [ite_eq_right (by omega)]; ring
    · exact absurd (by omega) hn
    · simp

private theorem hp_comm_J0_Jp_of_intertwines {twoJ : ℕ} {ν : ℝ} {J0 Jp : Module.End ℂ Fock1}
    (hJ0 : HPIntertwines twoJ (spinJ0 twoJ) J0)
    (hJp : HPIntertwines twoJ (spinJp twoJ ν) Jp)
    (hcomm : spinJ0 twoJ * spinJp twoJ ν - spinJp twoJ ν * spinJ0 twoJ = spinJp twoJ ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (J0 * Jp - Jp * J0) u = Jp u :=
  hpIntertwines_eq_on_trunc (hpIntertwines_sub (hpIntertwines_mul hJ0 hJp)
    (hpIntertwines_mul hJp hJ0)) hJp hcomm hu

private theorem hp_comm_J0_Jm_of_intertwines {twoJ : ℕ} {ν : ℝ} {J0 Jm : Module.End ℂ Fock1}
    (hJ0 : HPIntertwines twoJ (spinJ0 twoJ) J0)
    (hJm : HPIntertwines twoJ (spinJm twoJ ν) Jm)
    (hcomm : spinJ0 twoJ * spinJm twoJ ν - spinJm twoJ ν * spinJ0 twoJ = -(spinJm twoJ ν))
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (J0 * Jm - Jm * J0) u = -(Jm u) :=
  hpIntertwines_eq_on_trunc (hpIntertwines_sub (hpIntertwines_mul hJ0 hJm)
    (hpIntertwines_mul hJm hJ0)) (hpIntertwines_neg hJm) hcomm hu

private theorem hp_even_comm_Jp_Jm_of_intertwines {twoJ : ℕ} (h : Even twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) {J0 Jp Jm R : Module.End ℂ Fock1}
    (hJ0 : HPIntertwines twoJ (spinJ0 twoJ) J0) (hJp : HPIntertwines twoJ (spinJp twoJ ν) Jp)
    (hJm : HPIntertwines twoJ (spinJm twoJ ν) Jm) (hR : HPIntertwines twoJ (spinRJ twoJ) R)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (Jp * Jm - Jm * Jp) u = ((2 : ℂ) • (J0 * (1 + (2 * (ν : ℂ)) • R))) u :=
  hpIntertwines_eq_on_trunc (hpIntertwines_sub (hpIntertwines_mul hJp hJm)
    (hpIntertwines_mul hJm hJp)) (hpIntertwines_smul 2 (hpIntertwines_mul hJ0
    (hpIntertwines_add (hpIntertwines_one twoJ) (hpIntertwines_smul (2 * (ν : ℂ)) hR))))
    (spin_even_comm_Jp_Jm h hν) hu

private theorem smul_ket_inj {m : ℕ} {c d : ℂ} (h : c • fockKet m = d • fockKet m) : c = d := by
  simpa using congrArg (fun u : Fock1 ↦ u m) h

end HpEmbedding

section OrdinaryHolsteinPrimakoff

/-- Ordinary Holstein-Primakoff square-root factor `√(2j - N)` on `Fock1`. -/
noncomputable def hpSqrtFactor (twoJ : ℕ) : Module.End ℂ Fock1 :=
  fockDiag (fun n ↦ (Real.sqrt ((twoJ : ℝ) - n) : ℂ))

/-- Definitional unfolding of `hpSqrtFactor`. -/
theorem hpSqrtFactor_def (twoJ : ℕ) :
    hpSqrtFactor twoJ = fockDiag (fun n ↦ (Real.sqrt ((twoJ : ℝ) - n) : ℂ)) := by rfl

/-- Action of `hpSqrtFactor twoJ` on `fockKet n`. -/
@[simp]
theorem hpSqrtFactor_ket (twoJ n : ℕ) :
    hpSqrtFactor twoJ (fockKet n) = (Real.sqrt ((twoJ : ℝ) - n) : ℂ) • fockKet n :=
  fockDiag_ket _ n

/-- `hpSqrtFactor twoJ` annihilates `fockKet n` for all `n ≥ twoJ`. -/
theorem hpSqrtFactor_ket_of_ge {twoJ n : ℕ} (hn : twoJ ≤ n) :
    hpSqrtFactor twoJ (fockKet n) = 0 := by
  rw [hpSqrtFactor_ket, Real.sqrt_eq_zero_of_nonpos (by
    have : (twoJ : ℝ) ≤ n := by exact_mod_cast hn
    linarith), Complex.ofReal_zero, zero_smul]

/-- Ordinary Holstein-Primakoff raising operator `J₊ = √(2j - N) a` (`ν = 0`). -/
noncomputable def hpOrdJp (twoJ : ℕ) : Module.End ℂ Fock1 := hpSqrtFactor twoJ * fockA 0

/-- Definitional unfolding of `hpOrdJp`. -/
theorem hpOrdJp_def (twoJ : ℕ) : hpOrdJp twoJ = hpSqrtFactor twoJ * fockA 0 := by rfl

/-- Ordinary Holstein-Primakoff lowering operator `J₋ = a† √(2j - N)` (`ν = 0`). -/
noncomputable def hpOrdJm (twoJ : ℕ) : Module.End ℂ Fock1 := fockAd 0 * hpSqrtFactor twoJ

/-- Definitional unfolding of `hpOrdJm`. -/
theorem hpOrdJm_def (twoJ : ℕ) : hpOrdJm twoJ = fockAd 0 * hpSqrtFactor twoJ := by rfl

/-- Ordinary Holstein-Primakoff Cartan operator `J₀ = j - N`. -/
noncomputable def hpOrdJ0 (twoJ : ℕ) : Module.End ℂ Fock1 := ((twoJ : ℂ) / 2) • 1 - fockN

/-- Definitional unfolding of `hpOrdJ0`. -/
theorem hpOrdJ0_def (twoJ : ℕ) : hpOrdJ0 twoJ = ((twoJ : ℂ) / 2) • 1 - fockN := by rfl

/-- Action of `hpOrdJ0 twoJ` on `fockKet n`. -/
@[simp]
theorem hpOrdJ0_ket (twoJ n : ℕ) :
    hpOrdJ0 twoJ (fockKet n) = ((twoJ : ℂ) / 2 - n) • fockKet n := by
  rw [hpOrdJ0_def, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, fockN_ket,
    sub_smul]

/-- `hpOrdJm twoJ` annihilates the highest-occupied Fock state `fockKet twoJ`. -/
theorem hpOrdJm_ket_top (twoJ : ℕ) : hpOrdJm twoJ (fockKet twoJ) = 0 := by
  rw [hpOrdJm_def, mul_apply_eq_comp, hpSqrtFactor_ket_of_ge le_rfl, map_zero]

private theorem hpOrdJ0_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinJ0 twoJ) (hpOrdJ0 twoJ) := by
  rw [spinJ0_def]; exact hpIntertwines_diagonal fun k ↦ hpOrdJ0_ket twoJ k.val

private theorem hpOrdJp_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinJp twoJ 0) (hpOrdJp twoJ) := by
  rw [hpOrdJp_def, hpSqrtFactor_def]
  refine hpIntertwines_diag_A fun k hk ↦ ?_
  have hle : k.val ≤ twoJ := Nat.lt_succ_iff.mp k.isLt
  rw [dunklGamma_zero_param]
  congr 2
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hk, Nat.cast_one]
  ring

private theorem hpOrdJm_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinJm twoJ 0) (hpOrdJm twoJ) := by
  rw [hpOrdJm_def, hpSqrtFactor_def]
  refine hpIntertwines_Ad_diag (by simp) fun k hk ↦ ?_
  rw [dunklGamma_zero_param, Nat.cast_sub hk.le]

/-- `hpSpinEquiv twoJ` intertwines `spinJ0 twoJ` with `hpOrdJ0 twoJ`. -/
theorem hpOrdJ0_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJ0 twoJ *ᵥ v) = hpOrdJ0 twoJ (hpSpinEquiv twoJ v) :=
  hpOrdJ0_hpIntertwines twoJ v

/-- `hpSpinEquiv twoJ` intertwines `spinJp twoJ 0` with `hpOrdJp twoJ`. -/
theorem hpOrdJp_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJp twoJ 0 *ᵥ v) = hpOrdJp twoJ (hpSpinEquiv twoJ v) :=
  hpOrdJp_hpIntertwines twoJ v

/-- `hpSpinEquiv twoJ` intertwines `spinJm twoJ 0` with `hpOrdJm twoJ`. -/
theorem hpOrdJm_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJm twoJ 0 *ᵥ v) = hpOrdJm twoJ (hpSpinEquiv twoJ v) :=
  hpOrdJm_hpIntertwines twoJ v

/-- The ordinary HP operators preserve the truncated subspace `span {fockKet n | n ≤ twoJ}`. -/
theorem hpOrd_preserves_trunc (twoJ : ℕ) (u : Fock1) (hu : ∀ n > twoJ, u n = 0) :
    (∀ n > twoJ, hpOrdJp twoJ u n = 0) ∧
      (∀ n > twoJ, hpOrdJm twoJ u n = 0) ∧
      (∀ n > twoJ, hpOrdJ0 twoJ u n = 0) :=
  ⟨hpIntertwines_preserves_trunc (hpOrdJp_hpIntertwines twoJ) hu,
    hpIntertwines_preserves_trunc (hpOrdJm_hpIntertwines twoJ) hu,
    hpIntertwines_preserves_trunc (hpOrdJ0_hpIntertwines twoJ) hu⟩

/-- Invariant-subspace proofs for `hpOrdJ0`, `hpOrdJp`, and `hpOrdJm` on `hpTruncSubspace twoJ`. -/
theorem hpOrd_mapsTo_trunc (twoJ : ℕ) :
    (∀ u ∈ hpTruncSubspace twoJ, hpOrdJ0 twoJ u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpOrdJp twoJ u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpOrdJm twoJ u ∈ hpTruncSubspace twoJ) :=
  ⟨fun _ hu ↦ hpIntertwines_preserves_trunc (hpOrdJ0_hpIntertwines twoJ) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpOrdJp_hpIntertwines twoJ) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpOrdJm_hpIntertwines twoJ) hu⟩

/-- Ordinary HP commutator `[J₊, J₋] = 2 J₀` on vectors supported on `0..twoJ`. -/
theorem hpOrd_comm_Jp_Jm_trunc (twoJ : ℕ) {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpOrdJp twoJ * hpOrdJm twoJ - hpOrdJm twoJ * hpOrdJp twoJ) u =
      ((2 : ℂ) • hpOrdJ0 twoJ) u :=
  hpIntertwines_eq_on_trunc (hpIntertwines_sub (hpIntertwines_mul (hpOrdJp_hpIntertwines twoJ)
    (hpOrdJm_hpIntertwines twoJ)) (hpIntertwines_mul (hpOrdJm_hpIntertwines twoJ)
    (hpOrdJp_hpIntertwines twoJ))) (hpIntertwines_smul 2 (hpOrdJ0_hpIntertwines twoJ))
    (spin_isSlNu2 (by norm_num : (-1 : ℝ) / 2 < 0)).comm_Jp_Jm_zero_param hu

/-- Ordinary HP commutator `[J₀, J₊] = J₊` on vectors supported on `0..twoJ`. -/
theorem hpOrd_comm_J0_Jp_trunc (twoJ : ℕ) {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpOrdJ0 twoJ * hpOrdJp twoJ - hpOrdJp twoJ * hpOrdJ0 twoJ) u = hpOrdJp twoJ u :=
  hp_comm_J0_Jp_of_intertwines (hpOrdJ0_hpIntertwines twoJ) (hpOrdJp_hpIntertwines twoJ)
    (spin_isSlNu2 (by norm_num : (-1 : ℝ) / 2 < 0)).comm_J0_Jp hu

/-- Ordinary HP commutator `[J₀, J₋] = -J₋` on vectors supported on `0..twoJ`. -/
theorem hpOrd_comm_J0_Jm_trunc (twoJ : ℕ) {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpOrdJ0 twoJ * hpOrdJm twoJ - hpOrdJm twoJ * hpOrdJ0 twoJ) u = -(hpOrdJm twoJ u) :=
  hp_comm_J0_Jm_of_intertwines (hpOrdJ0_hpIntertwines twoJ) (hpOrdJm_hpIntertwines twoJ)
    (spin_isSlNu2 (by norm_num : (-1 : ℝ) / 2 < 0)).comm_J0_Jm hu

section OrdLieTriple

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSl2Triple_map_algEquiv {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A]
    [Algebra ℂ B] (φ : A ≃ₐ[ℂ] B) {h e f : A} (hs : IsSl2Triple h e f) :
    IsSl2Triple (φ h) (φ e) (φ f) where
  h_ne_zero := fun hz ↦ hs.h_ne_zero (φ.injective (hz.trans (map_zero φ).symm))
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub]
    have hl := hs.lie_e_f; rw [LieRing.of_associative_ring_bracket] at hl; rw [hl]
  lie_h_e_nsmul := by
    rw [LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub]
    have hl := hs.lie_h_e_nsmul; rw [LieRing.of_associative_ring_bracket] at hl; rw [hl, map_nsmul]
  lie_h_f_nsmul := by
    rw [LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub]
    have hl := hs.lie_h_f_nsmul; rw [LieRing.of_associative_ring_bracket] at hl
    rw [hl, map_neg, map_nsmul]

/-- For `1 ≤ twoJ`, the restricted ordinary Holstein-Primakoff operators form an `IsSl2Triple`
on the truncated Fock subspace `hpTruncSubspace twoJ`. -/
theorem hpOrd_isSl2Triple {twoJ : ℕ} (hJ : 1 ≤ twoJ) :
    let hM := hpOrd_mapsTo_trunc twoJ
    IsSl2Triple
      ((2 : ℂ) • (hpOrdJ0 twoJ).restrict hM.1)
      ((hpOrdJp twoJ).restrict hM.2.1)
      ((hpOrdJm twoJ).restrict hM.2.2) := by
  intro hM
  have hs := isSl2Triple_map_algEquiv (hpTruncAlgEquiv twoJ) (spin_isSl2Triple hJ)
  rwa [map_smul, hpTruncAlgEquiv_apply_eq_restrict (hpOrdJ0_hpIntertwines twoJ) hM.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpOrdJp_hpIntertwines twoJ) hM.2.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpOrdJm_hpIntertwines twoJ) hM.2.2] at hs

/-- For `1 ≤ twoJ`, the spin-`j` linear operators on `Fin (twoJ + 1) → ℂ` form an
`IsSl2Triple`. -/
theorem spin_toLin'_isSl2Triple {twoJ : ℕ} (hJ : 1 ≤ twoJ) :
    IsSl2Triple
      ((2 : ℂ) • Matrix.toLinAlgEquiv' (spinJ0 twoJ))
      (Matrix.toLinAlgEquiv' (spinJp twoJ 0))
      (Matrix.toLinAlgEquiv' (spinJm twoJ 0)) := by
  simpa [map_smul] using isSl2Triple_map_algEquiv
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (twoJ + 1))) (spin_isSl2Triple hJ)

end OrdLieTriple

end OrdinaryHolsteinPrimakoff

section DeformedRadicand

private theorem neg_one_pow_sub_comm {R : Type*} [CommRing R] {a b : ℕ} (hb : b ≤ a) :
    (-1 : R) ^ (a - b) = (-1 : R) ^ a * (-1 : R) ^ b := by
  have hadd : (-1 : R) ^ (a - b) * (-1 : R) ^ b = (-1 : R) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  calc
    (-1 : R) ^ (a - b) = (-1 : R) ^ (a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [← mul_assoc, hadd]

/-- Radicand in the paper's deformed Holstein-Primakoff realization (eqs. (610)–(612)):
`((2j - n)(n + 1) + ν(1 + 2j + (-1)^n (-1 + 2j - 2n))) / (n + 1 + ν(1 + (-1)^n))`. -/
noncomputable def hpRadicand (twoJ : ℕ) (ν : ℝ) (n : ℕ) : ℝ :=
  (((twoJ : ℝ) - n) * (n + 1) + ν * (1 + twoJ + (-1 : ℝ) ^ n * (-1 + twoJ - 2 * n))) /
    (n + 1 + ν * (1 + (-1 : ℝ) ^ n))

/-- Definitional unfolding of `hpRadicand`. -/
theorem hpRadicand_def (twoJ : ℕ) (ν : ℝ) (n : ℕ) :
    hpRadicand twoJ ν n =
      (((twoJ : ℝ) - n) * (n + 1) + ν * (1 + twoJ + (-1 : ℝ) ^ n * (-1 + twoJ - 2 * n))) /
        (n + 1 + ν * (1 + (-1 : ℝ) ^ n)) := by rfl

private theorem hpRadicand_denom_eq_dunklGamma (ν : ℝ) (n : ℕ) :
    (n : ℝ) + 1 + ν * (1 + (-1 : ℝ) ^ n) = dunklGamma ν (n + 1) := by
  rw [dunklGamma_eq_pow, pow_succ]; push_cast; ring

/-- Positivity of the `hpRadicand` denominator for `-1 / 2 < ν`. -/
theorem hpRadicand_denom_pos {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    0 < (n : ℝ) + 1 + ν * (1 + (-1 : ℝ) ^ n) := by
  rw [hpRadicand_denom_eq_dunklGamma]
  exact dunklGamma_pos hν (Nat.succ_pos n)

/-- For `Even twoJ` and `n ≤ twoJ`, the numerator of `hpRadicand` factors as
`dunklGamma ν (twoJ - n) * dunklGamma ν (n + 1)`. -/
theorem hpRadicand_num_eq_of_even {twoJ : ℕ} (h : Even twoJ) (ν : ℝ) {n : ℕ} (hn : n ≤ twoJ) :
    ((twoJ : ℝ) - n) * (n + 1) + ν * (1 + twoJ + (-1 : ℝ) ^ n * (-1 + twoJ - 2 * n)) =
      dunklGamma ν (twoJ - n) * dunklGamma ν (n + 1) := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow, Nat.cast_sub hn, neg_one_pow_sub_comm hn,
    h.neg_one_pow, one_mul, pow_succ]
  push_cast
  rcases Nat.even_or_odd n with hn' | hn' <;> simp [hn'.neg_one_pow] <;> ring

/-- For `Even twoJ`, `-1 / 2 < ν`, and `n ≤ twoJ`,
`hpRadicand twoJ ν n = dunklGamma ν (twoJ - n)`. -/
theorem hpRadicand_eq_dunklGamma_of_even {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) : hpRadicand twoJ ν n = dunklGamma ν (twoJ - n) := by
  rw [hpRadicand_def, hpRadicand_num_eq_of_even h ν hn, hpRadicand_denom_eq_dunklGamma]
  exact mul_div_cancel_right₀ _ (dunklGamma_pos hν (Nat.succ_pos n)).ne'

/-- Nonnegativity of `hpRadicand twoJ ν n` for `Even twoJ`, `-1 / 2 < ν`, and `n ≤ twoJ`. -/
theorem hpRadicand_nonneg_of_even {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) : 0 ≤ hpRadicand twoJ ν n := by
  rw [hpRadicand_eq_dunklGamma_of_even h hν hn]
  exact dunklGamma_nonneg hν _

/-- Diagonal square-root operator in the paper's deformed HP formula (eqs. (610)–(612)). -/
noncomputable def hpDeformedRadOp (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  fockDiag (fun n ↦ (Real.sqrt (hpRadicand twoJ ν n) : ℂ))

/-- Definitional unfolding of `hpDeformedRadOp`. -/
theorem hpDeformedRadOp_def (twoJ : ℕ) (ν : ℝ) :
    hpDeformedRadOp twoJ ν = fockDiag (fun n ↦ (Real.sqrt (hpRadicand twoJ ν n) : ℂ)) := by rfl

/-- Action of `hpDeformedRadOp twoJ ν` on `fockKet n`. -/
@[simp]
theorem hpDeformedRadOp_ket (twoJ : ℕ) (ν : ℝ) (n : ℕ) :
    hpDeformedRadOp twoJ ν (fockKet n) = (Real.sqrt (hpRadicand twoJ ν n) : ℂ) • fockKet n :=
  fockDiag_ket _ n

/-- Paper's deformed HP raising operator `J₊` (eq. (610)). -/
noncomputable def hpDefJp (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  hpDeformedRadOp twoJ ν * fockA ν

/-- Definitional unfolding of `hpDefJp`. -/
theorem hpDefJp_def (twoJ : ℕ) (ν : ℝ) :
    hpDefJp twoJ ν = hpDeformedRadOp twoJ ν * fockA ν := by rfl

/-- Paper's deformed HP lowering operator `J₋` (eq. (612)). -/
noncomputable def hpDefJm (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  fockAd ν * hpDeformedRadOp twoJ ν

/-- Definitional unfolding of `hpDefJm`. -/
theorem hpDefJm_def (twoJ : ℕ) (ν : ℝ) :
    hpDefJm twoJ ν = fockAd ν * hpDeformedRadOp twoJ ν := by rfl

/-- Paper's deformed HP Cartan operator `J₀ = j - N` (eq. (608)). -/
noncomputable def hpDefJ0 (twoJ : ℕ) : Module.End ℂ Fock1 := ((twoJ : ℂ) / 2) • 1 - fockN

/-- Definitional unfolding of `hpDefJ0`. -/
theorem hpDefJ0_def (twoJ : ℕ) : hpDefJ0 twoJ = ((twoJ : ℂ) / 2) • 1 - fockN := by rfl

/-- Action of `hpDefJ0 twoJ` on `fockKet n`. -/
@[simp]
theorem hpDefJ0_ket (twoJ n : ℕ) :
    hpDefJ0 twoJ (fockKet n) = ((twoJ : ℂ) / 2 - n) • fockKet n := hpOrdJ0_ket twoJ n

/-- Paper's deformed HP parity operator `R = (-1)^N` (eq. (608)). -/
noncomputable def hpDefR : Module.End ℂ Fock1 := fockR

/-- Definitional unfolding of `hpDefR`. -/
theorem hpDefR_def : hpDefR = fockR := by rfl

/-- Action of `hpDefR` on `fockKet n`. -/
@[simp]
theorem hpDefR_ket (n : ℕ) : hpDefR (fockKet n) = (-1 : ℂ) ^ n • fockKet n := fockR_ket n

end DeformedRadicand

section EvenSector

private theorem hpDefJ0_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinJ0 twoJ) (hpDefJ0 twoJ) := by
  rw [spinJ0_def]; exact hpIntertwines_diagonal fun k ↦ hpDefJ0_ket twoJ k.val

private theorem hpDefR_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinRJ twoJ) hpDefR := by
  rw [spinRJ_def]; exact hpIntertwines_diagonal fun k ↦ hpDefR_ket k.val

private theorem hpDefJp_hpIntertwines {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    HPIntertwines twoJ (spinJp twoJ ν) (hpDefJp twoJ ν) := by
  rw [hpDefJp_def, hpDeformedRadOp_def]
  refine hpIntertwines_diag_A fun k hk ↦ ?_
  rw [hpRadicand_eq_dunklGamma_of_even h hν (by omega),
    show twoJ - (k.val - 1) = twoJ - k.val + 1 by omega]

private theorem hpDefJm_hpIntertwines {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    HPIntertwines twoJ (spinJm twoJ ν) (hpDefJm twoJ ν) := by
  rw [hpDefJm_def, hpDeformedRadOp_def]
  refine hpIntertwines_Ad_diag ?_ fun k hk ↦ ?_
  · rw [hpRadicand_eq_dunklGamma_of_even h hν le_rfl, Nat.sub_self, dunklGamma_zero,
      Real.sqrt_zero, Complex.ofReal_zero]
  · rw [hpRadicand_eq_dunklGamma_of_even h hν hk.le]

/-- For `Even twoJ` and `-1 / 2 < ν`, `hpDefJm twoJ ν` annihilates `fockKet twoJ`. -/
theorem hpDefJm_ket_top {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    hpDefJm twoJ ν (fockKet twoJ) = 0 := by
  rw [hpDefJm_def, mul_apply_eq_comp, hpDeformedRadOp_ket,
    hpRadicand_eq_dunklGamma_of_even h hν le_rfl, Nat.sub_self, dunklGamma_zero, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul, map_zero]

/-- `hpSpinEquiv twoJ` intertwines `spinJ0 twoJ` with `hpDefJ0 twoJ`. -/
theorem hpDefJ0_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJ0 twoJ *ᵥ v) = hpDefJ0 twoJ (hpSpinEquiv twoJ v) :=
  hpDefJ0_hpIntertwines twoJ v

/-- `hpSpinEquiv twoJ` intertwines `spinRJ twoJ` with `hpDefR`. -/
theorem hpDefR_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinRJ twoJ *ᵥ v) = hpDefR (hpSpinEquiv twoJ v) :=
  hpDefR_hpIntertwines twoJ v

/-- For `Even twoJ` and `-1 / 2 < ν`, `hpSpinEquiv twoJ` intertwines `spinJp` with `hpDefJp`. -/
theorem hpDefJp_intertwine {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJp twoJ ν *ᵥ v) = hpDefJp twoJ ν (hpSpinEquiv twoJ v) :=
  hpDefJp_hpIntertwines h hν v

/-- For `Even twoJ` and `-1 / 2 < ν`, `hpSpinEquiv twoJ` intertwines `spinJm` with `hpDefJm`. -/
theorem hpDefJm_intertwine {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJm twoJ ν *ᵥ v) = hpDefJm twoJ ν (hpSpinEquiv twoJ v) :=
  hpDefJm_hpIntertwines h hν v

/-- For `Even twoJ` and `-1 / 2 < ν`, the deformed HP operators preserve the `(twoJ + 1)`-dim
truncated Fock subspace `span {fockKet n | n ≤ twoJ}`. -/
theorem hpDef_preserves_trunc {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    (u : Fock1) (hu : ∀ n > twoJ, u n = 0) :
    (∀ n > twoJ, hpDefJp twoJ ν u n = 0) ∧
      (∀ n > twoJ, hpDefJm twoJ ν u n = 0) ∧
      (∀ n > twoJ, hpDefJ0 twoJ u n = 0) ∧
      (∀ n > twoJ, hpDefR u n = 0) :=
  ⟨hpIntertwines_preserves_trunc (hpDefJp_hpIntertwines h hν) hu,
    hpIntertwines_preserves_trunc (hpDefJm_hpIntertwines h hν) hu,
    hpIntertwines_preserves_trunc (hpDefJ0_hpIntertwines twoJ) hu,
    hpIntertwines_preserves_trunc (hpDefR_hpIntertwines twoJ) hu⟩

/-- Even-`2j` commutator `[J₊, J₋] = 2 J₀ (1 + 2ν R)` (eq. (603)) on vectors supported on
`0..twoJ`. -/
theorem hpDef_even_comm_Jp_Jm_trunc {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) u =
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) u :=
  hp_even_comm_Jp_Jm_of_intertwines h hν (hpDefJ0_hpIntertwines twoJ)
    (hpDefJp_hpIntertwines h hν) (hpDefJm_hpIntertwines h hν) (hpDefR_hpIntertwines twoJ) hu

/-- Even-`2j` commutator `[J₊, J₋] |n⟩ = 2 J₀ (1 + 2ν R) |n⟩` for `n ≤ twoJ`. -/
theorem hpDef_even_comm_Jp_Jm_ket {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet n) =
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet n) :=
  hpDef_even_comm_Jp_Jm_trunc h hν (fockKet_mem_hpTruncSubspace hn)

/-- Even-`2j` commutators `[J₀, J₊] = J₊` and `[J₀, J₋] = -J₋` (eq. (604)) on vectors supported
on `0..twoJ`. -/
theorem hpDef_even_comm_J0_trunc {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpDefJ0 twoJ * hpDefJp twoJ ν - hpDefJp twoJ ν * hpDefJ0 twoJ) u = hpDefJp twoJ ν u ∧
      (hpDefJ0 twoJ * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJ0 twoJ) u =
        -(hpDefJm twoJ ν u) :=
  ⟨hp_comm_J0_Jp_of_intertwines (hpDefJ0_hpIntertwines twoJ) (hpDefJp_hpIntertwines h hν)
      (spin_isSlNu2 hν).comm_J0_Jp hu,
    hp_comm_J0_Jm_of_intertwines (hpDefJ0_hpIntertwines twoJ) (hpDefJm_hpIntertwines h hν)
      (spin_isSlNu2 hν).comm_J0_Jm hu⟩

/-- Even-`2j` commutators `[J₀, J₊] |n⟩ = J₊ |n⟩` and `[J₀, J₋] |n⟩ = -J₋ |n⟩` for `n ≤ twoJ`. -/
theorem hpDef_even_comm_J0_ket {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) :
    (hpDefJ0 twoJ * hpDefJp twoJ ν - hpDefJp twoJ ν * hpDefJ0 twoJ) (fockKet n) =
        hpDefJp twoJ ν (fockKet n) ∧
      (hpDefJ0 twoJ * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJ0 twoJ) (fockKet n) =
        -(hpDefJm twoJ ν (fockKet n)) :=
  hpDef_even_comm_J0_trunc h hν (fockKet_mem_hpTruncSubspace hn)

end EvenSector

section Erratum4

/-- For `Odd twoJ`, `hpRadicand twoJ ν twoJ = 2 * ν` at the top state `n = twoJ`. -/
theorem hpRadicand_odd_at_top {twoJ : ℕ} (h : Odd twoJ) (ν : ℝ) :
    hpRadicand twoJ ν twoJ = 2 * ν := by
  rw [hpRadicand_def, h.neg_one_pow]
  have hden : (twoJ : ℝ) + 1 + ν * (1 + (-1 : ℝ)) = (twoJ : ℝ) + 1 := by ring
  have hnum : ((twoJ : ℝ) - twoJ) * (twoJ + 1) +
      ν * (1 + twoJ + (-1 : ℝ) * (-1 + twoJ - 2 * twoJ)) = 2 * ν * ((twoJ : ℝ) + 1) := by ring
  rw [hden, hnum]
  exact mul_div_cancel_right₀ _ (by positivity : (0 : ℝ) < (twoJ : ℝ) + 1).ne'

/-- For `Odd twoJ` and `-1 / 2 < ν`, `hpRadicand twoJ ν (twoJ + 1) = -1`. -/
theorem hpRadicand_odd_at_top_succ {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    hpRadicand twoJ ν (twoJ + 1) = -1 := by
  rw [hpRadicand_def, pow_succ, h.neg_one_pow]
  have hpos : (0 : ℝ) < (twoJ : ℝ) + 2 + 2 * ν := by linarith
  have hden : ((twoJ + 1 : ℕ) : ℝ) + 1 + ν * (1 + (-1 : ℝ) * -1) = (twoJ : ℝ) + 2 + 2 * ν := by
    push_cast; ring
  have hnum : ((twoJ : ℝ) - (twoJ + 1 : ℕ)) * ((twoJ + 1 : ℕ) + 1) +
      ν * (1 + twoJ + (-1 : ℝ) * -1 * (-1 + twoJ - 2 * (twoJ + 1 : ℕ))) =
      -((twoJ : ℝ) + 2 + 2 * ν) := by push_cast; ring
  rw [hden, hnum, neg_div, div_self hpos.ne']

/-- For `Odd twoJ` and `-1 / 2 < ν`, `hpRadicand twoJ ν (twoJ - 1) = 1`. -/
theorem hpRadicand_odd_at_top_pred {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    hpRadicand twoJ ν (twoJ - 1) = 1 := by
  have hge : 1 ≤ twoJ := Nat.pos_of_ne_zero (fun hz ↦ by subst hz; simp at h)
  have hev : Even (twoJ - 1) := by rcases h with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  rw [hpRadicand_def, hev.neg_one_pow, Nat.cast_sub hge]
  push_cast
  have htwoJ : (1 : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast hge
  have hpos : (0 : ℝ) < (twoJ : ℝ) + 2 * ν := by linarith
  have hden : ((twoJ : ℝ) - 1) + 1 + ν * (1 + 1) = (twoJ : ℝ) + 2 * ν := by ring
  have hnum : ((twoJ : ℝ) - ((twoJ : ℝ) - 1)) * (((twoJ : ℝ) - 1) + 1) +
      ν * (1 + twoJ + 1 * (-1 + twoJ - 2 * ((twoJ : ℝ) - 1))) = (twoJ : ℝ) + 2 * ν := by ring
  rw [hden, hnum, div_self hpos.ne']

/-- Erratum 4 (truncation failure for `0 < ν`): for every `Odd twoJ` and `0 < ν`,
`hpDefJm twoJ ν (fockKet twoJ) ≠ 0`. -/
theorem erratum_hp_odd_pos_no_trunc {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : 0 < ν) :
    hpDefJm twoJ ν (fockKet twoJ) ≠ 0 := by
  intro hzero
  rw [hpDefJm_def, mul_apply_eq_comp, hpDeformedRadOp_ket, hpRadicand_odd_at_top h ν, map_smul,
    fockAd_ket, smul_smul, ← zero_smul ℂ (fockKet (twoJ + 1))] at hzero
  have h1 : (Real.sqrt (2 * ν) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith))
  have h2 : (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (dunklGamma_pos (by linarith)
      (Nat.succ_pos twoJ)))
  exact absurd (mul_eq_zero.mp (smul_ket_inj hzero)) (not_or.mpr ⟨h1, h2⟩)

/-- Erratum 4 (negative radicand for `ν < 0`): for every `Odd twoJ` and `ν < 0`,
`hpRadicand twoJ ν twoJ < 0`. -/
theorem erratum_hp_odd_neg_radicand {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν0 : ν < 0) :
    hpRadicand twoJ ν twoJ < 0 := by
  rw [hpRadicand_odd_at_top h ν]; linarith

private theorem sqrt_dunklGamma_odd_succ_sq {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) * (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) =
      (twoJ : ℂ) + 1 := by
  have hev : Even (twoJ + 1) := h.add_odd odd_one
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dunklGamma_nonneg hν _), dunklGamma_eq_pow,
    hev.neg_one_pow]
  push_cast; ring

private theorem sqrt_two_mul_sq {ν : ℝ} (hν : 0 ≤ ν) :
    (Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (2 * ν) : ℂ) = 2 * (ν : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl

private theorem hpDef_comm_odd_top_rhs {twoJ : ℕ} (h : Odd twoJ) (ν : ℝ) :
    ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet twoJ) =
      (-((twoJ : ℂ) * (1 - 2 * (ν : ℂ)))) • fockKet twoJ := by
  rw [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, hpDefR_ket, h.neg_one_pow]
  simp only [smul_smul]
  nth_rw 1 [← one_smul ℂ (fockKet twoJ)]
  rw [← add_smul, map_smul, hpDefJ0_ket, smul_smul, smul_smul]
  congr 1; ring

private theorem hpDef_Jm_Jp_odd_top {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    (hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet twoJ) =
      ((twoJ : ℂ) + 2 * (ν : ℂ)) • fockKet twoJ := by
  have hge : 1 ≤ twoJ := Nat.pos_of_ne_zero (fun hz ↦ by subst hz; simp at h)
  have hpred : (twoJ - 1) + 1 = twoJ := Nat.sub_add_cancel hge
  rw [mul_apply_eq_comp, hpDefJp_def, mul_apply_eq_comp, fockA_ket, map_smul,
    hpDeformedRadOp_ket, hpRadicand_odd_at_top_pred h hν, Real.sqrt_one, Complex.ofReal_one,
    one_smul, hpDefJm_def, map_smul, mul_apply_eq_comp, hpDeformedRadOp_ket,
    hpRadicand_odd_at_top_pred h hν, Real.sqrt_one, Complex.ofReal_one, one_smul, fockAd_ket,
    hpred, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dunklGamma_nonneg hν twoJ), dunklGamma_eq_pow,
    h.neg_one_pow]
  push_cast; ring

private theorem hpDef_Jp_Jm_odd_top_of_nonpos {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν0 : ν ≤ 0) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν) (fockKet twoJ) = 0 := by
  rw [mul_apply_eq_comp, hpDefJm_def, mul_apply_eq_comp, hpDeformedRadOp_ket,
    hpRadicand_odd_at_top h ν, Real.sqrt_eq_zero_of_nonpos (by linarith), Complex.ofReal_zero,
    zero_smul, map_zero, map_zero]

private theorem hpDef_Jp_Jm_odd_top_of_nonneg {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν0 : 0 ≤ ν) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν) (fockKet twoJ) =
      (2 * (ν : ℂ) * ((twoJ : ℂ) + 1)) • fockKet twoJ := by
  rw [mul_apply_eq_comp, hpDefJm_def, mul_apply_eq_comp, hpDeformedRadOp_ket,
    hpRadicand_odd_at_top h ν, map_smul, fockAd_ket, hpDefJp_def, map_smul, map_smul,
    mul_apply_eq_comp, fockA_ket, Nat.add_sub_cancel, map_smul, hpDeformedRadOp_ket,
    hpRadicand_odd_at_top h ν, smul_smul, smul_smul, smul_smul]
  congr 1
  have hre : (Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) *
      (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) * (Real.sqrt (2 * ν) : ℂ) =
      ((Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (2 * ν) : ℂ)) *
        ((Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) *
          (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ)) := by ring
  rw [hre, sqrt_two_mul_sq hν0, sqrt_dunklGamma_odd_succ_sq h (by linarith)]

/-- Erratum 4 (commutator failure at `fockKet twoJ` for `-1 / 2 < ν`, `ν < 0`): eq. (603) fails
at `fockKet twoJ` because the negative radicand truncates `hpDefJm |twoJ⟩` to `0`. -/
theorem erratum_hp_odd_comm_false {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) (hν0 : ν < 0) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet twoJ) ≠
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet twoJ) := by
  intro heq
  rw [LinearMap.sub_apply, hpDef_Jp_Jm_odd_top_of_nonpos h hν0.le, hpDef_Jm_Jp_odd_top h hν,
    zero_sub, ← neg_smul, hpDef_comm_odd_top_rhs h ν] at heq
  have hdiff : (ν : ℂ) * ((twoJ : ℂ) + 1) = 0 := by
    linear_combination -(smul_ket_inj heq) / 2
  have h1 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne
  have h2 : (twoJ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero twoJ
  simp [h1, h2] at hdiff

/-- At `fockKet twoJ` for `Odd twoJ` and `0 < ν`, `(hpDefJp, hpDefJm)` agrees with the RHS of
eq. (603) only because `hpDefJm |twoJ⟩` leaks outside the `(twoJ + 1)`-dim subspace to
`|twoJ + 1⟩` and returns. -/
theorem hpDef_odd_comm_at_top_of_pos {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : 0 < ν) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet twoJ) =
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet twoJ) := by
  rw [LinearMap.sub_apply, hpDef_Jp_Jm_odd_top_of_nonneg h hν.le,
    hpDef_Jm_Jp_odd_top h (by linarith), ← sub_smul, hpDef_comm_odd_top_rhs h ν]
  congr 1; ring

/-- Erratum 4 (commutator failure at `fockKet (twoJ + 1)` for all `-1 / 2 < ν`): eq. (603)
fails on `fockKet (twoJ + 1)` for every `Odd twoJ` and `-1 / 2 < ν`. -/
theorem erratum_hp_odd_comm_succ_false {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet (twoJ + 1)) ≠
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet (twoJ + 1)) := by
  have hev : Even (twoJ + 1) := h.add_odd odd_one
  have hrhs : ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) (fockKet (twoJ + 1)) =
      (-(((twoJ : ℂ) + 2) * (1 + 2 * (ν : ℂ)))) • fockKet (twoJ + 1) := by
    rw [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, hpDefR_ket, hev.neg_one_pow]
    simp only [smul_smul]
    nth_rw 1 [← one_smul ℂ (fockKet (twoJ + 1))]
    rw [← add_smul, map_smul, hpDefJ0_ket, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have h1 : (hpDefJp twoJ ν * hpDefJm twoJ ν) (fockKet (twoJ + 1)) = 0 := by
    rw [mul_apply_eq_comp, hpDefJm_def, mul_apply_eq_comp, hpDeformedRadOp_ket,
      hpRadicand_odd_at_top_succ h hν, Real.sqrt_eq_zero_of_nonpos (by norm_num),
      Complex.ofReal_zero, zero_smul, map_zero, map_zero]
  have h2 : (hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet (twoJ + 1)) =
      ((Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (2 * ν) : ℂ) * ((twoJ : ℂ) + 1)) •
        fockKet (twoJ + 1) := by
    rw [mul_apply_eq_comp, hpDefJp_def, mul_apply_eq_comp, fockA_ket, Nat.add_sub_cancel,
      map_smul, hpDeformedRadOp_ket, hpRadicand_odd_at_top h ν, hpDefJm_def, map_smul,
      map_smul, mul_apply_eq_comp, hpDeformedRadOp_ket, hpRadicand_odd_at_top h ν, map_smul,
      fockAd_ket, smul_smul, smul_smul, smul_smul]
    congr 1
    have hre : (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) * (Real.sqrt (2 * ν) : ℂ) *
        (Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) =
        (Real.sqrt (2 * ν) : ℂ) * (Real.sqrt (2 * ν) : ℂ) *
          ((Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ) *
            (Real.sqrt (dunklGamma ν (twoJ + 1)) : ℂ)) := by ring
    rw [hre, sqrt_dunklGamma_odd_succ_sq h hν]
  intro heq
  rw [LinearMap.sub_apply, h1, zero_sub, h2, ← neg_smul, hrhs] at heq
  have hcoord := smul_ket_inj heq
  rcases le_or_gt ν 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Complex.ofReal_zero] at hcoord
    have hmul : ((twoJ : ℂ) + 2) * (1 + 2 * (ν : ℂ)) = 0 := by linear_combination hcoord
    have h1 : (twoJ : ℂ) + 2 ≠ 0 := by
      simpa [Complex.ofReal_add] using
        Complex.ofReal_ne_zero.mpr (by positivity : ((twoJ : ℝ) + 2) ≠ 0)
    have h2 : 1 + 2 * (ν : ℂ) ≠ 0 := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        Complex.ofReal_ne_zero.mpr (by linarith : (1 + 2 * ν : ℝ) ≠ 0)
    exact absurd hmul (mul_ne_zero h1 h2)
  · rw [sqrt_two_mul_sq hgt.le] at hcoord
    have hposC : ((2 * ν + twoJ + 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hcoord
    exact absurd (Complex.ofReal_eq_zero.mp hposC) (by linarith)

/-- Erratum 4 (failure against the true odd-`2j` `sl_ν(2, R)` relation for all `-1 / 2 < ν`,
`ν ≠ 0`): at `fockKet twoJ`, `[hpDefJp, hpDefJm]` differs from `2 J₀ + 2ν(2ν + 2j + 1) R`. -/
theorem erratum_hp_odd_slNu2_comm_false {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    (hpDefJp twoJ ν * hpDefJm twoJ ν - hpDefJm twoJ ν * hpDefJp twoJ ν) (fockKet twoJ) ≠
      ((2 : ℂ) • hpDefJ0 twoJ +
        (2 * (ν : ℂ) * (2 * ν + twoJ + 1)) • hpDefR) (fockKet twoJ) := by
  have hrhs : ((2 : ℂ) • hpDefJ0 twoJ +
      (2 * (ν : ℂ) * (2 * ν + twoJ + 1)) • hpDefR) (fockKet twoJ) =
      (-((twoJ : ℂ) + 2 * (ν : ℂ) * (2 * ν + twoJ + 1))) • fockKet twoJ := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hpDefJ0_ket, hpDefR_ket,
      h.neg_one_pow, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  have hge : (1 : ℝ) ≤ (twoJ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hz ↦ by subst hz; simp at h)
  have hnuC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0
  intro heq
  rw [LinearMap.sub_apply, hpDef_Jm_Jp_odd_top h hν, hrhs] at heq
  rcases lt_or_gt_of_ne hν0 with hlt | hgt
  · rw [hpDef_Jp_Jm_odd_top_of_nonpos h hlt.le, zero_sub, ← neg_smul] at heq
    have hdiff : (ν : ℂ) * (2 * (ν : ℂ) + (twoJ : ℂ)) = 0 := by
      linear_combination (smul_ket_inj heq) / 2
    have hpos : 2 * (ν : ℂ) + (twoJ : ℂ) ≠ 0 := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        Complex.ofReal_ne_zero.mpr (by linarith : (2 * ν + twoJ : ℝ) ≠ 0)
    simp [hnuC, hpos] at hdiff
  · rw [hpDef_Jp_Jm_odd_top_of_nonneg h hgt.le, ← sub_smul] at heq
    have hdiff : (ν : ℂ) * (2 * (ν : ℂ) + 2 * (twoJ : ℂ) + 1) = 0 := by
      linear_combination (smul_ket_inj heq) / 2
    have hpos : 2 * (ν : ℂ) + 2 * (twoJ : ℂ) + 1 ≠ 0 := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        Complex.ofReal_ne_zero.mpr (by linarith : (2 * ν + 2 * twoJ + 1 : ℝ) ≠ 0)
    simp [hnuC, hpos] at hdiff

/-- Non-vacuous Erratum 4 witnesses at `twoJ = 1` (`j = 1 / 2`) for `ν = -1 / 4` and `ν = 1`. -/
theorem erratum_hp_odd_witnesses :
    (Odd (1 : ℕ) ∧ (-1 / 2 : ℝ) < -1 / 4 ∧ (-1 / 4 : ℝ) < 0 ∧
      hpRadicand 1 (-1 / 4) 1 < 0 ∧
      (hpDefJp 1 (-1 / 4) * hpDefJm 1 (-1 / 4) -
        hpDefJm 1 (-1 / 4) * hpDefJp 1 (-1 / 4)) (fockKet 1) ≠
        ((2 : ℂ) • (hpDefJ0 1 * (1 + (2 * ((-1 / 4 : ℝ) : ℂ)) • hpDefR))) (fockKet 1)) ∧
    (Odd (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ hpDefJm 1 1 (fockKet 1) ≠ 0 ∧
      (hpDefJp 1 1 * hpDefJm 1 1 - hpDefJm 1 1 * hpDefJp 1 1) (fockKet 2) ≠
        ((2 : ℂ) • (hpDefJ0 1 * (1 + (2 * (1 : ℂ)) • hpDefR))) (fockKet 2)) :=
  ⟨⟨⟨0, rfl⟩, by norm_num, by norm_num,
      erratum_hp_odd_neg_radicand ⟨0, rfl⟩ (by norm_num),
      erratum_hp_odd_comm_false ⟨0, rfl⟩ (by norm_num) (by norm_num)⟩,
    ⟨⟨0, rfl⟩, by norm_num, erratum_hp_odd_pos_no_trunc ⟨0, rfl⟩ (by norm_num),
      erratum_hp_odd_comm_succ_false ⟨0, rfl⟩ (by norm_num)⟩⟩

/-- Sharp algebraic identity behind the Erratum 4 repair (`R₁ = (-1)^{2j} R₂`):
`[2j - n]_ν = (2j - n) + ν (1 - (-1)^{2j} (-1)^n)` for `n ≤ twoJ`. -/
theorem dunklGamma_sub_eq_pow (twoJ : ℕ) (ν : ℝ) {n : ℕ} (hn : n ≤ twoJ) :
    dunklGamma ν (twoJ - n) = ((twoJ : ℝ) - n) + ν * (1 - (-1 : ℝ) ^ twoJ * (-1 : ℝ) ^ n) := by
  rw [dunklGamma_eq_pow, Nat.cast_sub hn, neg_one_pow_sub_comm hn]

/-- Sharp repaired square-root operator `√([2j - N]_ν) = √((2j - N) + ν(1 - (-1)^{2j} R))`. -/
noncomputable def hpRepairedRadOp (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  fockDiag (fun n ↦ (Real.sqrt (dunklGamma ν (twoJ - n)) : ℂ))

/-- Definitional unfolding of `hpRepairedRadOp`. -/
theorem hpRepairedRadOp_def (twoJ : ℕ) (ν : ℝ) :
    hpRepairedRadOp twoJ ν = fockDiag (fun n ↦ (Real.sqrt (dunklGamma ν (twoJ - n)) : ℂ)) := by
  rfl

/-- Action of `hpRepairedRadOp twoJ ν` on `fockKet n`. -/
@[simp]
theorem hpRepairedRadOp_ket (twoJ : ℕ) (ν : ℝ) (n : ℕ) :
    hpRepairedRadOp twoJ ν (fockKet n) = (Real.sqrt (dunklGamma ν (twoJ - n)) : ℂ) • fockKet n :=
  fockDiag_ket _ n

/-- Sharp repaired deformed HP raising operator `J₊ = √([2j - N]_ν) a`. -/
noncomputable def hpRepairedJp (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  hpRepairedRadOp twoJ ν * fockA ν

/-- Definitional unfolding of `hpRepairedJp`. -/
theorem hpRepairedJp_def (twoJ : ℕ) (ν : ℝ) :
    hpRepairedJp twoJ ν = hpRepairedRadOp twoJ ν * fockA ν := by rfl

/-- Sharp repaired deformed HP lowering operator `J₋ = a† √([2j - N]_ν)`. -/
noncomputable def hpRepairedJm (twoJ : ℕ) (ν : ℝ) : Module.End ℂ Fock1 :=
  fockAd ν * hpRepairedRadOp twoJ ν

/-- Definitional unfolding of `hpRepairedJm`. -/
theorem hpRepairedJm_def (twoJ : ℕ) (ν : ℝ) :
    hpRepairedJm twoJ ν = fockAd ν * hpRepairedRadOp twoJ ν := by rfl

/-- Repaired HP `P` operator matching `spinP twoJ` on `hpTruncSubspace twoJ`. -/
noncomputable def hpRepairedP (twoJ : ℕ) : Module.End ℂ Fock1 :=
  fockDiag fun n ↦ ((twoJ - n : ℕ) : ℂ) * (-1 : ℂ) ^ n - (n : ℂ) * (-1 : ℂ) ^ (twoJ - n)

/-- Definitional unfolding of `hpRepairedP`. -/
theorem hpRepairedP_def (twoJ : ℕ) :
    hpRepairedP twoJ = fockDiag fun n ↦
      ((twoJ - n : ℕ) : ℂ) * (-1 : ℂ) ^ n - (n : ℂ) * (-1 : ℂ) ^ (twoJ - n) := by rfl

/-- Repaired HP `Q` operator matching `spinQ twoJ` on `hpTruncSubspace twoJ`. -/
noncomputable def hpRepairedQ (twoJ : ℕ) : Module.End ℂ Fock1 :=
  fockDiag fun n ↦ ((-1 : ℂ) ^ (twoJ - n) + (-1 : ℂ) ^ n) / 2

/-- Definitional unfolding of `hpRepairedQ`. -/
theorem hpRepairedQ_def (twoJ : ℕ) :
    hpRepairedQ twoJ = fockDiag fun n ↦ ((-1 : ℂ) ^ (twoJ - n) + (-1 : ℂ) ^ n) / 2 := by rfl

/-- Repaired HP `K` operator matching `spinK twoJ` on `hpTruncSubspace twoJ`. -/
noncomputable def hpRepairedK (twoJ : ℕ) : Module.End ℂ Fock1 :=
  fockDiag fun n ↦ ((-1 : ℂ) ^ n - (-1 : ℂ) ^ (twoJ - n)) / 2

/-- Definitional unfolding of `hpRepairedK`. -/
theorem hpRepairedK_def (twoJ : ℕ) :
    hpRepairedK twoJ = fockDiag fun n ↦ ((-1 : ℂ) ^ n - (-1 : ℂ) ^ (twoJ - n)) / 2 := by rfl

private theorem hpRepairedJp_hpIntertwines (twoJ : ℕ) (ν : ℝ) :
    HPIntertwines twoJ (spinJp twoJ ν) (hpRepairedJp twoJ ν) := by
  rw [hpRepairedJp_def, hpRepairedRadOp_def]
  refine hpIntertwines_diag_A fun k hk ↦ ?_
  rw [show twoJ - (k.val - 1) = twoJ - k.val + 1 by omega]

private theorem hpRepairedJm_hpIntertwines (twoJ : ℕ) (ν : ℝ) :
    HPIntertwines twoJ (spinJm twoJ ν) (hpRepairedJm twoJ ν) := by
  rw [hpRepairedJm_def, hpRepairedRadOp_def]
  exact hpIntertwines_Ad_diag (by simp) fun _ _ ↦ rfl

private theorem hpRepairedP_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinP twoJ) (hpRepairedP twoJ) := by
  rw [spinP_def]; exact hpIntertwines_diagonal fun k ↦ fockDiag_ket _ k.val

private theorem hpRepairedQ_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinQ twoJ) (hpRepairedQ twoJ) := by
  rw [spinQ_def]; exact hpIntertwines_diagonal fun k ↦ fockDiag_ket _ k.val

private theorem hpRepairedK_hpIntertwines (twoJ : ℕ) :
    HPIntertwines twoJ (spinK twoJ) (hpRepairedK twoJ) := by
  rw [spinK_def]; exact hpIntertwines_diagonal fun k ↦ fockDiag_ket _ k.val

/-- For `Even twoJ`, `-1 / 2 < ν`, and `n ≤ twoJ`, `hpRepairedJp` and `hpRepairedJm` agree with
`hpDefJp` and `hpDefJm` on `fockKet n`. -/
theorem hpRepaired_eq_hpDef_of_even {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) :
    hpRepairedJp twoJ ν (fockKet n) = hpDefJp twoJ ν (fockKet n) ∧
      hpRepairedJm twoJ ν (fockKet n) = hpDefJm twoJ ν (fockKet n) :=
  ⟨hpIntertwines_eq_on_trunc (hpRepairedJp_hpIntertwines twoJ ν) (hpDefJp_hpIntertwines h hν) rfl
      (fockKet_mem_hpTruncSubspace hn),
    hpIntertwines_eq_on_trunc (hpRepairedJm_hpIntertwines twoJ ν) (hpDefJm_hpIntertwines h hν) rfl
      (fockKet_mem_hpTruncSubspace hn)⟩

/-- `hpRepairedJm twoJ ν` annihilates `fockKet twoJ` for every `twoJ : ℕ` and `ν : ℝ`. -/
theorem hpRepairedJm_ket_top (twoJ : ℕ) (ν : ℝ) :
    hpRepairedJm twoJ ν (fockKet twoJ) = 0 := by
  rw [hpRepairedJm_def, mul_apply_eq_comp, hpRepairedRadOp_ket, Nat.sub_self, dunklGamma_zero,
    Real.sqrt_zero, Complex.ofReal_zero, zero_smul, map_zero]

/-- For every `twoJ : ℕ` and `ν : ℝ`, `hpSpinEquiv twoJ` intertwines `spinJp` with
`hpRepairedJp`. -/
theorem hpRepairedJp_intertwine (twoJ : ℕ) (ν : ℝ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJp twoJ ν *ᵥ v) = hpRepairedJp twoJ ν (hpSpinEquiv twoJ v) :=
  hpRepairedJp_hpIntertwines twoJ ν v

/-- For every `twoJ : ℕ` and `ν : ℝ`, `hpSpinEquiv twoJ` intertwines `spinJm` with
`hpRepairedJm`. -/
theorem hpRepairedJm_intertwine (twoJ : ℕ) (ν : ℝ) (v : Fin (twoJ + 1) → ℂ) :
    hpSpinEquiv twoJ (spinJm twoJ ν *ᵥ v) = hpRepairedJm twoJ ν (hpSpinEquiv twoJ v) :=
  hpRepairedJm_hpIntertwines twoJ ν v

/-- For ALL `twoJ : ℕ` and `ν : ℝ`, the repaired operators preserve the `(twoJ + 1)`-dimensional
truncated Fock subspace `span {fockKet n | n ≤ twoJ}`. -/
theorem hpRepaired_preserves_trunc (twoJ : ℕ) (ν : ℝ) (u : Fock1)
    (hu : ∀ n > twoJ, u n = 0) :
    (∀ n > twoJ, hpRepairedJp twoJ ν u n = 0) ∧
      (∀ n > twoJ, hpRepairedJm twoJ ν u n = 0) ∧
      (∀ n > twoJ, hpDefJ0 twoJ u n = 0) ∧
      (∀ n > twoJ, hpDefR u n = 0) :=
  ⟨hpIntertwines_preserves_trunc (hpRepairedJp_hpIntertwines twoJ ν) hu,
    hpIntertwines_preserves_trunc (hpRepairedJm_hpIntertwines twoJ ν) hu,
    hpIntertwines_preserves_trunc (hpDefJ0_hpIntertwines twoJ) hu,
    hpIntertwines_preserves_trunc (hpDefR_hpIntertwines twoJ) hu⟩

/-- Invariant-subspace proofs for the six repaired `sl_ν(2, R)` generators on
`hpTruncSubspace twoJ`. -/
theorem hpRepaired_mapsTo_trunc (twoJ : ℕ) (ν : ℝ) :
    (∀ u ∈ hpTruncSubspace twoJ, hpDefJ0 twoJ u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpRepairedJp twoJ ν u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpRepairedJm twoJ ν u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpRepairedP twoJ u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpRepairedQ twoJ u ∈ hpTruncSubspace twoJ) ∧
      (∀ u ∈ hpTruncSubspace twoJ, hpRepairedK twoJ u ∈ hpTruncSubspace twoJ) :=
  ⟨fun _ hu ↦ hpIntertwines_preserves_trunc (hpDefJ0_hpIntertwines twoJ) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpRepairedJp_hpIntertwines twoJ ν) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpRepairedJm_hpIntertwines twoJ ν) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpRepairedP_hpIntertwines twoJ) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpRepairedQ_hpIntertwines twoJ) hu,
    fun _ hu ↦ hpIntertwines_preserves_trunc (hpRepairedK_hpIntertwines twoJ) hu⟩

/-- Repaired HP commutators `[J₀, J₊] = J₊` and `[J₀, J₋] = -J₋` on vectors supported on
`0..twoJ` for all `twoJ`. -/
theorem hpRepaired_comm_J0_trunc (twoJ : ℕ) {ν : ℝ} (hν : -1 / 2 < ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpDefJ0 twoJ * hpRepairedJp twoJ ν - hpRepairedJp twoJ ν * hpDefJ0 twoJ) u =
        hpRepairedJp twoJ ν u ∧
      (hpDefJ0 twoJ * hpRepairedJm twoJ ν - hpRepairedJm twoJ ν * hpDefJ0 twoJ) u =
        -(hpRepairedJm twoJ ν u) :=
  ⟨hp_comm_J0_Jp_of_intertwines (hpDefJ0_hpIntertwines twoJ)
      (hpRepairedJp_hpIntertwines twoJ ν) (spin_isSlNu2 hν).comm_J0_Jp hu,
    hp_comm_J0_Jm_of_intertwines (hpDefJ0_hpIntertwines twoJ)
      (hpRepairedJm_hpIntertwines twoJ ν) (spin_isSlNu2 hν).comm_J0_Jm hu⟩

/-- Repaired even-`2j` commutator `[J₊, J₋] = 2 J₀ (1 + 2ν R)` on vectors supported on
`0..twoJ`. -/
theorem hpRepaired_even_comm_Jp_Jm_trunc {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpRepairedJp twoJ ν * hpRepairedJm twoJ ν -
        hpRepairedJm twoJ ν * hpRepairedJp twoJ ν) u =
      ((2 : ℂ) • (hpDefJ0 twoJ * (1 + (2 * (ν : ℂ)) • hpDefR))) u :=
  hp_even_comm_Jp_Jm_of_intertwines h hν (hpDefJ0_hpIntertwines twoJ)
    (hpRepairedJp_hpIntertwines twoJ ν) (hpRepairedJm_hpIntertwines twoJ ν)
    (hpDefR_hpIntertwines twoJ) hu

/-- Repaired odd-`2j` commutator `[J₊, J₋] = 2 J₀ + 2ν(2ν + 2j + 1) R` on vectors supported on
`0..twoJ`. -/
theorem hpRepaired_odd_comm_Jp_Jm_trunc {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {u : Fock1} (hu : ∀ n > twoJ, u n = 0) :
    (hpRepairedJp twoJ ν * hpRepairedJm twoJ ν -
        hpRepairedJm twoJ ν * hpRepairedJp twoJ ν) u =
      ((2 : ℂ) • hpDefJ0 twoJ + (2 * (ν : ℂ) * (2 * ν + twoJ + 1)) • hpDefR) u :=
  hpIntertwines_eq_on_trunc (hpIntertwines_sub (hpIntertwines_mul
    (hpRepairedJp_hpIntertwines twoJ ν) (hpRepairedJm_hpIntertwines twoJ ν))
    (hpIntertwines_mul (hpRepairedJm_hpIntertwines twoJ ν)
      (hpRepairedJp_hpIntertwines twoJ ν)))
    (hpIntertwines_add (hpIntertwines_smul 2 (hpDefJ0_hpIntertwines twoJ))
      (hpIntertwines_smul (2 * (ν : ℂ) * (2 * ν + twoJ + 1)) (hpDefR_hpIntertwines twoJ)))
    (spin_odd_comm_Jp_Jm h hν) hu

/-- Repaired odd-`2j` commutator `[J₊, J₋] |n⟩ = (2 J₀ + 2ν(2ν + 2j + 1) R) |n⟩` for
`n ≤ twoJ`. -/
theorem hpRepaired_odd_comm_Jp_Jm_ket {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν)
    {n : ℕ} (hn : n ≤ twoJ) :
    (hpRepairedJp twoJ ν * hpRepairedJm twoJ ν -
        hpRepairedJm twoJ ν * hpRepairedJp twoJ ν) (fockKet n) =
      ((2 : ℂ) • hpDefJ0 twoJ + (2 * (ν : ℂ) * (2 * ν + twoJ + 1)) • hpDefR) (fockKet n) :=
  hpRepaired_odd_comm_Jp_Jm_trunc h hν (fockKet_mem_hpTruncSubspace hn)

/-- The repaired Holstein-Primakoff realization restricted to `hpTruncSubspace twoJ` satisfies
`IsSlNu2` for every `twoJ : ℕ` (both even and odd) and every `ν > -1 / 2`. -/
theorem hpRepaired_isSlNu2 {twoJ : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) :
    let hM := hpRepaired_mapsTo_trunc twoJ ν
    IsSlNu2 (ν : ℂ)
      ((hpDefJ0 twoJ).restrict hM.1)
      ((hpRepairedJp twoJ ν).restrict hM.2.1)
      ((hpRepairedJm twoJ ν).restrict hM.2.2.1)
      ((hpRepairedP twoJ).restrict hM.2.2.2.1)
      ((hpRepairedQ twoJ).restrict hM.2.2.2.2.1)
      ((hpRepairedK twoJ).restrict hM.2.2.2.2.2) := by
  intro hM
  have hs := (spin_isSlNu2 (twoJ := twoJ) hν).map (hpTruncAlgEquiv twoJ).toAlgHom
  simpa only [AlgEquiv.coe_toAlgHom,
    hpTruncAlgEquiv_apply_eq_restrict (hpDefJ0_hpIntertwines twoJ) hM.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpRepairedJp_hpIntertwines twoJ ν) hM.2.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpRepairedJm_hpIntertwines twoJ ν) hM.2.2.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpRepairedP_hpIntertwines twoJ) hM.2.2.2.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpRepairedQ_hpIntertwines twoJ) hM.2.2.2.2.1,
    hpTruncAlgEquiv_apply_eq_restrict (hpRepairedK_hpIntertwines twoJ) hM.2.2.2.2.2] using hs

end Erratum4

end Papers.arxiv_2407_12157
