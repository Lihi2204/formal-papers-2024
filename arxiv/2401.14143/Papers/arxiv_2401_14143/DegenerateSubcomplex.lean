module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2401_14143.ChainComplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Degenerate Subcomplexes and Quotient Chain Complexes of Symmetric Racks and Quandles

This module proves boundary invariance of the degenerate generators `V_n`, `D_n^{SR}(X, ρ_X)`, and
`D_n^{SQ}(X, ρ_X)` and constructs the quotient chain complexes `C_n^{SR}(X, ρ_X)` and
`C_n^{SQ}(X, ρ_X)`, following Section 6 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`).

## Main declarations

* `SymRack.boundary_mem_degen_of_mem_V`, `SymRack.boundary_degen_le`: boundary invariance of `V_n`
  and `D_n^{SR}` for all `n : ℕ`.
* `SymRack.quandleDegenW`, `SymRack.quandleDegenSubmodule`,
  `SymRack.quandleDegenSubmodule_one_le_ker_iff`, `SymRack.quandleDegenSubmodule_two_le_ker_iff`,
  `SymRack.boundary_quandleDegen_le`: symmetric quandle degenerate generators `W_n`, submodule
  `D_n^{SQ}`, low-degree kernel characterizations, and boundary invariance for all `n : ℕ`.
* `SymRackChain`, `SymRackDegen`, `SymRackQuotChain`, `SymRackQuotChain.d`,
  `SymRackQuotChain.d_comp_d`, `SymRackQuotChain.lift`: specialized symmetric rack quotient chain
  complex over `SymRackAlgebra X`.
* `SymQuandleChain`, `SymQuandleDegen`, `SymQuandleQuotChain`, `SymQuandleQuotChain.d`,
  `SymQuandleQuotChain.d_comp_d`, `SymQuandleQuotChain.lift`,
  `SymQuandleQuotChain.exists_nonInvolutory_d_ne_zero`: specialized symmetric quandle quotient chain
  complex over `SymQuandleAlgebra X` and intended-domain non-vacuity witness on
  `Quandle.Conj (Equiv.Perm (Fin 3))`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6, Lemma `\label{partII}` (`lines 868–987`): `SymRack.boundary_mem_degen_of_mem_V`.
  - Section 6, Proposition `\label{submoduleI}` (`lines 989–996`): `SymRack.boundary_degen_le`,
    `SymRackQuotChain`, `SymRackQuotChain.d`, `SymRackQuotChain.d_comp_d`.
  - Section 6, Proposition `\label{submoduleII}` (`lines 1009–1058`): `SymRack.quandleDegenW`,
    `SymRack.quandleDegenSubmodule`, `SymRack.boundary_quandleDegen_le`,
    `SymQuandleQuotChain`, `SymQuandleQuotChain.d`, `SymQuandleQuotChain.d_comp_d`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w

namespace SymRack

/-! ### `V_n` Degenerate Invariance and `D_n^{SR}` Subcomplex -/

section RackSubcomplex

variable {R : Type v} [Ring R] {X : Type u} [SymmetricRack X]

private theorem fin_one_eq_succ_zero (n : ℕ) : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := by
  ext; simp

private theorem fin_castSucc_succ_eq {n : ℕ} (j : Fin (n + 1)) :
    j.castSucc.succ = j.succ.castSucc := rfl

private theorem fin_lt_exists_castSucc_succ {n : ℕ} {a b : Fin (n + 2)} (h : a < b) :
    ∃ a' b' : Fin (n + 1), a = a'.castSucc ∧ b = b'.succ ∧ a' ≤ b' := by
  obtain ⟨a', ha⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le h (Fin.le_last b)))
  obtain ⟨b', hb⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) h))
  refine ⟨a', b', ha.symm, hb.symm, ?_⟩
  subst ha hb; rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h; exact Nat.le_of_lt_succ h

private theorem zsmul_neg_one_pow_succ {M : Type*} [AddCommGroup M] (k : ℕ) (v : M) :
    ((-1 : ℤ) ^ (k + 1)) • v = -(((-1 : ℤ) ^ k) • v) := by
  rw [pow_succ, mul_neg_one, neg_smul]

private theorem vGen_term_lt_mem (hR : SymRackAlgebra X →+* R) {m : ℕ}
    {j i : Fin (m + 1)} (hji : j ≤ i) (x : Fin (m + 3) → X) :
    (phiCoeff hR x i.succ • (phiCoeff hR (flipFace i.succ x) j.castSucc •
          Finsupp.single (omitFace j.castSucc.succ (flipFace i.succ x)) (1 : R) -
        Finsupp.single (actFace j.castSucc (flipFace i.succ x)) (1 : R))) +
      (phiCoeff hR x j.castSucc • Finsupp.single (omitFace j.castSucc.succ x) (1 : R) -
        Finsupp.single (actFace j.castSucc x) (1 : R)) ∈ rackDegenSubmodule hR (m + 2) := by
  have hji' : j.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hji
  have hof : omitFace j.castSucc.succ (flipFace i.succ x) =
      flipFace i (omitFace j.castSucc.succ x) := omitFace_flipFace_le_succ hji' x
  have h1A : phiCoeff hR x i.succ * phiCoeff hR (flipFace i.succ x) j.castSucc =
      phiCoeff hR x j.castSucc * phiCoeff hR (omitFace j.castSucc.succ x) i := by
    have hphi_eq : phiCoeff hR (flipFace i.succ x) j.castSucc =
        phiCoeff hR (omitFace i.succ.succ x) j := by
      rw [phiCoeff_def, phiCoeff_def, hof, bracket_flipFace, fin_castSucc_succ_eq j,
        bracketFrom_flipFace_le hji' x, ← omitFace_omitFace_le hji' x]
    rw [hphi_eq]; exact phiCoeff_mul_phiCoeff_comm hR hji x
  have h1D : phiCoeff hR x i.succ = phiCoeff hR (actFace j.castSucc x) i := by
    rw [phiCoeff_def, phiCoeff_def, ← actFace_omitFace_le hji x, bracket_actFace,
      bracketFrom_actFace_lt (Fin.lt_def.mpr (Nat.lt_succ_of_le hji))]
  have heq :
      (phiCoeff hR x i.succ • (phiCoeff hR (flipFace i.succ x) j.castSucc •
            Finsupp.single (omitFace j.castSucc.succ (flipFace i.succ x)) (1 : R) -
          Finsupp.single (actFace j.castSucc (flipFace i.succ x)) (1 : R))) +
        (phiCoeff hR x j.castSucc • Finsupp.single (omitFace j.castSucc.succ x) (1 : R) -
          Finsupp.single (actFace j.castSucc x) (1 : R)) =
      phiCoeff hR x j.castSucc • vGen hR i (omitFace j.castSucc.succ x) -
        vGen hR i (actFace j.castSucc x) := by
    simp only [vGen_def, smul_sub, smul_add, smul_smul]
    rw [h1A, hof, actFace_flipFace_le hji x, ← h1D]; abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vGen_mem_degen hR _ _)) (vGen_mem_degen hR _ _)

private theorem vGen_term_gt_mem (hR : SymRackAlgebra X →+* R) {m : ℕ}
    {i j : Fin (m + 1)} (hij : i ≤ j) (x : Fin (m + 3) → X) :
    (phiCoeff hR x i.castSucc • (phiCoeff hR (flipFace i.castSucc x) j.succ •
          Finsupp.single (omitFace j.succ.succ (flipFace i.castSucc x)) (1 : R) -
        Finsupp.single (actFace j.succ (flipFace i.castSucc x)) (1 : R))) +
      (phiCoeff hR x j.succ • Finsupp.single (omitFace j.succ.succ x) (1 : R) -
        Finsupp.single (actFace j.succ x) (1 : R)) ∈ rackDegenSubmodule hR (m + 2) := by
  have hij' : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hij
  have hlt : i.castSucc.succ < j.succ.succ := by
    rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_castSucc]; have : i.val ≤ j.val := hij; omega
  have h1C : phiCoeff hR x i.castSucc * phiCoeff hR (flipFace i.castSucc x) j.succ =
      phiCoeff hR x j.succ * phiCoeff hR (omitFace j.succ.succ x) i := by
    have hphi_eq : phiCoeff hR (flipFace i.castSucc x) j.succ =
        phiCoeff hR (omitFace i.castSucc.succ x) j := by
      rw [phiCoeff_def, phiCoeff_def, omitFace_flipFace_gt hij x, bracket_flipFace,
        bracketFrom_flipFace_gt i.castSucc x hlt, fin_castSucc_succ_eq i,
        omitFace_omitFace_le hij' x,
        bracketFrom_omitFace_le (Fin.castSucc_le_castSucc_iff.mpr hij') x]
    rw [hphi_eq]; exact (phiCoeff_mul_phiCoeff_comm hR hij x).symm
  have h1F : phiCoeff hR x i.castSucc = phiCoeff hR (actFace j.succ x) i := by
    rw [phiCoeff_def, phiCoeff_def, omitFace_actFace_le hij x, bracket_actFace,
      bracketFrom_actFace_ge hij', fin_castSucc_succ_eq]
  have heq :
      (phiCoeff hR x i.castSucc • (phiCoeff hR (flipFace i.castSucc x) j.succ •
            Finsupp.single (omitFace j.succ.succ (flipFace i.castSucc x)) (1 : R) -
          Finsupp.single (actFace j.succ (flipFace i.castSucc x)) (1 : R))) +
        (phiCoeff hR x j.succ • Finsupp.single (omitFace j.succ.succ x) (1 : R) -
          Finsupp.single (actFace j.succ x) (1 : R)) =
      phiCoeff hR x j.succ • vGen hR i (omitFace j.succ.succ x) - vGen hR i (actFace j.succ x) := by
    simp only [vGen_def, smul_sub, smul_add, smul_smul]
    rw [h1C, omitFace_flipFace_gt hij x, actFace_flipFace_gt hij x, ← h1F]; abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vGen_mem_degen hR _ _)) (vGen_mem_degen hR _ _)

private theorem vGen_tail_zero_mem (hR : SymRackAlgebra X →+* R) {m : ℕ}
    (x : Fin (m + 2) → X) :
    phiCoeff hR x 0 • (psiCoeff hR (flipFace 0 x) •
        Finsupp.single (omitFace 0 (flipFace 0 x)) (1 : R)) +
      psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R) ∈ rackDegenSubmodule hR (m + 1) := by
  set a := bracket x
  set b := bracketFrom x (0 : Fin (m + 1)).succ
  have hba : SymmetricRack.symm b ◃ a = bracket (omitFace (0 : Fin (m + 1)).succ x) := by
    rw [SymmetricRack.symm_act_eq_invAct, show a = b ◃ bracket (omitFace (0 : Fin (m + 1)).succ x)
      from (bracketFrom_act_bracket_omitFace 0 x).symm, Rack.invAct_act_eq]
  have ha9 := congrArg hR (SymRackAlgebra.phi_symm_act_mul_psi_symm_mul_eta a b)
  simp only [hba, map_mul, map_neg] at ha9
  have hpsi : psiCoeff hR x =
      -(phiCoeff hR x 0 * hR (SymRackAlgebra.psi a (SymmetricRack.symm b)) *
        hR (SymRackAlgebra.eta b)) := by rw [psiCoeff_def, phiCoeff_def, ha9, neg_neg]
  have hpsif : psiCoeff hR (flipFace 0 x) = hR (SymRackAlgebra.psi a (SymmetricRack.symm b)) := by
    rw [psiCoeff_def, omitFace_flipFace_self 0 x, bracket_actFace, bracketFrom_flipFace_self]
  have heq :
      phiCoeff hR x 0 • (psiCoeff hR (flipFace 0 x) •
          Finsupp.single (omitFace 0 (flipFace 0 x)) (1 : R)) +
        psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R) =
      (-(phiCoeff hR x 0 * hR (SymRackAlgebra.psi a (SymmetricRack.symm b)))) •
        uGen hR (omitFace 0 x) := by
    rw [hpsif, omitFace_zero_flipFace_zero x, hpsi]
    simp only [uGen_def, smul_sub, smul_smul, neg_mul, neg_smul, bracket_omitFace_zero, b, a]; abel
  rw [heq]; exact Submodule.smul_mem _ _ (uGen_mem_degen hR _)

private theorem vGen_tail_succ_mem (hR : SymRackAlgebra X →+* R) {m : ℕ}
    (i : Fin (m + 1)) (x : Fin (m + 3) → X) :
    phiCoeff hR x i.succ • (psiCoeff hR (flipFace i.succ x) •
        Finsupp.single (omitFace 0 (flipFace i.succ x)) (1 : R)) +
      psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R) ∈ rackDegenSubmodule hR (m + 2) := by
  have h0i : (0 : Fin (m + 1)).succ ≤ i.succ := Fin.succ_le_succ_iff.mpr (Fin.zero_le i)
  have h1G : phiCoeff hR x i.succ * psiCoeff hR (flipFace i.succ x) =
      psiCoeff hR x * phiCoeff hR (omitFace 0 x) i := by
    have hpsi_eq : psiCoeff hR (flipFace i.succ x) = psiCoeff hR (omitFace i.succ.succ x) := by
      have h0c : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc := rfl
      rw [psiCoeff_def, psiCoeff_def, h0c, omitFace_flipFace_le_succ h0i x, bracket_flipFace,
        bracketFrom_flipFace_le h0i x, ← omitFace_omitFace_le h0i x]
    rw [hpsi_eq]; exact phiCoeff_mul_psiCoeff_comm hR i x
  have hof0 : omitFace (0 : Fin (m + 3)) (flipFace i.succ x) = flipFace i (omitFace 0 x) :=
    omitFace_flipFace_le (j := 0) (i := i) (Nat.zero_le i.val) x
  have heq :
      phiCoeff hR x i.succ • (psiCoeff hR (flipFace i.succ x) •
          Finsupp.single (omitFace 0 (flipFace i.succ x)) (1 : R)) +
        psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R) =
      psiCoeff hR x • vGen hR i (omitFace 0 x) := by
    simp only [vGen_def, smul_add, smul_smul]; rw [h1G, hof0]
  rw [heq]; exact Submodule.smul_mem _ _ (vGen_mem_degen hR _ _)

/-- Boundary invariance on `V_n`: for every `n ≥ 2` and `v ∈ rackDegenV hR n`,
`∂_n v ∈ rackDegenSubmodule hR (n - 1)`. -/
theorem boundary_mem_degen_of_mem_V (hR : SymRackAlgebra X →+* R) (p : X) {n : ℕ}
    (hn : 2 ≤ n) {v : FreeRackChain R X n} (hv : v ∈ rackDegenV hR n) :
    boundary hR p n v ∈ rackDegenSubmodule hR (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, x, rfl⟩ := hv
  change boundary hR p (m + 2) (vGen hR i x) ∈ rackDegenSubmodule hR (m + 1)
  rw [vGen_def, map_add, map_smul, boundary_succ_succ_single, boundary_succ_succ_single,
    boundarySuccSuccBasis_def, boundarySuccSuccBasis_def, smul_add, Finset.smul_sum]
  simp only [smul_comm (phiCoeff hR x i), add_add_add_comm (a := ∑ j : Fin (m + 1), _),
    ← Finset.sum_add_distrib, ← smul_add]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_of_tower_mem _ _ ?_)
    (Submodule.smul_of_tower_mem _ _ ?_)
  · rcases lt_trichotomy j i with hlt | rfl | hgt
    · cases m with
      | zero => exact absurd hlt (by fin_cases j; fin_cases i; simp)
      | succ m' =>
        obtain ⟨j', i', rfl, rfl, hji⟩ := fin_lt_exists_castSucc_succ hlt
        exact vGen_term_lt_mem hR hji x
    · have hinv : phiCoeff hR x j * phiCoeff hR (flipFace j x) j = 1 := by
        rw [phiCoeff_def, phiCoeff_def, omitFace_flipFace_self, bracket_actFace,
          bracketFrom_flipFace_self, ← map_mul, ← bracketFrom_act_bracket_omitFace j x,
          SymRackAlgebra.phi_mul_phi_act_symm, map_one]
      have hzero :
          phiCoeff hR x j • (phiCoeff hR (flipFace j x) j •
              Finsupp.single (omitFace j.succ (flipFace j x)) (1 : R) -
            Finsupp.single (actFace j (flipFace j x)) (1 : R)) +
          (phiCoeff hR x j • Finsupp.single (omitFace j.succ x) (1 : R) -
            Finsupp.single (actFace j x) (1 : R)) = 0 := by
        rw [smul_sub, smul_smul, hinv, one_smul, omitFace_flipFace_self, actFace_flipFace_self]
        abel
      rw [hzero]; exact Submodule.zero_mem _
    · cases m with
      | zero => exact absurd hgt (by fin_cases j; fin_cases i; simp)
      | succ m' =>
        obtain ⟨i', j', rfl, rfl, hij⟩ := fin_lt_exists_castSucc_succ hgt
        exact vGen_term_gt_mem hR hij x
  · cases m with
    | zero => obtain rfl : i = 0 := Fin.eq_zero i; exact vGen_tail_zero_mem hR x
    | succ m' =>
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact vGen_tail_zero_mem (m := m' + 1) hR x
      · exact vGen_tail_succ_mem (m := m') hR i' x

/-- The symmetric rack degenerate submodules `D_n^{SR}` form a subcomplex:
`∂_n(D_n^{SR}) ≤ D_{n-1}^{SR}` for all `n : ℕ`. -/
theorem boundary_degen_le (hR : SymRackAlgebra X →+* R) (p : X) (n : ℕ) :
    Submodule.map (boundary hR p n) (rackDegenSubmodule hR n) ≤ rackDegenSubmodule hR (n - 1) := by
  rw [rackDegenSubmodule_def, Submodule.map_span_le]
  intro c hc
  match n with
  | 0 => simp at hc
  | 1 =>
    rcases hc with ⟨x, rfl⟩ | hv
    · change boundary hR p 1 (uGen hR x) ∈ rackDegenSubmodule hR 0
      rw [rackDegenSubmodule_zero, Submodule.mem_bot, uGen_def, map_sub, map_smul,
        boundary_one_single, boundary_one_single, bracket_zero, symmHead_zero, smul_smul,
        ← sub_smul]
      have ha6 := congrArg hR (SymRackAlgebra.psi_symm (p ◃⁻¹ x 0) p)
      rw [Rack.act_invAct_eq, SymmetricRack.symm_invAct, map_mul] at ha6
      have h6 : hR (SymRackAlgebra.eta (x 0)) * (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 0) p)) -
          (-hR (SymRackAlgebra.psi (p ◃⁻¹ SymmetricRack.symm (x 0)) p)) = 0 := by
        rw [ha6, mul_neg, sub_neg_eq_add, neg_add_cancel]
      rw [h6, zero_smul]
    · exact False.elim hv
  | m + 2 =>
    rcases hc with hu | hv
    · exact boundary_mem_degen_of_mem_U hR p (Nat.le_add_left 2 m) hu
    · exact boundary_mem_degen_of_mem_V hR p (Nat.le_add_left 2 m) hv

end RackSubcomplex

/-! ### Symmetric Quandle Degenerate Subcomplex `D_n^{SQ}` -/

/-- Generating set `W_n` of consecutive-duplicate basis tuples over `X`. -/
def quandleDegenW (R : Type v) [Ring R] (X : Type u) : (n : ℕ) → Set (FreeRackChain R X n)
  | 0 => ∅
  | 1 => ∅
  | n + 2 =>
      { c | ∃ (x : Fin (n + 2) → X) (i : Fin (n + 1)),
        x i.castSucc = x i.succ ∧ c = Finsupp.single x (1 : R) }

section QuandleSubcomplex

variable {R : Type v} [Ring R] {X : Type u} [SymmetricQuandle X]

/-- Symmetric quandle degenerate submodule `D_n^{SQ}(X, ρ_X)` generated by `U_n ∪ V_n ∪ W_n`
over `R` for a ring homomorphism `hQ : SymQuandleAlgebra X →+* R`. -/
noncomputable def quandleDegenSubmodule (hQ : SymQuandleAlgebra X →+* R) (n : ℕ) :
    Submodule R (FreeRackChain R X n) :=
  let hR := hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
  Submodule.span R (rackDegenU hR n ∪ rackDegenV hR n ∪ quandleDegenW R X n)

@[simp] theorem quandleDegenSubmodule_zero (hQ : SymQuandleAlgebra X →+* R) :
    quandleDegenSubmodule hQ 0 = ⊥ := by
  simp [quandleDegenSubmodule, quandleDegenW]

/-- `D_n^{SR} ≤ D_n^{SQ}` for every `n : ℕ`. -/
theorem rackDegenSubmodule_le_quandleDegenSubmodule (hQ : SymQuandleAlgebra X →+* R) (n : ℕ) :
    rackDegenSubmodule (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) n ≤
      quandleDegenSubmodule hQ n := Submodule.span_mono Set.subset_union_left

/-- Every consecutive-duplicate basis element lies in `quandleDegenSubmodule hQ (n + 2)`. -/
theorem single_mem_quandleDegen_of_eq (hQ : SymQuandleAlgebra X →+* R) {n : ℕ}
    {x : Fin (n + 2) → X} {i : Fin (n + 1)} (h : x i.castSucc = x i.succ) :
    Finsupp.single x (1 : R) ∈ quandleDegenSubmodule hQ (n + 2) :=
  Submodule.subset_span (Or.inr ⟨x, i, h, rfl⟩)

/-- Characterization of linear maps vanishing on `quandleDegenSubmodule hQ 1`. -/
theorem quandleDegenSubmodule_one_le_ker_iff {M : Type w} [AddCommGroup M] [Module R M]
    (hQ : SymQuandleAlgebra X →+* R) (f : FreeRackChain R X 1 →ₗ[R] M) :
    quandleDegenSubmodule hQ 1 ≤ LinearMap.ker f ↔
      ∀ x : X, hQ (SymQuandleAlgebra.eta x) • f (Finsupp.single ![x] 1) =
        f (Finsupp.single ![SymmetricRack.symm x] 1) := by
  have heq : quandleDegenSubmodule hQ 1 =
      rackDegenSubmodule (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) 1 := by
    simp [quandleDegenSubmodule, rackDegenSubmodule_def, quandleDegenW]
  rw [heq, rackDegenSubmodule_one_le_ker_iff]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    SymRackAlgebra.toSymQuandleAlgebra_eta]

/-- Explicit characterization of linear maps vanishing on `quandleDegenSubmodule hQ 2`. -/
theorem quandleDegenSubmodule_two_le_ker_iff {M : Type w} [AddCommGroup M] [Module R M]
    (hQ : SymQuandleAlgebra X →+* R) (f : FreeRackChain R X 2 →ₗ[R] M) :
    quandleDegenSubmodule hQ 2 ≤ LinearMap.ker f ↔
      (∀ x y : X, hQ (SymQuandleAlgebra.eta (y ◃ x)) • f (Finsupp.single ![x, y] 1) =
        f (Finsupp.single ![SymmetricRack.symm x, y] 1)) ∧
      (∀ x y : X, hQ (SymQuandleAlgebra.phi x y) •
        f (Finsupp.single ![y ◃ x, SymmetricRack.symm y] 1) +
        f (Finsupp.single ![x, y] 1) = 0) ∧
      (∀ x : X, f (Finsupp.single ![x, x] 1) = 0) := by
  set hR := hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
  have hsplit : quandleDegenSubmodule hQ 2 ≤ LinearMap.ker f ↔
      rackDegenSubmodule hR 2 ≤ LinearMap.ker f ∧ ∀ c ∈ quandleDegenW R X 2, f c = 0 := by
    rw [quandleDegenSubmodule, Submodule.span_le, Set.union_subset_iff,
      rackDegenSubmodule_def, Submodule.span_le]; rfl
  rw [hsplit, rackDegenSubmodule_two_le_ker_iff]
  simp only [hR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    SymRackAlgebra.toSymQuandleAlgebra_eta, SymRackAlgebra.toSymQuandleAlgebra_phi, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ h _ ⟨![x, x], 0, rfl, rfl⟩, ?_⟩
  rintro h c ⟨z, i, hz, rfl⟩
  obtain rfl : i = 0 := Fin.eq_zero i
  have hz' : z = ![z 0, z 0] := by
    funext k; fin_cases k
    · rfl
    · exact hz.symm
  rw [hz']; exact h (z 0)

private theorem boundary_mem_quandleDegen_of_head_eq (hQ : SymQuandleAlgebra X →+* R) (p : X)
    {m : ℕ} {x : Fin (m + 2) → X} (h01 : x 0 = x (0 : Fin (m + 1)).succ) :
    boundary (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) p (m + 2)
      (Finsupp.single x (1 : R)) ∈ quandleDegenSubmodule hQ (m + 1) := by
  set hR := hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
  rw [boundary_succ_succ_single, boundarySuccSuccBasis_def, Fin.sum_univ_succ]
  have ho01 : omitFace (0 : Fin (m + 2)) x = omitFace (0 : Fin (m + 1)).succ x :=
    omitFace_castSucc_eq_omitFace_succ 0 h01
  have ha0 : actFace (0 : Fin (m + 1)) x = omitFace (0 : Fin (m + 1)).succ x := by
    rw [← fin_one_eq_succ_zero m] at h01 ⊢; exact actFace_zero_eq_omitFace_one h01
  have hbr : bracket (omitFace (0 : Fin (m + 1)).succ x) =
      bracketFrom x (0 : Fin (m + 1)).succ := by
    rw [← ho01, bracket_omitFace_zero]
  have hcancel :
      ((-1 : ℤ) ^ ((0 : Fin (m + 1)).val + m)) •
        (phiCoeff hR x 0 • Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) -
          Finsupp.single (actFace 0 x) (1 : R)) +
      ((-1 : ℤ) ^ m) • (psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R)) = 0 := by
    simp only [Fin.val_zero, zero_add]; rw [← smul_add, ho01, ha0]
    have ha10 : phiCoeff hR x 0 + psiCoeff hR x = 1 := by
      rw [phiCoeff_def, psiCoeff_def, hbr]
      simp only [hR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        SymRackAlgebra.toSymQuandleAlgebra_phi, SymRackAlgebra.toSymQuandleAlgebra_psi,
        ← map_add, SymQuandleAlgebra.phi_add_psi_diag, map_one]
    have h0 : phiCoeff hR x 0 • Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) -
        Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) +
        psiCoeff hR x • Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) = 0 := by
      calc _ = (phiCoeff hR x 0 + psiCoeff hR x) •
                Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) -
              Finsupp.single (omitFace (0 : Fin (m + 1)).succ x) (1 : R) := by rw [add_smul]; abel
        _ = 0 := by rw [ha10, one_smul, sub_self]
    rw [h0, smul_zero]
  rw [add_right_comm, hcancel, zero_add]
  cases m with
  | zero => simp
  | succ m' =>
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_of_tower_mem _ _ ?_
    have h1 : (0 : Fin (m' + 1)).castSucc.castSucc < k.succ.succ := by rw [Fin.lt_def]; simp
    have h2 : (0 : Fin (m' + 1)).succ.castSucc < k.succ.succ := by rw [Fin.lt_def]; simp
    have ho_eq : omitFace k.succ.succ x (0 : Fin (m' + 1)).castSucc =
        omitFace k.succ.succ x (0 : Fin (m' + 1)).succ := by
      simp only [omitFace_apply, Fin.succAbove, h1, h2, ↓reduceIte]; exact h01
    have ha_eq : actFace k.succ x (0 : Fin (m' + 1)).castSucc =
        actFace k.succ x (0 : Fin (m' + 1)).succ := by
      simp only [actFace_apply, h1, h2, ↓reduceIte]; exact congrArg (x k.succ.succ ◃ ·) h01
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (single_mem_quandleDegen_of_eq hQ ho_eq))
      (single_mem_quandleDegen_of_eq hQ ha_eq)

private theorem boundary_mem_quandleDegen_of_succ_eq (hQ : SymQuandleAlgebra X →+* R) (p : X)
    {m : ℕ} {x : Fin (m + 3) → X} {i : Fin (m + 1)} (hi : x i.succ.castSucc = x i.succ.succ) :
    boundary (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) p (m + 3)
      (Finsupp.single x (1 : R)) ∈ quandleDegenSubmodule hQ (m + 2) := by
  set hR := hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
  rw [boundary_succ_succ_single, boundarySuccSuccBasis_def]
  let term (j : Fin (m + 2)) : FreeRackChain R X (m + 2) :=
    ((-1 : ℤ) ^ (j.val + (m + 1))) •
      (phiCoeff hR x j • Finsupp.single (omitFace j.succ x) (1 : R) -
        Finsupp.single (actFace j x) (1 : R))
  have htail : ((-1 : ℤ) ^ (m + 1)) • (psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R)) ∈
      quandleDegenSubmodule hQ (m + 2) := by
    refine Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ ?_)
    refine single_mem_quandleDegen_of_eq hQ (i := i) ?_
    simpa only [omitFace_apply, Fin.succAbove_zero, fin_castSucc_succ_eq] using hi
  have hcancel : term i.castSucc + term i.succ = 0 := by
    dsimp only [term]
    rw [phiCoeff_def, phiCoeff_def, fin_castSucc_succ_eq i,
      omitFace_castSucc_eq_omitFace_succ i.succ hi,
      bracketFrom_castSucc_eq_succ i.succ hi, actFace_castSucc_eq_actFace_succ i hi,
      Fin.val_castSucc, Fin.val_succ, show i.val + 1 + (m + 1) = (i.val + (m + 1)) + 1 by omega,
      zsmul_neg_one_pow_succ, add_neg_cancel]
  have hsum : ∑ j : Fin (m + 2), term j =
      ∑ j ∈ Finset.univ \ {i.castSucc, i.succ}, term j := by
    have hpart := (Finset.sum_sdiff (s₁ := ({i.castSucc, i.succ} : Finset (Fin (m + 2))))
      (s₂ := Finset.univ) (Finset.subset_univ _) (f := term)).symm
    rw [Finset.sum_pair (ne_of_lt Fin.castSucc_lt_succ), hcancel, add_zero] at hpart
    exact hpart
  refine Submodule.add_mem _ ?_ htail
  change ∑ j : Fin (m + 2), term j ∈ quandleDegenSubmodule hQ (m + 2)
  rw [hsum]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_of_tower_mem _ _ ?_
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
  have hj1 : j ≠ i.castSucc := fun h ↦ hj.2 (Or.inl h)
  have hj2 : j ≠ i.succ := fun h ↦ hj.2 (Or.inr h)
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · have hlt_val : j.val < i.val := hlt
    have h1 : ¬ i.castSucc.castSucc < j.succ := by rw [Fin.lt_def]; simp; omega
    have h2 : ¬ i.succ.castSucc < j.succ := by rw [Fin.lt_def]; simp; omega
    have ho_eq : omitFace j.succ x i.castSucc = omitFace j.succ x i.succ := by
      simp only [omitFace_apply, Fin.succAbove, h1, h2, ↓reduceIte]; exact hi
    have ha_eq : actFace j x i.castSucc = actFace j x i.succ := by
      simp only [actFace_apply, h1, h2, ↓reduceIte]; exact hi
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (single_mem_quandleDegen_of_eq hQ ho_eq))
      (single_mem_quandleDegen_of_eq hQ ha_eq)
  · have hgt_val : i.val + 1 < j.val := by
      have h1 : i.val < j.val := hgt
      have h2 : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
      omega
    let i1 : Fin (m + 1) := ⟨i.val + 1, by omega⟩
    have h1 : i1.castSucc.castSucc < j.succ := by rw [Fin.lt_def]; simp [i1]; omega
    have h2 : i1.succ.castSucc < j.succ := by rw [Fin.lt_def]; simp [i1]; omega
    have he1 : i1.castSucc.castSucc = i.succ.castSucc := by ext; simp [i1]
    have he2 : i1.succ.castSucc = i.succ.succ := by ext; simp [i1]
    have ho_eq : omitFace j.succ x i1.castSucc = omitFace j.succ x i1.succ := by
      simp only [omitFace_apply, Fin.succAbove, h1, h2, ↓reduceIte]; rw [he1, he2]; exact hi
    have ha_eq : actFace j x i1.castSucc = actFace j x i1.succ := by
      simp only [actFace_apply, h1, h2, ↓reduceIte]; rw [he1, he2]
      exact congrArg (x j.succ ◃ ·) hi
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (single_mem_quandleDegen_of_eq hQ ho_eq))
      (single_mem_quandleDegen_of_eq hQ ha_eq)

/-- The symmetric quandle degenerate submodules `D_n^{SQ}` form a subcomplex:
`∂_n(D_n^{SQ}) ≤ D_{n-1}^{SQ}` for all `n : ℕ`. -/
theorem boundary_quandleDegen_le (hQ : SymQuandleAlgebra X →+* R) (p : X) (n : ℕ) :
    Submodule.map
      (boundary (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) p n)
      (quandleDegenSubmodule hQ n) ≤ quandleDegenSubmodule hQ (n - 1) := by
  set hR := hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
  rw [quandleDegenSubmodule, Submodule.map_span_le]
  rintro c (huv | hw)
  · have hmem : boundary hR p n c ∈ Submodule.map (boundary hR p n) (rackDegenSubmodule hR n) :=
      Submodule.mem_map_of_mem (Submodule.subset_span huv)
    exact rackDegenSubmodule_le_quandleDegenSubmodule hQ (n - 1) (boundary_degen_le hR p n hmem)
  · match n with
    | 0 => exact False.elim hw
    | 1 => exact False.elim hw
    | m + 2 =>
      obtain ⟨x, i, hi, rfl⟩ := hw
      cases m with
      | zero =>
        obtain rfl : i = 0 := Fin.eq_zero i; exact boundary_mem_quandleDegen_of_head_eq hQ p hi
      | succ m' =>
        refine Fin.cases (motive := fun i ↦ x i.castSucc = x i.succ →
            boundary hR p (m' + 3) (Finsupp.single x 1) ∈ quandleDegenSubmodule hQ (m' + 2))
          (fun h0 ↦ boundary_mem_quandleDegen_of_head_eq hQ p h0)
          (fun i' hi' ↦ boundary_mem_quandleDegen_of_succ_eq hQ p hi') i hi

end QuandleSubcomplex

end SymRack

/-! ### Specialized Quotient Chain Complexes `C_n^{SR}` and `C_n^{SQ}` -/

section QuotChains

/-- Free chain module `C_n(X, ρ_X)` over the symmetric rack algebra `SymRackAlgebra X`. -/
abbrev SymRackChain (X : Type u) [SymmetricRack X] (n : ℕ) : Type u :=
  SymRack.FreeRackChain (SymRackAlgebra X) X n

/-- Degenerate submodule `D_n^{SR}(X, ρ_X)` of `SymRackChain X n`. -/
noncomputable abbrev SymRackDegen (X : Type u) [SymmetricRack X] (n : ℕ) :
    Submodule (SymRackAlgebra X) (SymRackChain X n) :=
  SymRack.rackDegenSubmodule (RingHom.id (SymRackAlgebra X)) n

/-- Quotient chain module `C_n^{SR}(X, ρ_X) = C_n(X, ρ_X) / D_n^{SR}(X, ρ_X)` for a symmetric
rack `X`. -/
abbrev SymRackQuotChain (X : Type u) [SymmetricRack X] (n : ℕ) : Type u :=
  SymRackChain X n ⧸ SymRackDegen X n

namespace SymRackQuotChain

variable {X : Type u} [SymmetricRack X]

/-- Canonical quotient map `C_n(X, ρ_X) →ₗ C_n^{SR}(X, ρ_X)`. -/
noncomputable def mk {n : ℕ} : SymRackChain X n →ₗ[SymRackAlgebra X] SymRackQuotChain X n :=
  (SymRackDegen X n).mkQ

/-- The canonical quotient map `SymRackQuotChain.mk` is surjective. -/
theorem mk_surjective {n : ℕ} : Function.Surjective (mk (X := X) (n := n)) :=
  Submodule.mkQ_surjective _

/-- Two `SymRackAlgebra X`-linear maps out of `SymRackQuotChain X n` agree iff they agree on all
basis images `mk (Finsupp.single x 1)`. -/
@[ext] theorem hom_ext {M : Type v} [AddCommGroup M] [Module (SymRackAlgebra X) M] {n : ℕ}
    {f g : SymRackQuotChain X n →ₗ[SymRackAlgebra X] M}
    (h : ∀ x : Fin n → X, f (mk (Finsupp.single x 1)) = g (mk (Finsupp.single x 1))) : f = g :=
  Submodule.linearMap_qext _ (SymRack.chainHom_ext h)

/-- Induced boundary map `∂_{n+1} : C_{n+1}^{SR}(X, ρ_X) →ₗ C_n^{SR}(X, ρ_X)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymRackQuotChain X (n + 1) →ₗ[SymRackAlgebra X] SymRackQuotChain X n :=
  Submodule.mapQ (SymRackDegen X (n + 1)) (SymRackDegen X n)
    (SymRack.boundary (RingHom.id (SymRackAlgebra X)) p (n + 1))
    (Submodule.map_le_iff_le_comap.mp
      (SymRack.boundary_degen_le (RingHom.id (SymRackAlgebra X)) p (n + 1)))

@[simp] theorem d_mk (p : X) (n : ℕ) (c : SymRackChain X (n + 1)) :
    d p n (mk c) = mk (SymRack.boundary (RingHom.id (SymRackAlgebra X)) p (n + 1) c) := rfl

/-- The quotient symmetric rack chain complex satisfies `d_n ∘ d_{n+1} = 0` for all `n : ℕ`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d p n).comp (d p (n + 1)) = 0 := by
  refine hom_ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_mk]
  have h := LinearMap.congr_fun
    (SymRack.boundary_comp_boundary (RingHom.id (SymRackAlgebra X)) p (n + 1))
    (Finsupp.single x 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, map_zero]

/-- Universal property of `SymRackQuotChain X n`: descends any `SymRackAlgebra X`-linear map
vanishing on `SymRackDegen X n`. -/
noncomputable def lift {M : Type v} [AddCommGroup M] [Module (SymRackAlgebra X) M] {n : ℕ}
    (f : SymRackChain X n →ₗ[SymRackAlgebra X] M) (hf : SymRackDegen X n ≤ LinearMap.ker f) :
    SymRackQuotChain X n →ₗ[SymRackAlgebra X] M :=
  Submodule.liftQ (SymRackDegen X n) f hf

@[simp] theorem lift_mk {M : Type v} [AddCommGroup M] [Module (SymRackAlgebra X) M] {n : ℕ}
    (f : SymRackChain X n →ₗ[SymRackAlgebra X] M) (hf : SymRackDegen X n ≤ LinearMap.ker f)
    (c : SymRackChain X n) : lift f hf (mk c) = f c := rfl

end SymRackQuotChain

/-- Free chain module `C_n(X, ρ_X)` over the symmetric quandle algebra `SymQuandleAlgebra X`. -/
abbrev SymQuandleChain (X : Type u) [SymmetricQuandle X] (n : ℕ) : Type u :=
  SymRack.FreeRackChain (SymQuandleAlgebra X) X n

/-- Degenerate submodule `D_n^{SQ}(X, ρ_X)` of `SymQuandleChain X n`. -/
noncomputable abbrev SymQuandleDegen (X : Type u) [SymmetricQuandle X] (n : ℕ) :
    Submodule (SymQuandleAlgebra X) (SymQuandleChain X n) :=
  SymRack.quandleDegenSubmodule (RingHom.id (SymQuandleAlgebra X)) n

/-- Quotient chain module `C_n^{SQ}(X, ρ_X) = C_n(X, ρ_X) / D_n^{SQ}(X, ρ_X)` for a symmetric
quandle `X`. -/
abbrev SymQuandleQuotChain (X : Type u) [SymmetricQuandle X] (n : ℕ) : Type u :=
  SymQuandleChain X n ⧸ SymQuandleDegen X n

namespace SymQuandleQuotChain

variable {X : Type u} [SymmetricQuandle X]

/-- Canonical quotient map `C_n(X, ρ_X) →ₗ C_n^{SQ}(X, ρ_X)`. -/
noncomputable def mk {n : ℕ} :
    SymQuandleChain X n →ₗ[SymQuandleAlgebra X] SymQuandleQuotChain X n :=
  (SymQuandleDegen X n).mkQ

/-- The canonical quotient map `SymQuandleQuotChain.mk` is surjective. -/
theorem mk_surjective {n : ℕ} : Function.Surjective (mk (X := X) (n := n)) :=
  Submodule.mkQ_surjective _

/-- Two `SymQuandleAlgebra X`-linear maps out of `SymQuandleQuotChain X n` agree iff they agree on
all basis images `mk (Finsupp.single x 1)`. -/
@[ext] theorem hom_ext {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X) M] {n : ℕ}
    {f g : SymQuandleQuotChain X n →ₗ[SymQuandleAlgebra X] M}
    (h : ∀ x : Fin n → X, f (mk (Finsupp.single x 1)) = g (mk (Finsupp.single x 1))) : f = g :=
  Submodule.linearMap_qext _ (SymRack.chainHom_ext h)

/-- Induced boundary map `∂_{n+1} : C_{n+1}^{SQ}(X, ρ_X) →ₗ C_n^{SQ}(X, ρ_X)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymQuandleQuotChain X (n + 1) →ₗ[SymQuandleAlgebra X] SymQuandleQuotChain X n :=
  Submodule.mapQ (SymQuandleDegen X (n + 1)) (SymQuandleDegen X n)
    (SymRack.boundary (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom p (n + 1))
    (Submodule.map_le_iff_le_comap.mp
      (SymRack.boundary_quandleDegen_le (RingHom.id (SymQuandleAlgebra X)) p (n + 1)))

@[simp] theorem d_mk (p : X) (n : ℕ) (c : SymQuandleChain X (n + 1)) :
    d p n (mk c) =
      mk (SymRack.boundary (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom p (n + 1) c) :=
  rfl

/-- The quotient symmetric quandle chain complex satisfies `d_n ∘ d_{n+1} = 0` for all `n : ℕ`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d p n).comp (d p (n + 1)) = 0 := by
  refine hom_ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_mk]
  have h := LinearMap.congr_fun
    (SymRack.boundary_comp_boundary
      (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom p (n + 1))
    (Finsupp.single x 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, map_zero]

/-- Universal property of `SymQuandleQuotChain X n`: descends any `SymQuandleAlgebra X`-linear map
vanishing on `SymQuandleDegen X n`. -/
noncomputable def lift {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X) M] {n : ℕ}
    (f : SymQuandleChain X n →ₗ[SymQuandleAlgebra X] M)
    (hf : SymQuandleDegen X n ≤ LinearMap.ker f) :
    SymQuandleQuotChain X n →ₗ[SymQuandleAlgebra X] M :=
  Submodule.liftQ (SymQuandleDegen X n) f hf

@[simp] theorem lift_mk {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X) M] {n : ℕ}
    (f : SymQuandleChain X n →ₗ[SymQuandleAlgebra X] M)
    (hf : SymQuandleDegen X n ≤ LinearMap.ker f)
    (c : SymQuandleChain X n) : lift f hf (mk c) = f c := rfl

/-! ### Non-Vacuity Witness on `Quandle.Conj (Equiv.Perm (Fin 3))` -/

/-- Intended-domain non-vacuity witness on the non-involutory conjugation symmetric quandle
`Quandle.Conj (Equiv.Perm (Fin 3))`: both induced differentials `d p 0` and `d p 1` are nonzero on
the quotient chain complex `SymQuandleQuotChain`, witnessing nontriviality of `C_0^{SQ}`,
`C_1^{SQ}`, and `C_2^{SQ}`. -/
theorem exists_nonInvolutory_d_ne_zero :
    ∃ p : Quandle.Conj (Equiv.Perm (Fin 3)), d p 0 ≠ 0 ∧ d p 1 ≠ 0 := by
  let Q := Quandle.Conj (Equiv.Perm (Fin 3))
  let p : Q := 1
  refine ⟨p, ?_, ?_⟩
  · let : Module (SymQuandleAlgebra Q) (ZMod 4) :=
      Module.compHom (ZMod 4) (SymQuandleAlgebra.zmodFourRep (X := Q)).toRingHom
    let f0 : SymQuandleChain Q 0 →ₗ[SymQuandleAlgebra Q] ZMod 4 :=
      SymRack.liftChain (fun _ ↦ (1 : ZMod 4))
    let q0 : SymQuandleQuotChain Q 0 →ₗ[SymQuandleAlgebra Q] ZMod 4 := lift f0 (by simp)
    intro hd
    have h0 : q0 (d p 0 (mk (Finsupp.single ![p] 1))) = 0 := by rw [hd]; simp
    rw [d_mk, lift_mk, SymRack.boundary_one] at h0
    simp only [map_smul, f0, SymRack.liftChain_single, one_smul] at h0
    have hval : SymQuandleAlgebra.zmodFourRep
        (-SymRackAlgebra.toSymQuandleAlgebra (SymRackAlgebra.psi (p ◃⁻¹ p) p)) * (1 : ZMod 4) =
        0 := h0
    rw [map_neg, SymRackAlgebra.toSymQuandleAlgebra_psi, SymQuandleAlgebra.zmodFourRep_psi,
      mul_one] at hval
    revert hval; decide
  · let c3 : Q := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
    let s01 : Q := Equiv.swap (0 : Fin 3) 1
    let g : Q → SymQuandleAlgebra.TrivialMod Q ℤ := fun x ↦
      if x = c3 then SymQuandleAlgebra.TrivialMod.ofVal 1
      else if x = SymmetricRack.symm c3 then SymQuandleAlgebra.TrivialMod.ofVal (-1)
      else 0
    have hc3_ne : c3 ≠ SymmetricRack.symm c3 := by decide
    have hs01_act : s01 ◃ c3 = SymmetricRack.symm c3 := by decide
    let f1 : SymQuandleChain Q 1 →ₗ[SymQuandleAlgebra Q] SymQuandleAlgebra.TrivialMod Q ℤ :=
      SymRack.liftChain fun y ↦ g (y 0)
    have hf1 : SymQuandleDegen Q 1 ≤ LinearMap.ker f1 := by
      rw [SymRack.quandleDegenSubmodule_one_le_ker_iff]
      intro x
      simp only [f1, SymRack.liftChain_single, one_smul, Matrix.cons_val_zero]
      change SymQuandleAlgebra.eta x • g x = g (SymmetricRack.symm x)
      rw [SymQuandleAlgebra.TrivialMod.eta_smul]
      apply AugTrivialMod.ext
      revert x; decide
    let q1 : SymQuandleQuotChain Q 1 →ₗ[SymQuandleAlgebra Q] SymQuandleAlgebra.TrivialMod Q ℤ :=
      lift f1 hf1
    intro hd
    have h1 : q1 (d p 1 (mk (Finsupp.single ![c3, s01] 1))) = 0 := by rw [hd]; simp
    rw [d_mk, lift_mk, SymRack.boundary_two] at h1
    simp only [map_add, map_sub, map_smul, f1, SymRack.liftChain_single, one_smul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymRackAlgebra.toSymQuandleAlgebra_phi,
      SymRackAlgebra.toSymQuandleAlgebra_psi, SymQuandleAlgebra.TrivialMod.phi_smul,
      SymQuandleAlgebra.TrivialMod.psi_smul, add_zero, Matrix.cons_val_zero] at h1
    have hval := congrArg AugTrivialMod.val h1
    simp only [AugTrivialMod.val_sub, AugTrivialMod.val_zero, g,
      hs01_act, ↓reduceIte, hc3_ne.symm] at hval
    norm_num at hval

end SymQuandleQuotChain

end QuotChains

end Papers.arxiv_2401_14143
