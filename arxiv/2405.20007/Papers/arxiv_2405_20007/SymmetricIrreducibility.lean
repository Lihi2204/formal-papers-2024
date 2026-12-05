module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.SymmetricReps

import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Irreducibility of Low-Weight Symmetric-Power Representations of $\mathrm{GL}_2(\mathbb{F}_p)$

This module proves the irreducibility of $V_r(m) = \mathrm{Sym}^r(k^2) \otimes \det^m$
restricted to $\mathrm{SL}_2(\mathbb{F}_p)$ and $G_p = \mathrm{GL}_2(\mathbb{F}_p)$ whenever
$\mathrm{char}(k) = p$ and $0 \le r < p$ (Section 2.2 of Shubhanshi Gupta, *"On the restriction
of some irreducible mod $p$ representations"*, `arXiv:2405.20007`):

* `isIrreducible_polySymRep_resSL`: irreducibility of `polySymDetRep k r m` restricted to
  $\mathrm{SL}_2(\mathbb{F}_p)$ for $r < p$ via upper/lower unipotent matrices and Vandermonde
  extraction.
* `isIrreducible_symDetRep_resSL`, `isIrreducible_symDetRep_resGL`: irreducibility of
  `symDetRep k r m` restricted to $\mathrm{SL}_2(\mathbb{F}_p)$ and $\mathrm{GL}_2(\mathbb{F}_p)$
  for $r < p$.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra

section Irreducibility

private def upperUnipotentMat {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else t) else (if j = 1 then 1 else 0)

private def upperUnipotentSL (p : ℕ) (t : ZMod p) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨upperUnipotentMat t, by simp [upperUnipotentMat, Matrix.det_fin_two]⟩

private theorem upperUnipotentSL_entry (p : ℕ) (k : Type*) [CommRing k] [Algebra (ZMod p) k]
    (t : ZMod p) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL k (upperUnipotentSL p t) : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k) i j =
      upperUnipotentMat (algebraMap (ZMod p) k t) i j := by
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply]
  change algebraMap (ZMod p) k (upperUnipotentMat t i j) = _
  fin_cases i <;> fin_cases j <;> simp [upperUnipotentMat]

private def lowerUnipotentMat {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 1 else t)

private def lowerUnipotentSL (p : ℕ) (t : ZMod p) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨lowerUnipotentMat t, by simp [lowerUnipotentMat, Matrix.det_fin_two]⟩

private theorem lowerUnipotentSL_entry (p : ℕ) (k : Type*) [CommRing k] [Algebra (ZMod p) k]
    (t : ZMod p) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL k (lowerUnipotentSL p t) : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k) i j =
      lowerUnipotentMat (algebraMap (ZMod p) k t) i j := by
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply]
  change algebraMap (ZMod p) k (lowerUnipotentMat t i j) = _
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotentMat]

private theorem polySymRep_upperUnipotentSL_apply (p : ℕ) (k : Type*) [Field k]
    [Algebra (ZMod p) k] (r : ℕ) (t : ZMod p)
    (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
    let c : Fin (r + 1) → k := (polyMonomialBasis k r).repr P
    polySymDetRep k r 0 (Matrix.SpecialLinearGroup.mapGL k (upperUnipotentSL p t)) P =
      ∑ m : Fin (r + 1), (algebraMap (ZMod p) k t) ^ m.1 •
        ∑ j : Fin (r + 1), if hm : m.1 ≤ j.1
          then (c j * (j.1.choose m.1 : k)) • polyMonomial k r ⟨j.1 - m.1, by omega⟩
          else 0 := by
  intro c
  apply Subtype.ext
  have hP : P = ∑ j : Fin (r + 1), c j • polyMonomial k r j := by
    conv_lhs => rw [← (polyMonomialBasis k r).sum_repr P]
    simp only [polyMonomialBasis_apply]
    rfl
  conv_lhs => rw [hP]
  rw [map_sum, Submodule.coe_sum]
  simp only [map_smul, SetLike.val_smul, coe_polySymDetRep_apply, detPowChar_zero,
    MonoidHom.one_apply, Units.val_one, one_smul]
  have hterm : ∀ j : Fin (r + 1),
      polyActionAlgHom k (Matrix.SpecialLinearGroup.mapGL k (upperUnipotentSL p t))
        (polyMonomial k r j : MvPolynomial (Fin 2) k) =
      ∑ m : Fin (r + 1), (algebraMap (ZMod p) k t) ^ m.1 •
        (if hm : m.1 ≤ j.1
          then (j.1.choose m.1 : k) •
            (polyMonomial k r ⟨j.1 - m.1, by omega⟩ : MvPolynomial (Fin 2) k)
          else 0) := by
    intro j
    rw [coe_polyMonomial, map_mul, map_pow, map_pow]
    simp only [polyActionAlgHom_X, Fin.sum_univ_two, upperUnipotentSL_entry, upperUnipotentMat,
      Matrix.of_apply]
    change (1 • MvPolynomial.X 0 + (0 : k) • MvPolynomial.X 1) ^ (r - j.1) *
        (algebraMap (ZMod p) k t • MvPolynomial.X 0 + (1 : k) • MvPolynomial.X 1) ^ j.1 = _
    simp only [one_smul, zero_smul, add_zero]
    rw [add_pow, Finset.mul_sum]
    have hsplit : ∑ m ∈ Finset.range (j.1 + 1),
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
          ((algebraMap (ZMod p) k t • MvPolynomial.X 0) ^ m *
            (MvPolynomial.X 1) ^ (j.1 - m) * (j.1.choose m : MvPolynomial (Fin 2) k)) =
        ∑ m : Fin (r + 1), (algebraMap (ZMod p) k t) ^ m.1 •
          (if hm : m.1 ≤ j.1
            then (j.1.choose m.1 : k) •
              (polyMonomial k r ⟨j.1 - m.1, by omega⟩ : MvPolynomial (Fin 2) k)
            else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hincl : ∀ m : Fin (j.1 + 1),
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
            ((algebraMap (ZMod p) k t • MvPolynomial.X 0) ^ m.1 *
              MvPolynomial.X 1 ^ (j.1 - m.1) * (j.1.choose m.1 : MvPolynomial (Fin 2) k)) =
          (algebraMap (ZMod p) k t) ^ m.1 •
            ((j.1.choose m.1 : k) •
              (polyMonomial k r ⟨j.1 - m.1, by omega⟩ : MvPolynomial (Fin 2) k)) := by
        intro m
        have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
            (MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ (j.1 - m.1)) =
            MvPolynomial.X 0 ^ (r - (j.1 - m.1)) * MvPolynomial.X 1 ^ (j.1 - m.1) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
        simp only [coe_polyMonomial, Algebra.smul_def, map_natCast, map_pow]
        have hstep : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
            ((algebraMap k (MvPolynomial (Fin 2) k) (algebraMap (ZMod p) k t) *
                MvPolynomial.X 0) ^ m.1 *
              MvPolynomial.X 1 ^ (j.1 - m.1) * (j.1.choose m.1 : MvPolynomial (Fin 2) k)) =
            algebraMap k (MvPolynomial (Fin 2) k) ((algebraMap (ZMod p) k t) ^ m.1) *
              ((j.1.choose m.1 : MvPolynomial (Fin 2) k) *
                (MvPolynomial.X 0 ^ (r - j.1) *
                  (MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ (j.1 - m.1)))) := by
          rw [map_pow]; ring
        rw [hstep, hpow, map_pow]
      have hcast : ∑ m : Fin (j.1 + 1),
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
            ((algebraMap (ZMod p) k t • MvPolynomial.X 0) ^ m.1 *
              MvPolynomial.X 1 ^ (j.1 - m.1) * (j.1.choose m.1 : MvPolynomial (Fin 2) k)) =
          ∑ m ∈ (Finset.univ : Finset (Fin (j.1 + 1))).map
              (Fin.castLEEmb (Nat.succ_le_succ (Nat.le_of_lt_succ j.2))),
            (algebraMap (ZMod p) k t) ^ m.1 •
              (if hm : m.1 ≤ j.1
                then (j.1.choose m.1 : k) •
                  (polyMonomial k r ⟨j.1 - m.1, by omega⟩ : MvPolynomial (Fin 2) k)
                else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Fin.coe_castLEEmb, Fin.val_castLE, Nat.le_of_lt_succ m.2, ↓reduceDIte]
        exact hincl m
      rw [hcast]
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnot ↦ ?_
      have hgt : j.1 < m.1 := by
        by_contra hle
        exact hnot (Finset.mem_map.mpr ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [dite_eq_right (not_le_of_gt hgt), smul_zero]
    exact hsplit
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hm
  · simp only [SetLike.val_smul, smul_smul]
    congr 1
    ring
  · simp only [ZeroMemClass.coe_zero, smul_zero]

private theorem polySymRep_lowerUnipotentSL_apply_X_pow (p : ℕ) (k : Type*) [Field k]
    [Algebra (ZMod p) k] (r : ℕ) (t : ZMod p) :
    polySymDetRep k r 0 (Matrix.SpecialLinearGroup.mapGL k (lowerUnipotentSL p t))
        (polyMonomial k r 0) =
      ∑ j : Fin (r + 1), (algebraMap (ZMod p) k t) ^ j.1 •
        ((r.choose j.1 : k) • polyMonomial k r j) := by
  apply Subtype.ext
  rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul,
    coe_polyMonomial, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, map_pow]
  simp only [polyActionAlgHom_X, Fin.sum_univ_two, lowerUnipotentSL_entry, lowerUnipotentMat,
    Matrix.of_apply, Submodule.coe_sum, SetLike.val_smul, coe_polyMonomial]
  change ((1 : k) • MvPolynomial.X 0 + algebraMap (ZMod p) k t • MvPolynomial.X 1) ^ r = _
  rw [one_smul, add_comm (MvPolynomial.X 0), add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Algebra.smul_def, map_natCast, map_pow]
  ring

private theorem vandermonde_extract {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Algebra (ZMod p) k] {V : Type*} [AddCommGroup V] [Module k V]
    {r : ℕ} (hr : r < p) (w : ZMod p → V) (F : Fin (r + 1) → V)
    (hw : ∀ t : ZMod p, w t = ∑ m : Fin (r + 1), (algebraMap (ZMod p) k t) ^ m.1 • F m)
    {W : Submodule k V} (hW : ∀ t : ZMod p, w t ∈ W) (m : Fin (r + 1)) :
    F m ∈ W := by
  let tFun : Fin (r + 1) → ZMod p := fun i ↦ (i.1 : ZMod p)
  have hinj : Function.Injective (fun i : Fin (r + 1) ↦ algebraMap (ZMod p) k (tFun i)) := by
    intro i j hij
    have ht : tFun i = tFun j := (algebraMap (ZMod p) k).injective hij
    have hmod : i.1 % p = j.1 % p := by
      simpa only [tFun, ZMod.natCast_eq_natCast_iff'] using ht
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hr),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 hr)] at hmod
    exact Fin.ext hmod
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.vandermonde fun i ↦ algebraMap (ZMod p) k (tFun i)
  have hdet : M.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).mpr hinj
  have hlin : ∑ i : Fin (r + 1), (M⁻¹ m i) • w (tFun i) = F m := by
    simp_rw [hw, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ n : Fin (r + 1),
        ∑ i : Fin (r + 1), (M⁻¹ m i) • ((algebraMap (ZMod p) k (tFun i)) ^ n.1 • F n) =
          (if m = n then (1 : k) else 0) • F n := by
      intro n
      simp_rw [smul_smul, ← Finset.sum_smul]
      have hmul : ∑ i : Fin (r + 1), M⁻¹ m i * (algebraMap (ZMod p) k (tFun i)) ^ n.1 =
          if m = n then (1 : k) else 0 := by
        simpa only [Matrix.mul_apply, M, Matrix.vandermonde_apply, Matrix.one_apply] using
          congr_fun (congr_fun (Matrix.nonsing_inv_mul M (Ne.isUnit hdet)) m) n
      rw [hmul]
    simp_rw [hcoord, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [← hlin]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (hW (tFun i))

/-- Irreducibility of $V_r(m)$ restricted to $\mathrm{SL}_2(\mathbb{F}_p)$ for $0 \le r < p$. -/
theorem isIrreducible_polySymRep_resSL (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [Algebra (ZMod p) k] {r : ℕ} (hr : r < p) (m : ℤ) :
    Representation.IsIrreducible
      ((polySymDetRep k r m).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p))) := by
  classical
  have heq : (polySymDetRep k r 0).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) =
      (polySymDetRep k r m).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) := by
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun P ↦ Subtype.ext ?_
    simp only [MonoidHom.comp_apply, coe_polySymDetRep_apply, detPowChar_zero,
      MonoidHom.one_apply, Units.val_one, one_smul, detPowChar_apply,
      Matrix.SpecialLinearGroup.det_mapGL, _root_.one_zpow]
  suffices h0 : Representation.IsIrreducible
      ((polySymDetRep k r 0).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p))) by
    rwa [heq] at h0
  let ρ : Representation k (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
    (polySymDetRep k r 0).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p))
  have hne0 : polyMonomial k r 0 ≠ 0 := by
    rw [← polyMonomialBasis_apply]
    exact (polyMonomialBasis k r).ne_zero 0
  have _ : Nontrivial ρ.asModule :=
    ⟨⟨ρ.asModuleEquiv.symm (polyMonomial k r 0), 0, fun h ↦
      hne0 (by simpa using congr_arg ρ.asModuleEquiv h)⟩⟩
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W = ⊥
  · left; exact hbot
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).mp hbot
    let P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) := ρ.asModuleEquiv x
    have hPW : ρ.asModuleEquiv.symm P ∈ W := by simpa [P] using hxW
    have hP0 : P ≠ 0 := fun hz ↦ hx0 (ρ.asModuleEquiv.injective (by simpa [P] using hz))
    have hActW : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
        {Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)},
        ρ.asModuleEquiv.symm Q ∈ W → ρ.asModuleEquiv.symm (ρ g Q) ∈ W := by
      intro g Q hQ
      have hsm := W.smul_mem (MonoidAlgebra.single g (1 : k)) hQ
      have hstep : MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm Q =
          ρ.asModuleEquiv.symm (ρ g Q) := by
        apply ρ.asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rwa [hstep] at hsm
    let Wk : Submodule k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
      W.restrictScalars k |>.map ρ.asModuleEquiv.toLinearMap
    have hmemWk : ∀ {Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)},
        Q ∈ Wk ↔ ρ.asModuleEquiv.symm Q ∈ W := by
      intro Q
      refine ⟨fun ⟨y, hy, hyQ⟩ ↦ ?_, fun hQ ↦ ⟨ρ.asModuleEquiv.symm Q, hQ, by simp⟩⟩
      have hyeq : y = ρ.asModuleEquiv.symm Q :=
        ρ.asModuleEquiv.injective (by simpa using hyQ)
      rwa [← hyeq]
    have hPWk : P ∈ Wk := hmemWk.mpr hPW
    have hActWk : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
        {Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)},
        Q ∈ Wk → ρ g Q ∈ Wk :=
      fun g Q hQ ↦ hmemWk.mpr (hActW g (hmemWk.mp hQ))
    let c : Fin (r + 1) → k := (polyMonomialBasis k r).repr P
    let s : Finset (Fin (r + 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hc0 : ∀ j, c j = 0 := fun j ↦ by
        by_contra hcj
        have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        rw [hempty] at hj
        exact Finset.notMem_empty j hj
      have : P = 0 := by
        rw [← (polyMonomialBasis k r).sum_repr P]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        change c j • polyMonomialBasis k r j = 0
        rw [hc0 j, zero_smul]
      exact hP0 this
    let m₀ : Fin (r + 1) := s.max' hs_ne
    have hm₀_mem : m₀ ∈ s := Finset.max'_mem s hs_ne
    have hcm₀ : c m₀ ≠ 0 := (Finset.mem_filter.mp hm₀_mem).2
    let F : Fin (r + 1) → ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
      fun n ↦ ∑ j : Fin (r + 1), if hm : n.1 ≤ j.1
        then (c j * (j.1.choose n.1 : k)) • polyMonomial k r ⟨j.1 - n.1, by omega⟩
        else 0
    have hFm₀_in : F m₀ ∈ Wk :=
      vandermonde_extract hr
        (fun t ↦ ρ (upperUnipotentSL p t) P) F
        (fun t ↦ polySymRep_upperUnipotentSL_apply p k r t P)
        (fun t ↦ hActWk (upperUnipotentSL p t) hPWk) m₀
    have hFm₀_eq : F m₀ = c m₀ • polyMonomial k r 0 := by
      dsimp only [F]
      rw [Finset.sum_eq_single m₀]
      · rw [dite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, mul_one]
        congr 2
        ext
        simp
      · intro j _ hjne
        by_cases hm : m₀.1 ≤ j.1
        · rw [dite_eq_left hm]
          have hlt : m₀.1 < j.1 :=
            lt_of_le_of_ne hm (fun h : m₀.1 = j.1 ↦ hjne (Fin.ext h).symm)
          have hcj0 : c j = 0 := by
            by_contra hcj
            have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
            exact not_lt_of_ge (Finset.le_max' s j hjmem) hlt
          rw [hcj0, zero_mul, zero_smul]
        · rw [dite_eq_right hm]
      · intro hmem
        exact (hmem (Finset.mem_univ m₀)).elim
    have hb0_in : polyMonomial k r 0 ∈ Wk := by
      have hsm : (c m₀)⁻¹ • F m₀ ∈ Wk := Wk.smul_mem _ hFm₀_in
      rwa [hFm₀_eq, smul_smul, inv_mul_cancel₀ hcm₀, one_smul] at hsm
    have hbj_in : ∀ j : Fin (r + 1), polyMonomial k r j ∈ Wk := by
      intro j
      have hmul : (r.choose j.1 : k) • polyMonomial k r j ∈ Wk :=
        vandermonde_extract hr
          (fun t ↦ ρ (lowerUnipotentSL p t) (polyMonomial k r 0))
          (fun i ↦ (r.choose i.1 : k) • polyMonomial k r i)
          (fun t ↦ polySymRep_lowerUnipotentSL_apply_X_pow p k r t)
          (fun t ↦ hActWk (lowerUnipotentSL p t) hb0_in) j
      have hcho_ne : (r.choose j.1 : k) ≠ 0 := by
        intro hz
        have hdvd : p ∣ r.choose j.1 := (CharP.cast_eq_zero_iff k p (r.choose j.1)).mp hz
        have hfac : p ∣ r.factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.2)]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
        have hp_le : p ≤ r := (Nat.Prime.dvd_factorial Fact.out).mp hfac
        omega
      have hsm := Wk.smul_mem (r.choose j.1 : k)⁻¹ hmul
      rwa [smul_smul, inv_mul_cancel₀ hcho_ne, one_smul] at hsm
    intro y _
    have hy : ρ.asModuleEquiv y ∈ Wk := by
      rw [← (polyMonomialBasis k r).sum_repr (ρ.asModuleEquiv y)]
      refine Wk.sum_mem fun j _ ↦ Wk.smul_mem _ ?_
      rw [polyMonomialBasis_apply]
      exact hbj_in j
    exact hmemWk.mp hy

/-- Irreducibility of $V_r(m)$ restricted to $\mathrm{SL}_2(\mathbb{F}_p)$ for $0 \le r < p$. -/
theorem isIrreducible_symDetRep_resSL (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [Algebra (ZMod p) k] {r : ℕ} (hr : r < p) (m : ℤ) :
    Representation.IsIrreducible
      ((symDetRep k r m).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p))) :=
  Representation.isIrreducible_of_linearEquiv
    (symDetEquivPoly k r m).symm.toLinearEquiv
    (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
      (symDetEquivPoly k r m).symm.toIntertwiningMap (Matrix.SpecialLinearGroup.mapGL k g) v)
    (isIrreducible_polySymRep_resSL p k hr m)

/-- Irreducibility of $V_r(m)$ restricted to $G_p = \mathrm{GL}_2(\mathbb{F}_p)$ for
$0 \le r < p$. -/
theorem isIrreducible_symDetRep_resGL (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [Algebra (ZMod p) k] {r : ℕ} (hr : r < p) (m : ℤ) :
    Representation.IsIrreducible ((symDetRep k r m).comp (resGLHom p k)) := by
  let ρGL : Representation k (GL (Fin 2) (ZMod p)) _ := (symDetRep k r m).comp (resGLHom p k)
  let ρSL : Representation k (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) _ :=
    (symDetRep k r m).comp (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p))
  have hsimpleSL : IsSimpleModule k[Matrix.SpecialLinearGroup (Fin 2) (ZMod p)] ρSL.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρSL).mp
      (isIrreducible_symDetRep_resSL p k hr m)
  have _ : Nontrivial ρSL.asModule :=
    IsSimpleModule.nontrivial k[Matrix.SpecialLinearGroup (Fin 2) (ZMod p)] ρSL.asModule
  have _ : Nontrivial ρGL.asModule := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne ρSL.asModule
    refine ⟨⟨ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv a),
      ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv b), fun h ↦ hab ?_⟩⟩
    exact ρSL.asModuleEquiv.injective (ρGL.asModuleEquiv.symm.injective h)
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  refine ⟨fun W ↦ ?_⟩
  have hmap : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
      resGLHom p k (Matrix.SpecialLinearGroup.toGL g) =
        Matrix.SpecialLinearGroup.mapGL k (R := ZMod p) g := by
    intro g
    ext i j
    simp [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  let WSL : Submodule k[Matrix.SpecialLinearGroup (Fin 2) (ZMod p)] ρSL.asModule :=
    { carrier := {x : ρSL.asModule | ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv x) ∈ W}
      zero_mem' := by
        change ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv 0) ∈ W
        rw [map_zero, map_zero]
        exact W.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        change ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv (a + b)) ∈ W
        rw [map_add, map_add]
        exact W.add_mem ha hb
      smul_mem' := fun a x hx ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          change ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv (0 • x)) ∈ W
          rw [zero_smul, map_zero, map_zero]
          exact W.zero_mem
        | add a b ha hb =>
          change ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv ((a + b) • x)) ∈ W
          rw [add_smul, map_add, map_add]
          exact W.add_mem ha hb
        | single g c =>
          let y : ρGL.asModule := ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv x)
          have hhy : y ∈ W := hx
          have hmem : MonoidAlgebra.single (Matrix.SpecialLinearGroup.toGL g) c • y ∈ W :=
            W.smul_mem _ hhy
          have hstep : ρGL.asModuleEquiv.symm
              (ρSL.asModuleEquiv (MonoidAlgebra.single g c • x)) =
              MonoidAlgebra.single (Matrix.SpecialLinearGroup.toGL g) c • y := by
            apply ρGL.asModuleEquiv.injective
            rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
              LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
              Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
            simp only [LinearMap.smul_apply]
            congr 1
            simp only [ρSL, ρGL, MonoidHom.comp_apply, hmap]
          change ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv (MonoidAlgebra.single g c • x)) ∈ W
          rwa [hstep] }
  rcases hsimpleSL.eq_bot_or_eq_top WSL with hbot | htop
  · left
    ext x
    have hx : (ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv
        (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x))) ∈ W) ↔
        (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x) ∈ (⊥ : Submodule _ _)) :=
      Submodule.ext_iff.mp hbot (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Submodule.mem_bot,
      LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at hx
    simpa only [Submodule.mem_bot] using hx
  · right
    ext x
    have hx : (ρGL.asModuleEquiv.symm (ρSL.asModuleEquiv
        (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x))) ∈ W) ↔
        (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x) ∈ (⊤ : Submodule _ _)) :=
      Submodule.ext_iff.mp htop (ρSL.asModuleEquiv.symm (ρGL.asModuleEquiv x))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at hx
    simpa only [Submodule.mem_top] using hx

end Irreducibility

end Papers.arxiv_2405_20007

end
