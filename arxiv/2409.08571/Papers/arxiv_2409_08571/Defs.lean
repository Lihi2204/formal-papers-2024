module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorInverse
public import PaperLib.NumberTheory.ShimuraVariety.GL2Subgroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Sylow
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Definitions for Cube-Free Solvable $p'$-Subgroups of $\mathrm{GL}(2, q)$

This module sets up the ambient subgroups $D(2, q)$, $M(2, q)$, $S(2, q)$, and $N(2, q)$ inside
$\mathrm{GL}_2(\mathbb{F}_q)$ on top of `TauCeti.diagonalTorus`, `TauCeti.GL2WeylElement`, and
`TauCeti.GL2NonSplitTorus`, the imprimitivity and primitivity predicates alongside
`Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup`, the conjugacy-class counts $N_{\mathrm{red}}$,
$N_{\mathrm{imp}}$, and $N_{\mathrm{pr}}$, and the counting formulas $\rho(m, H)$ and
$\delta(m, H)$.

## Main declarations

- `dia`, `monomialSubgroup`, `inMonomialCoset`: diagonal elements $\mathrm{dia}(d_1, d_2)$, the
  monomial subgroup $M(2, R) = D(2, R) \rtimes \langle a \rangle$, and the coset $D(2, R) a$.
- `IsImprimitiveGL2Subgroup`, `IsPrimitiveGL2Subgroup`: imprimitivity and primitivity predicates for
  subgroups of $\mathrm{GL}_2(F)$, together with conjugation-invariance lemmas.
- `nonSplitTorusFrob`, `nonSplitTorusNormalizer`: the Frobenius involution $b$ and normalizer
  $N(2, q) = S(2, q) \rtimes \langle b \rangle$ of the non-split torus $S(2, q)$.
- `numConjClasses`, `numRedClasses`, `numImpClasses`, `numPrimClasses`: conjugacy-class counts of
  subgroups of order $m$ isomorphic to $H$.
- `oddCyclicPrimes`, `rhoFormula`, `deltaFormula`: parameters and counting functions for
  $N_{\mathrm{red}}(m, H)$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 1, lines 198--262):
  definitions of $D(2, q)$, $\mathrm{dia}(d_1, d_2)$, $M(2, q)$, $S(2, q)$, $N(2, q)$,
  reducible/imprimitive/primitive subgroups, $N_{\mathrm{red}}(m, H)$, $N_{\mathrm{imp}}(m, H)$,
  $N_{\mathrm{pr}}(m, H)$, $\rho(m, H)$, and $\delta(m, H)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Diagonal and monomial subgroups $D(2, q)$ and $M(2, q)$ -/

section DiagonalAndMonomial

/-- The diagonal matrix $\mathrm{dia}(d_1, d_2) \in \mathrm{GL}(2, R)$ for units $d_1, d_2$. -/
def dia {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) : GL (Fin 2) R :=
  TauCeti.diagGL ![d₁, d₂]

lemma dia_def {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) :
    dia d₁ d₂ = TauCeti.diagGL ![d₁, d₂] := by
  rfl

@[simp]
lemma coe_dia {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) :
    (dia d₁ d₂ : Matrix (Fin 2) (Fin 2) R) = !![(d₁ : R), 0; 0, (d₂ : R)] := by
  rw [dia_def, TauCeti.diagGL_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma dia_mem_diagonalTorus {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) :
    dia d₁ d₂ ∈ TauCeti.diagonalTorus R 2 :=
  TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨![d₁, d₂], rfl⟩

lemma dia_self {R : Type*} [Semiring R] (d : Rˣ) :
    dia d d = Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
  rw [dia_def]
  have hconst : (![d, d] : Fin 2 → Rˣ) = fun _ ↦ d := by
    ext i
    fin_cases i <;> rfl
  rw [hconst, TauCeti.diagGL_const]

@[simp]
lemma dia_one_one {R : Type*} [Semiring R] :
    dia (1 : Rˣ) 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma dia_mul_dia {R : Type*} [CommSemiring R] (a₁ a₂ b₁ b₂ : Rˣ) :
    dia a₁ a₂ * dia b₁ b₂ = dia (a₁ * b₁) (a₂ * b₂) := by
  rw [dia_def, dia_def, dia_def, ← map_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
lemma dia_inv {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) :
    (dia d₁ d₂)⁻¹ = dia d₁⁻¹ d₂⁻¹ := by
  rw [dia_def, dia_def, ← map_inv]
  congr 1
  ext i
  fin_cases i <;> rfl

lemma dia_pow {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) (n : ℕ) :
    dia d₁ d₂ ^ n = dia (d₁ ^ n) (d₂ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, dia_mul_dia, pow_succ, pow_succ]

lemma dia_zpow {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) (n : ℤ) :
    dia d₁ d₂ ^ n = dia (d₁ ^ n) (d₂ ^ n) := by
  cases n with
  | ofNat n => simpa using dia_pow d₁ d₂ n
  | negSucc n => simp [zpow_negSucc, dia_pow]

/-- Injectivity of `dia` in its two unit parameters. -/
lemma dia_inj {R : Type*} [Semiring R] {a₁ a₂ b₁ b₂ : Rˣ}
    (h : dia a₁ a₂ = dia b₁ b₂) : a₁ = b₁ ∧ a₂ = b₂ := by
  have hmat := congrArg (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R)) h
  rw [coe_dia, coe_dia] at hmat
  have h00 : (a₁ : R) = b₁ := by simpa using congr_fun₂ hmat 0 0
  have h11 : (a₂ : R) = b₂ := by simpa using congr_fun₂ hmat 1 1
  exact ⟨Units.ext h00, Units.ext h11⟩

/-- The element `dia d₁ d₂` is scalar iff `d₁ = d₂`. -/
lemma dia_mem_center_iff {R : Type*} [CommSemiring R] {d₁ d₂ : Rˣ} :
    dia d₁ d₂ ∈ Subgroup.center (GL (Fin 2) R) ↔ d₁ = d₂ := by
  constructor
  · intro hc
    have hcomm := Subgroup.mem_center_iff.mp hc (TauCeti.GL2WeylElement R)
    have hconj : TauCeti.GL2WeylElement R * dia d₁ d₂ * (TauCeti.GL2WeylElement R)⁻¹ =
        dia d₁ d₂ := by
      rw [hcomm, mul_inv_cancel_right]
    have hswap : TauCeti.GL2WeylElement R * dia d₁ d₂ * (TauCeti.GL2WeylElement R)⁻¹ =
        dia d₂ d₁ := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [TauCeti.gl2WeylElement_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (dia_inj (hswap.symm.trans hconj)).2
  · rintro rfl
    rw [dia_def]
    have hconst : (![d₁, d₁] : Fin 2 → Rˣ) = fun _ ↦ d₁ := by
      ext i
      fin_cases i <;> rfl
    rw [hconst, TauCeti.diagGL_const]
    exact TauCeti.scalar_mem_center d₁

/-- Order of a diagonal matrix `dia d₁ d₂` over a commutative semiring. -/
lemma orderOf_dia {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) :
    orderOf (dia d₁ d₂) = Nat.lcm (orderOf d₁) (orderOf d₂) := by
  by_cases h1 : IsOfFinOrder d₁
  · by_cases h2 : IsOfFinOrder d₂
    · have hpos1 : 0 < orderOf d₁ := h1.orderOf_pos
      have hpos2 : 0 < orderOf d₂ := h2.orderOf_pos
      apply orderOf_eq_of_pow_and_pow_div_prime (n := Nat.lcm (orderOf d₁) (orderOf d₂))
      · rw [dia_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
          orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), dia_one_one]
      · intro p hp hp_dvd hpow
        have h1' : d₁ ^ (Nat.lcm (orderOf d₁) (orderOf d₂) / p) = 1 := by
          rw [dia_pow] at hpow
          exact (dia_inj (hpow.trans dia_one_one.symm)).1
        have h2' : d₂ ^ (Nat.lcm (orderOf d₁) (orderOf d₂) / p) = 1 := by
          rw [dia_pow] at hpow
          exact (dia_inj (hpow.trans dia_one_one.symm)).2
        have hlcm_dvd :
            Nat.lcm (orderOf d₁) (orderOf d₂) ∣ Nat.lcm (orderOf d₁) (orderOf d₂) / p :=
          Nat.lcm_dvd (orderOf_dvd_iff_pow_eq_one.mpr h1') (orderOf_dvd_iff_pow_eq_one.mpr h2')
        have hpos : 0 < Nat.lcm (orderOf d₁) (orderOf d₂) := Nat.lcm_pos hpos1 hpos2
        have hle : Nat.lcm (orderOf d₁) (orderOf d₂) ≤ Nat.lcm (orderOf d₁) (orderOf d₂) / p :=
          Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hp_dvd) hp.pos) hlcm_dvd
        have hlt : Nat.lcm (orderOf d₁) (orderOf d₂) / p < Nat.lcm (orderOf d₁) (orderOf d₂) :=
          Nat.div_lt_self hpos hp.one_lt
        omega
    · have ho2 : orderOf d₂ = 0 := orderOf_eq_zero_iff.mpr h2
      have hnot : ¬ IsOfFinOrder (dia d₁ d₂) := by
        intro hfin
        rw [isOfFinOrder_iff_pow_eq_one] at hfin
        obtain ⟨n, hn, hpow⟩ := hfin
        rw [dia_pow] at hpow
        exact h2 (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨n, hn, (dia_inj (hpow.trans dia_one_one.symm)).2⟩)
      rw [orderOf_eq_zero_iff.mpr hnot, ho2, Nat.lcm_zero_right]
  · have ho1 : orderOf d₁ = 0 := orderOf_eq_zero_iff.mpr h1
    have hnot : ¬ IsOfFinOrder (dia d₁ d₂) := by
      intro hfin
      rw [isOfFinOrder_iff_pow_eq_one] at hfin
      obtain ⟨n, hn, hpow⟩ := hfin
      rw [dia_pow] at hpow
      exact h1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (dia_inj (hpow.trans dia_one_one.symm)).1⟩)
    rw [orderOf_eq_zero_iff.mpr hnot, ho1, Nat.lcm_zero_left]

/-- Conjugation by the Weyl involution $a = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ swaps
the two diagonal entries of $\mathrm{dia}(d_1, d_2)$. -/
@[simp]
lemma weyl_mul_dia_mul_weyl {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) :
    TauCeti.GL2WeylElement R * dia d₁ d₂ * TauCeti.GL2WeylElement R = dia d₂ d₁ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma weyl_mul_dia_mul_weyl_inv {R : Type*} [Semiring R] (d₁ d₂ : Rˣ) :
    TauCeti.GL2WeylElement R * dia d₁ d₂ * (TauCeti.GL2WeylElement R)⁻¹ = dia d₂ d₁ := by
  rw [TauCeti.gl2WeylElement_inv, weyl_mul_dia_mul_weyl]

/-- Every element of `TauCeti.diagonalTorus R 2` is of the form `dia d₁ d₂`. -/
lemma mem_diagonalTorus_iff_exists_dia {R : Type*} [Semiring R] {g : GL (Fin 2) R} :
    g ∈ TauCeti.diagonalTorus R 2 ↔ ∃ d₁ d₂ : Rˣ, g = dia d₁ d₂ := by
  rw [TauCeti.mem_diagonalTorus_iff_exists_diagGL]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t 0, t 1, ?_⟩
    rw [dia_def]
    congr 1
    ext i
    fin_cases i <;> rfl
  · rintro ⟨d₁, d₂, rfl⟩
    rw [dia_def]
    exact ⟨![d₁, d₂], rfl⟩

/-- The subgroup $M(2, R) = D(2, R) \rtimes \langle a \rangle$ of monomial matrices in
$\mathrm{GL}(2, R)$, generated by the diagonal torus and the Weyl involution. -/
def monomialSubgroup (R : Type*) [Semiring R] : Subgroup (GL (Fin 2) R) :=
  TauCeti.diagonalTorus R 2 ⊔ Subgroup.zpowers (TauCeti.GL2WeylElement R)

lemma monomialSubgroup_def (R : Type*) [Semiring R] :
    monomialSubgroup R =
      TauCeti.diagonalTorus R 2 ⊔ Subgroup.zpowers (TauCeti.GL2WeylElement R) := by
  rfl

lemma diagonalTorus_le_monomialSubgroup (R : Type*) [Semiring R] :
    TauCeti.diagonalTorus R 2 ≤ monomialSubgroup R := by
  rw [monomialSubgroup_def]
  exact le_sup_left

lemma gl2WeylElement_mem_monomialSubgroup (R : Type*) [Semiring R] :
    TauCeti.GL2WeylElement R ∈ monomialSubgroup R := by
  rw [monomialSubgroup_def]
  exact (le_sup_right : Subgroup.zpowers (TauCeti.GL2WeylElement R) ≤ _)
    (Subgroup.mem_zpowers (TauCeti.GL2WeylElement R))

/-- The Weyl involution is not diagonal over any nontrivial semiring. -/
lemma gl2WeylElement_notMem_diagonalTorus (R : Type*) [Semiring R] [Nontrivial R] :
    TauCeti.GL2WeylElement R ∉ TauCeti.diagonalTorus R 2 := by
  rw [TauCeti.mem_diagonalTorus_iff]
  intro h
  have h10 : ((TauCeti.GL2WeylElement R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
    h (by decide : (1 : Fin 2) ≠ 0)
  rw [TauCeti.coe_gl2WeylElement] at h10
  simp at h10

/-- Conjugating a diagonal matrix by `TauCeti.GL2WeylElement R` keeps it diagonal. -/
lemma weyl_conj_mem_diagonalTorus {R : Type*} [Semiring R] {d : GL (Fin 2) R}
    (hd : d ∈ TauCeti.diagonalTorus R 2) :
    TauCeti.GL2WeylElement R * d * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2 := by
  obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp hd
  rw [weyl_mul_dia_mul_weyl]
  exact dia_mem_diagonalTorus d₂ d₁

private def monomialCosetSubgroup (R : Type*) [CommSemiring R] : Subgroup (GL (Fin 2) R) where
  carrier := { g | g ∈ TauCeti.diagonalTorus R 2 ∨
    g * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2 }
  one_mem' := Or.inl (TauCeti.diagonalTorus R 2).one_mem
  mul_mem' {x y} hx hy := by
    rcases hx with hxD | hxW <;> rcases hy with hyD | hyW
    · exact Or.inl ((TauCeti.diagonalTorus R 2).mul_mem hxD hyD)
    · refine Or.inr ?_
      rw [mul_assoc]
      exact (TauCeti.diagonalTorus R 2).mul_mem hxD hyW
    · refine Or.inr ?_
      have heq : x * y * TauCeti.GL2WeylElement R =
          (x * TauCeti.GL2WeylElement R) *
            (TauCeti.GL2WeylElement R * y * TauCeti.GL2WeylElement R) := by
        calc x * y * TauCeti.GL2WeylElement R
            = x * (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * y *
                TauCeti.GL2WeylElement R := by
              rw [TauCeti.gl2WeylElement_mul_self, mul_one]
          _ = (x * TauCeti.GL2WeylElement R) *
                (TauCeti.GL2WeylElement R * y * TauCeti.GL2WeylElement R) := by
              group
      rw [heq]
      exact (TauCeti.diagonalTorus R 2).mul_mem hxW (weyl_conj_mem_diagonalTorus hyD)
    · refine Or.inl ?_
      have heq : x * y =
          (x * TauCeti.GL2WeylElement R) *
            (TauCeti.GL2WeylElement R * (y * TauCeti.GL2WeylElement R) *
              TauCeti.GL2WeylElement R) := by
        calc x * y = x * ((TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * y *
              (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R)) := by
              simp [TauCeti.gl2WeylElement_mul_self]
          _ = _ := by group
      rw [heq]
      exact (TauCeti.diagonalTorus R 2).mul_mem hxW (weyl_conj_mem_diagonalTorus hyW)
  inv_mem' {x} hx := by
    rcases hx with hxD | hxW
    · exact Or.inl ((TauCeti.diagonalTorus R 2).inv_mem hxD)
    · refine Or.inr ?_
      have hinv : (x * TauCeti.GL2WeylElement R)⁻¹ ∈ TauCeti.diagonalTorus R 2 :=
        (TauCeti.diagonalTorus R 2).inv_mem hxW
      have heq : x⁻¹ * TauCeti.GL2WeylElement R =
          TauCeti.GL2WeylElement R * (x * TauCeti.GL2WeylElement R)⁻¹ *
            TauCeti.GL2WeylElement R := by
        calc x⁻¹ * TauCeti.GL2WeylElement R
            = (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * x⁻¹ *
                TauCeti.GL2WeylElement R := by
              rw [TauCeti.gl2WeylElement_mul_self, one_mul]
          _ = TauCeti.GL2WeylElement R * (x * TauCeti.GL2WeylElement R)⁻¹ *
                TauCeti.GL2WeylElement R := by
              rw [_root_.mul_inv_rev, TauCeti.gl2WeylElement_inv]
              group
      rw [heq]
      exact weyl_conj_mem_diagonalTorus hinv

/-- An invertible $2 \times 2$ matrix over a commutative semiring lies in $M(2, R)$ if and only if
it is either diagonal or in the right coset $D(2, R) a$. -/
theorem mem_monomialSubgroup_iff {R : Type*} [CommSemiring R] {g : GL (Fin 2) R} :
    g ∈ monomialSubgroup R ↔
      g ∈ TauCeti.diagonalTorus R 2 ∨
        g * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2 := by
  have heq : monomialSubgroup R = monomialCosetSubgroup R := by
    apply le_antisymm
    · rw [monomialSubgroup_def]
      refine sup_le (fun _ h ↦ Or.inl h) (Subgroup.zpowers_le.mpr (Or.inr ?_))
      rw [TauCeti.gl2WeylElement_mul_self]
      exact (TauCeti.diagonalTorus R 2).one_mem
    · rintro x (hx | hx)
      · exact diagonalTorus_le_monomialSubgroup R hx
      · have h1 := diagonalTorus_le_monomialSubgroup R hx
        have h2 := gl2WeylElement_mem_monomialSubgroup R
        have hx' : x = (x * TauCeti.GL2WeylElement R) * TauCeti.GL2WeylElement R := by
          rw [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
        rw [hx']
        exact (monomialSubgroup R).mul_mem h1 h2
  rw [heq]
  rfl

/-- The diagonal torus is normal in the monomial subgroup $M(2, R)$. -/
lemma diagonalTorus_normal_in_monomialSubgroup (R : Type*) [CommSemiring R] :
    (TauCeti.diagonalTorus R 2).subgroupOf (monomialSubgroup R) |>.Normal := by
  constructor
  intro ⟨d, _⟩ hd ⟨g, hgM⟩
  rw [Subgroup.mem_subgroupOf] at hd ⊢
  rcases mem_monomialSubgroup_iff.mp hgM with hgD | hgW
  · exact (TauCeti.diagonalTorus R 2).mul_mem ((TauCeti.diagonalTorus R 2).mul_mem hgD hd)
      ((TauCeti.diagonalTorus R 2).inv_mem hgD)
  · have hmul : g * d * g⁻¹ =
        (g * TauCeti.GL2WeylElement R) *
          (TauCeti.GL2WeylElement R * d * TauCeti.GL2WeylElement R) *
          (g * TauCeti.GL2WeylElement R)⁻¹ := by
      have hs : TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R = 1 :=
        TauCeti.gl2WeylElement_mul_self R
      calc g * d * g⁻¹
          = g * (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * d *
              (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * g⁻¹ := by
            rw [hs, mul_one, mul_one]
        _ = (g * TauCeti.GL2WeylElement R) *
              (TauCeti.GL2WeylElement R * d * TauCeti.GL2WeylElement R) *
              (g * TauCeti.GL2WeylElement R)⁻¹ := by
            rw [_root_.mul_inv_rev, TauCeti.gl2WeylElement_inv]
            group
    change g * d * g⁻¹ ∈ TauCeti.diagonalTorus R 2
    rw [hmul]
    exact (TauCeti.diagonalTorus R 2).mul_mem
      ((TauCeti.diagonalTorus R 2).mul_mem hgW (weyl_conj_mem_diagonalTorus hd))
      ((TauCeti.diagonalTorus R 2).inv_mem hgW)

/-- Over a field with at least three elements, $M(2, F)$ equals the normalizer of $D(2, F)$ in
$\mathrm{GL}(2, F)$. -/
theorem monomialSubgroup_eq_normalizer_diagonalTorus {F : Type*} [Field F] [Nontrivial Fˣ] :
    monomialSubgroup F =
      Subgroup.normalizer (TauCeti.diagonalTorus F 2 : Set (GL (Fin 2) F)) := by
  ext g
  rw [TauCeti.mem_normalizer_diagonalTorus_iff_exists, mem_monomialSubgroup_iff]
  have hperm : TauCeti.permutationGL (k := F) (Equiv.swap 0 1) = TauCeti.GL2WeylElement F := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  constructor
  · rintro (hg | hg)
    · obtain ⟨t, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg
      exact ⟨t, 1, by simp⟩
    · obtain ⟨t, ht⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg
      refine ⟨t, Equiv.swap 0 1, ?_⟩
      rw [hperm, ht, mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
  · rintro ⟨d, σ, rfl⟩
    by_cases hσ : σ = 1
    · subst hσ
      exact Or.inl (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, by simp⟩)
    · have hswap : σ = Equiv.swap 0 1 := by
        ext i
        have h0 : σ 0 ≠ 0 := by
          intro h0
          apply hσ
          ext j
          fin_cases j
          · exact congrArg Fin.val h0
          · have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
            rcases h1 with h10 | h11
            · exact absurd (σ.injective (h0.trans h10.symm)) (by decide)
            · exact congrArg Fin.val h11
        have h01 : σ 0 = 1 := by omega
        have h10 : σ 1 = 0 := by
          have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
          exact h1.resolve_right fun h11 ↦ absurd (σ.injective (h01.trans h11.symm)) (by decide)
        fin_cases i <;> simp [h01, h10]
      subst hswap
      rw [hperm, mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
      exact Or.inr (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩)

/-- An element of `GL (Fin 2) R` lies in the right coset $D(2, R) a$ iff `g * a ∈ D(2, R)`. -/
def inMonomialCoset {R : Type*} [Semiring R] (g : GL (Fin 2) R) : Prop :=
  g * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2

@[simp]
lemma inMonomialCoset_iff {R : Type*} [Semiring R] {g : GL (Fin 2) R} :
    inMonomialCoset g ↔ g * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2 := by
  rfl

lemma inMonomialCoset_iff_exists_dia {R : Type*} [Semiring R] {g : GL (Fin 2) R} :
    inMonomialCoset g ↔ ∃ d₁ d₂ : Rˣ, g = dia d₁ d₂ * TauCeti.GL2WeylElement R := by
  rw [inMonomialCoset_iff, mem_diagonalTorus_iff_exists_dia]
  constructor
  · rintro ⟨d₁, d₂, h⟩
    exact ⟨d₁, d₂, by rw [← h, mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]⟩
  · rintro ⟨d₁, d₂, rfl⟩
    exact ⟨d₁, d₂, by rw [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]⟩

/-- Every element of $M(2, R)$ is uniquely either $d \in D(2, R)$ or $d a$ with $d \in D(2, R)$. -/
noncomputable def monomialEquivSum {R : Type*} [CommSemiring R] [Nontrivial R] :
    (TauCeti.diagonalTorus R 2 ⊕ TauCeti.diagonalTorus R 2) ≃ monomialSubgroup R where
  toFun
    | Sum.inl d => ⟨d.1, diagonalTorus_le_monomialSubgroup R d.2⟩
    | Sum.inr d =>
      ⟨d.1 * TauCeti.GL2WeylElement R,
        (monomialSubgroup R).mul_mem (diagonalTorus_le_monomialSubgroup R d.2)
          (gl2WeylElement_mem_monomialSubgroup R)⟩
  invFun g :=
    have := Classical.propDecidable
    if h : g.1 ∈ TauCeti.diagonalTorus R 2 then Sum.inl ⟨g.1, h⟩
    else Sum.inr ⟨g.1 * TauCeti.GL2WeylElement R,
      (mem_monomialSubgroup_iff.mp g.2).resolve_left h⟩
  left_inv x := by
    classical
    rcases x with d | d
    · simp [d.2]
    · have hnot : d.1 * TauCeti.GL2WeylElement R ∉ TauCeti.diagonalTorus R 2 := by
        intro hmem
        have hw : TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2 := by
          have heq : TauCeti.GL2WeylElement R = d.1⁻¹ * (d.1 * TauCeti.GL2WeylElement R) := by
            group
          rw [heq]
          exact (TauCeti.diagonalTorus R 2).mul_mem ((TauCeti.diagonalTorus R 2).inv_mem d.2) hmem
        exact gl2WeylElement_notMem_diagonalTorus R hw
      simp [hnot, mul_assoc, TauCeti.gl2WeylElement_mul_self]
  right_inv g := by
    classical
    by_cases h : g.1 ∈ TauCeti.diagonalTorus R 2
    · simp [h]
    · simp [h, mul_assoc, TauCeti.gl2WeylElement_mul_self]

/-- The monomial subgroup $M(2, q)$ over a finite field of order $q$ has order $2 (q - 1)^2$. -/
theorem natCard_monomialSubgroup {F : Type*} [Field F] [Finite F] :
    Nat.card (monomialSubgroup F) = 2 * (Nat.card F - 1) ^ 2 := by
  have : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  rw [← Nat.card_congr (monomialEquivSum (R := F)), Nat.card_sum,
    TauCeti.natCard_diagonalTorus F 2, two_mul]

/-- The diagonal torus has index $2$ in the monomial subgroup $M(2, R)$ when $R$ is nontrivial. -/
theorem relIndex_diagonalTorus_monomialSubgroup {R : Type*} [CommSemiring R] [Nontrivial R] :
    ((TauCeti.diagonalTorus R 2).subgroupOf (monomialSubgroup R)).index = 2 := by
  have himg : ((TauCeti.diagonalTorus R 2).subgroupOf (monomialSubgroup R)).index =
      Nat.card (monomialSubgroup R ⧸ (TauCeti.diagonalTorus R 2).subgroupOf (monomialSubgroup R)) :=
    Subgroup.index_eq_card _
  rw [himg]
  have : ((TauCeti.diagonalTorus R 2).subgroupOf (monomialSubgroup R)).Normal :=
    diagonalTorus_normal_in_monomialSubgroup R
  refine Nat.card_eq_two_iff.mpr ⟨1, QuotientGroup.mk ⟨TauCeti.GL2WeylElement R,
    gl2WeylElement_mem_monomialSubgroup R⟩, ?_, ?_⟩
  · intro heq
    rw [eq_comm, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at heq
    exact gl2WeylElement_notMem_diagonalTorus R heq
  · ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rcases mem_monomialSubgroup_iff.mp g.2 with hg | hg
    · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr hg)
    · refine Or.inr (QuotientGroup.eq.mpr ?_)
      rw [Subgroup.mem_subgroupOf]
      change g.1⁻¹ * TauCeti.GL2WeylElement R ∈ TauCeti.diagonalTorus R 2
      have heq : g.1⁻¹ * TauCeti.GL2WeylElement R =
          TauCeti.GL2WeylElement R * (g.1 * TauCeti.GL2WeylElement R)⁻¹ *
            TauCeti.GL2WeylElement R := by
        calc g.1⁻¹ * TauCeti.GL2WeylElement R
            = (TauCeti.GL2WeylElement R * TauCeti.GL2WeylElement R) * g.1⁻¹ *
                TauCeti.GL2WeylElement R := by
              rw [TauCeti.gl2WeylElement_mul_self, one_mul]
          _ = TauCeti.GL2WeylElement R * (g.1 * TauCeti.GL2WeylElement R)⁻¹ *
                TauCeti.GL2WeylElement R := by
              rw [_root_.mul_inv_rev, TauCeti.gl2WeylElement_inv]
              group
      rw [heq]
      exact weyl_conj_mem_diagonalTorus ((TauCeti.diagonalTorus R 2).inv_mem hg)

end DiagonalAndMonomial

/-! ### Imprimitive and primitive subgroups of $\mathrm{GL}(2, F)$ -/

section SubgroupsClassification

variable {F : Type*} [Field F]

/-- A subgroup $K \le \mathrm{GL}(2, F)$ is **imprimitive** if it is irreducible and $F^2$ splits as
a direct sum $V_1 \oplus V_2$ of two $1$-dimensional subspaces permuted by every element of $K$. -/
def IsImprimitiveGL2Subgroup (K : Subgroup (GL (Fin 2) F)) : Prop :=
  Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧
    ∃ (V₁ V₂ : Submodule F (Fin 2 → F)),
      Module.finrank F V₁ = 1 ∧ Module.finrank F V₂ = 1 ∧ IsCompl V₁ V₂ ∧
      ∀ g ∈ K,
        (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₁ ∧
          Submodule.map (Matrix.mulVecLin g.1) V₂ = V₂) ∨
        (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₂ ∧
          Submodule.map (Matrix.mulVecLin g.1) V₂ = V₁)

lemma isImprimitiveGL2Subgroup_def (K : Subgroup (GL (Fin 2) F)) :
    IsImprimitiveGL2Subgroup K =
      (Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧
        ∃ (V₁ V₂ : Submodule F (Fin 2 → F)),
          Module.finrank F V₁ = 1 ∧ Module.finrank F V₂ = 1 ∧ IsCompl V₁ V₂ ∧
          ∀ g ∈ K,
            (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₁ ∧
              Submodule.map (Matrix.mulVecLin g.1) V₂ = V₂) ∨
            (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₂ ∧
              Submodule.map (Matrix.mulVecLin g.1) V₂ = V₁)) := by
  rfl

@[simp]
lemma isImprimitiveGL2Subgroup_iff {K : Subgroup (GL (Fin 2) F)} :
    IsImprimitiveGL2Subgroup K ↔
      Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧
        ∃ (V₁ V₂ : Submodule F (Fin 2 → F)),
          Module.finrank F V₁ = 1 ∧ Module.finrank F V₂ = 1 ∧ IsCompl V₁ V₂ ∧
          ∀ g ∈ K,
            (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₁ ∧
              Submodule.map (Matrix.mulVecLin g.1) V₂ = V₂) ∨
            (Submodule.map (Matrix.mulVecLin g.1) V₁ = V₂ ∧
              Submodule.map (Matrix.mulVecLin g.1) V₂ = V₁) := by
  rfl

/-- A subgroup $K \le \mathrm{GL}(2, F)$ is **primitive** if it is irreducible and not
imprimitive. -/
def IsPrimitiveGL2Subgroup (K : Subgroup (GL (Fin 2) F)) : Prop :=
  Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧ ¬ IsImprimitiveGL2Subgroup K

lemma isPrimitiveGL2Subgroup_def (K : Subgroup (GL (Fin 2) F)) :
    IsPrimitiveGL2Subgroup K =
      (Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧
        ¬ IsImprimitiveGL2Subgroup K) := by
  rfl

@[simp]
lemma isPrimitiveGL2Subgroup_iff {K : Subgroup (GL (Fin 2) F)} :
    IsPrimitiveGL2Subgroup K ↔
      Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K ∧ ¬ IsImprimitiveGL2Subgroup K := by
  rfl

/-- Every subgroup of $\mathrm{GL}(2, F)$ is either reducible, imprimitive, or primitive. -/
theorem reducible_or_imprimitive_or_primitive (K : Subgroup (GL (Fin 2) F)) :
    Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K ∨
      IsImprimitiveGL2Subgroup K ∨ IsPrimitiveGL2Subgroup K := by
  by_cases hred : Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K
  · exact Or.inl hred
  · have hirr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K := hred
    by_cases himp : IsImprimitiveGL2Subgroup K
    · exact Or.inr (Or.inl himp)
    · exact Or.inr (Or.inr ⟨hirr, himp⟩)

private lemma mulVecLin_conj_eq (C g : GL (Fin 2) F) :
    Matrix.mulVecLin (C * g * C⁻¹).1 =
      (Matrix.mulVecLin C.1).comp ((Matrix.mulVecLin g.1).comp (Matrix.mulVecLin C⁻¹.1)) := by
  ext v i
  simp [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Conjugation by an element of $\mathrm{GL}(2, F)$ preserves reducibility of subgroups. -/
theorem isReducibleGL2Subgroup_conj_smul_iff (C : GL (Fin 2) F)
    (K : Subgroup (GL (Fin 2) F)) :
    Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup (MulAut.conj C • K) ↔
      Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K := by
  have hdir : ∀ (g : GL (Fin 2) F) (H : Subgroup (GL (Fin 2) F)),
      Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup H →
        Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup (MulAut.conj g • H) := by
    rintro g H ⟨v, hv0, hv⟩
    refine ⟨g.1.mulVec v, ?_, fun h hh ↦ ?_⟩
    · intro h0
      apply hv0
      have h1 : (g⁻¹ * g).1.mulVec v = 0 := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      simpa [inv_mul_cancel] using h1
    · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv] at hh
      obtain ⟨c, hc⟩ := hv _ hh
      refine ⟨c, ?_⟩
      calc h.1.mulVec (g.1.mulVec v)
          = (g * (g⁻¹ * h * g)).1.mulVec v := by
              simp [Units.val_mul, Matrix.mulVec_mulVec, mul_assoc]
        _ = g.1.mulVec ((g⁻¹ * h * g).1.mulVec v) := by
              simp [Units.val_mul, Matrix.mulVec_mulVec]
        _ = c • g.1.mulVec v := by rw [hc, Matrix.mulVec_smul]
  refine ⟨fun h ↦ ?_, hdir C K⟩
  have h1 := hdir C⁻¹ (MulAut.conj C • K) h
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h1

/-- Conjugation by an element of $\mathrm{GL}(2, F)$ preserves irreducibility of subgroups. -/
theorem isIrreducibleGL2Subgroup_conj_smul_iff (C : GL (Fin 2) F)
    (K : Subgroup (GL (Fin 2) F)) :
    Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup (MulAut.conj C • K) ↔
      Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K := by
  simp [Matrix.GeneralLinearGroup.isIrreducibleGL2Subgroup_iff,
    isReducibleGL2Subgroup_conj_smul_iff]

/-- Conjugation by an element of $\mathrm{GL}(2, F)$ preserves imprimitivity of subgroups. -/
theorem isImprimitiveGL2Subgroup_conj_smul_iff (C : GL (Fin 2) F)
    (K : Subgroup (GL (Fin 2) F)) :
    IsImprimitiveGL2Subgroup (MulAut.conj C • K) ↔ IsImprimitiveGL2Subgroup K := by
  have hdir : ∀ (g : GL (Fin 2) F) (H : Subgroup (GL (Fin 2) F)),
      IsImprimitiveGL2Subgroup H → IsImprimitiveGL2Subgroup (MulAut.conj g • H) := by
    rintro g H ⟨hirr, V₁, V₂, h1, h2, hcompl, hperm⟩
    refine ⟨(isIrreducibleGL2Subgroup_conj_smul_iff g H).mpr hirr, ?_⟩
    let e : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
      { Matrix.mulVecLin g.1 with
        invFun := Matrix.mulVecLin g⁻¹.1
        left_inv := fun v ↦ by
          change g⁻¹.1.mulVec (g.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
        right_inv := fun v ↦ by
          change g.1.mulVec (g⁻¹.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec] }
    have he_coe : (e : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) = Matrix.mulVecLin g.1 := rfl
    refine ⟨V₁.map (e : (Fin 2 → F) →ₗ[F] (Fin 2 → F)),
      V₂.map (e : (Fin 2 → F) →ₗ[F] (Fin 2 → F)), ?_, ?_, ?_, ?_⟩
    · exact (LinearEquiv.finrank_map_eq e V₁).trans h1
    · exact (LinearEquiv.finrank_map_eq e V₂).trans h2
    · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      have hdisj : V₁ ⊓ V₂ = ⊥ := hcompl.disjoint.eq_bot
      have hcod : V₁ ⊔ V₂ = ⊤ := hcompl.codisjoint.eq_top
      exact ⟨by rw [← Submodule.map_inf _ e.injective, hdisj, Submodule.map_bot], by
        rw [← Submodule.map_sup, hcod, Submodule.map_top,
          LinearMap.range_eq_top.mpr e.surjective]⟩
    · intro k hk
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv] at hk
      have hmap (W : Submodule F (Fin 2 → F)) :
          Submodule.map (Matrix.mulVecLin k.1)
              (Submodule.map (Matrix.mulVecLin g.1) W) =
            Submodule.map (Matrix.mulVecLin g.1)
              (Submodule.map (Matrix.mulVecLin (g⁻¹ * k * g).1) W) := by
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        congr 1
        ext v i
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          ← Units.val_mul]
        congr 2
        group
      rcases hperm _ hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        rw [he_coe, hmap V₁, hmap V₂, ha, hb]
        exact ⟨rfl, rfl⟩
      · right
        rw [he_coe, hmap V₁, hmap V₂, ha, hb]
        exact ⟨rfl, rfl⟩
  refine ⟨fun h ↦ ?_, hdir C K⟩
  have h1 := hdir C⁻¹ (MulAut.conj C • K) h
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h1

/-- Conjugation by an element of $\mathrm{GL}(2, F)$ preserves primitivity of subgroups. -/
theorem isPrimitiveGL2Subgroup_conj_smul_iff (C : GL (Fin 2) F)
    (K : Subgroup (GL (Fin 2) F)) :
    IsPrimitiveGL2Subgroup (MulAut.conj C • K) ↔ IsPrimitiveGL2Subgroup K := by
  rw [isPrimitiveGL2Subgroup_iff, isPrimitiveGL2Subgroup_iff,
    isIrreducibleGL2Subgroup_conj_smul_iff, isImprimitiveGL2Subgroup_conj_smul_iff]

/-- Every subgroup of $D(2, F)$ is reducible. -/
theorem isReducibleGL2Subgroup_of_le_diagonalTorus {K : Subgroup (GL (Fin 2) F)}
    (hK : K ≤ TauCeti.diagonalTorus F 2) :
    Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K := by
  refine ⟨![1, 0], ?_, fun g hg ↦ ?_⟩
  · intro h0
    exact one_ne_zero (congr_fun h0 0)
  · obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hK hg)
    refine ⟨(d₁ : F), ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every irreducible subgroup of $M(2, F)$ is imprimitive, permuting the two coordinate lines. -/
theorem isImprimitiveGL2Subgroup_of_le_monomialSubgroup_of_isIrreducible
    {K : Subgroup (GL (Fin 2) F)} (hKM : K ≤ monomialSubgroup F)
    (hKirr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup K) :
    IsImprimitiveGL2Subgroup K := by
  refine ⟨hKirr, Submodule.span F ({![1, 0]} : Set (Fin 2 → F)),
    Submodule.span F ({![0, 1]} : Set (Fin 2 → F)), ?_, ?_, ?_, ?_⟩
  · refine finrank_span_singleton ?_
    intro h0
    exact one_ne_zero (congr_fun h0 0)
  · refine finrank_span_singleton ?_
    intro h0
    exact one_ne_zero (congr_fun h0 1)
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      ext i
      fin_cases i
      · have h0 := congr_fun hb 0
        simpa using h0.symm
      · simp
    · rw [eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨v 0 • ![1, 0], Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        v 1 • ![0, 1], Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      ext i
      fin_cases i <;> simp
  · intro g hg
    have hmap_span (v : Fin 2 → F) (M : Matrix (Fin 2) (Fin 2) F) :
        Submodule.map (Matrix.mulVecLin M) (Submodule.span F ({v} : Set (Fin 2 → F))) =
          Submodule.span F ({M.mulVec v} : Set (Fin 2 → F)) := by
      rw [Submodule.map_span, Set.image_singleton]
      rfl
    rcases mem_monomialSubgroup_iff.mp (hKM hg) with hgD | hgW
    · obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp hgD
      left
      rw [hmap_span, hmap_span]
      have he0 : (dia d₁ d₂).1.mulVec ![1, 0] = (d₁ : F) • ![1, 0] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have he1 : (dia d₁ d₂).1.mulVec ![0, 1] = (d₂ : F) • ![0, 1] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [he0, he1, Submodule.span_singleton_smul_eq (d₁.isUnit),
        Submodule.span_singleton_smul_eq (d₂.isUnit)]
      exact ⟨rfl, rfl⟩
    · obtain ⟨d₁, d₂, rfl⟩ := inMonomialCoset_iff_exists_dia.mp hgW
      right
      rw [hmap_span, hmap_span]
      have he0 : (dia d₁ d₂ * TauCeti.GL2WeylElement F).1.mulVec ![1, 0] = (d₂ : F) • ![0, 1] := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.val_mul, Matrix.mul_apply]
      have he1 : (dia d₁ d₂ * TauCeti.GL2WeylElement F).1.mulVec ![0, 1] = (d₁ : F) • ![1, 0] := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.val_mul, Matrix.mul_apply]
      rw [he0, he1, Submodule.span_singleton_smul_eq (d₂.isUnit),
        Submodule.span_singleton_smul_eq (d₁.isUnit)]
      exact ⟨rfl, rfl⟩

end SubgroupsClassification

/-! ### Non-split torus $S(2, q)$ and its normalizer $N(2, q)$ -/

section NonSplitTorusNormalizer

/-- Every finite field admits a quadratic extension field. -/
theorem exists_isQuadraticExtension (F : Type*) [Field F] [Finite F] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E), Algebra.IsQuadraticExtension F E := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨FiniteField.Extension F p 2, inferInstance, inferInstance, ?_⟩
  exact ⟨FiniteField.finrank_extension F p 2⟩

section Extension

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

private noncomputable def frobeniusLinearMap : E →ₗ[F] E :=
  let _ := Fintype.ofFinite F
  (FiniteField.frobeniusAlgHom F E).toLinearMap

omit [Algebra.IsQuadraticExtension F E] in
private lemma frobeniusLinearMap_apply (x : E) :
    frobeniusLinearMap F E x = x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  change (FiniteField.frobeniusAlgHom F E) x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

private lemma frobeniusLinearMap_comp_self :
    (frobeniusLinearMap F E).comp (frobeniusLinearMap F E) = LinearMap.id := by
  ext x
  simp [frobeniusLinearMap_apply, TauCeti.FiniteField.pow_natCard_pow_natCard]

private noncomputable def nonSplitTorusFrobMat : Matrix (Fin 2) (Fin 2) F :=
  LinearMap.toMatrix (TauCeti.nonSplitTorusBasis F E) (TauCeti.nonSplitTorusBasis F E)
    (frobeniusLinearMap F E)

private lemma nonSplitTorusFrobMat_mul_self :
    nonSplitTorusFrobMat F E * nonSplitTorusFrobMat F E = 1 := by
  rw [nonSplitTorusFrobMat, ← LinearMap.toMatrix_comp, frobeniusLinearMap_comp_self,
    LinearMap.toMatrix_id]

/-- The Frobenius involution $b \in \mathrm{GL}(2, q)$ acting as $x \mapsto x^q$ on the quadratic
extension $E / F$ in the basis `TauCeti.nonSplitTorusBasis F E`. -/
noncomputable def nonSplitTorusFrob : GL (Fin 2) F where
  val := nonSplitTorusFrobMat F E
  inv := nonSplitTorusFrobMat F E
  val_inv := nonSplitTorusFrobMat_mul_self F E
  inv_val := nonSplitTorusFrobMat_mul_self F E

@[simp]
theorem nonSplitTorusFrob_mul_self :
    nonSplitTorusFrob F E * nonSplitTorusFrob F E = 1 := by
  exact Units.ext (nonSplitTorusFrobMat_mul_self F E)

@[simp]
theorem nonSplitTorusFrob_inv :
    (nonSplitTorusFrob F E)⁻¹ = nonSplitTorusFrob F E := by
  exact inv_eq_of_mul_eq_one_right (nonSplitTorusFrob_mul_self F E)

variable {F E}

/-- Conjugating an element of the non-split torus by `nonSplitTorusFrob` raises the underlying
unit of $E^\times$ to the $q$-th power: $b h b = h^q$. -/
@[simp]
theorem nonSplitTorusFrob_conj_hom (x : Eˣ) :
    nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E =
      TauCeti.GL2NonSplitTorusHom F E (x ^ Nat.card F) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul,
    TauCeti.GL2NonSplitTorus.coe_gl2NonSplitTorusHom,
    TauCeti.GL2NonSplitTorus.coe_gl2NonSplitTorusHom,
    Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply]
  change nonSplitTorusFrobMat F E * _ * nonSplitTorusFrobMat F E = _
  rw [nonSplitTorusFrobMat, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1
  ext y
  simp [frobeniusLinearMap_apply, mul_pow, TauCeti.FiniteField.pow_natCard_pow_natCard]

theorem nonSplitTorusFrob_conj_hom_inv (x : Eˣ) :
    nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E x * (nonSplitTorusFrob F E)⁻¹ =
      TauCeti.GL2NonSplitTorusHom F E (x ^ Nat.card F) := by
  rw [nonSplitTorusFrob_inv, nonSplitTorusFrob_conj_hom]

/-- The Frobenius involution does not belong to the non-split torus $S(2, q)$. -/
theorem nonSplitTorusFrob_notMem_nonSplitTorus :
    nonSplitTorusFrob F E ∉ TauCeti.GL2NonSplitTorus F E := by
  intro hb
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hθ0 : θ ≠ 0 := fun h ↦ hθ ⟨0, by rw [map_zero, h]⟩
  let u := Units.mk0 θ hθ0
  have hcomm : nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E u *
      (nonSplitTorusFrob F E)⁻¹ = TauCeti.GL2NonSplitTorusHom F E u := by
    have hmul : (⟨nonSplitTorusFrob F E, hb⟩ : TauCeti.GL2NonSplitTorus F E) *
        ⟨TauCeti.GL2NonSplitTorusHom F E u,
          TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩⟩ =
        ⟨TauCeti.GL2NonSplitTorusHom F E u,
          TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩⟩ *
        ⟨nonSplitTorusFrob F E, hb⟩ :=
      mul_comm' _ _
    have hval := congrArg Subtype.val hmul
    change nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E u =
      TauCeti.GL2NonSplitTorusHom F E u * nonSplitTorusFrob F E at hval
    rw [hval, mul_inv_cancel_right]
  rw [nonSplitTorusFrob_conj_hom_inv] at hcomm
  have hu : u ^ Nat.card F = u := TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_injective hcomm
  exact TauCeti.FiniteField.pow_natCard_ne hθ (by simpa [u] using congrArg Units.val hu)

variable (F E)

/-- The normalizer subgroup $N(2, q) = S(2, q) \rtimes \langle b \rangle$ of the non-split torus
$S(2, q)$ inside $\mathrm{GL}(2, q)$. -/
noncomputable def nonSplitTorusNormalizer : Subgroup (GL (Fin 2) F) :=
  TauCeti.GL2NonSplitTorus F E ⊔ Subgroup.zpowers (nonSplitTorusFrob F E)

lemma nonSplitTorusNormalizer_def :
    nonSplitTorusNormalizer F E =
      TauCeti.GL2NonSplitTorus F E ⊔ Subgroup.zpowers (nonSplitTorusFrob F E) := by
  rfl

lemma nonSplitTorus_le_normalizer :
    TauCeti.GL2NonSplitTorus F E ≤ nonSplitTorusNormalizer F E := by
  rw [nonSplitTorusNormalizer_def]
  exact le_sup_left

lemma nonSplitTorusFrob_mem_normalizer :
    nonSplitTorusFrob F E ∈ nonSplitTorusNormalizer F E := by
  rw [nonSplitTorusNormalizer_def]
  exact (le_sup_right : Subgroup.zpowers (nonSplitTorusFrob F E) ≤ _)
    (Subgroup.mem_zpowers (nonSplitTorusFrob F E))

variable {F E}

private lemma frob_conj_mem_nonSplitTorus {s : GL (Fin 2) F}
    (hs : s ∈ TauCeti.GL2NonSplitTorus F E) :
    nonSplitTorusFrob F E * s * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E := by
  obtain ⟨x, rfl⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp hs
  rw [nonSplitTorusFrob_conj_hom]
  exact TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨x ^ Nat.card F, rfl⟩

private noncomputable def nonSplitCosetSubgroup : Subgroup (GL (Fin 2) F) where
  carrier := { g | g ∈ TauCeti.GL2NonSplitTorus F E ∨
    g * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E }
  one_mem' := Or.inl (TauCeti.GL2NonSplitTorus F E).one_mem
  mul_mem' {x y} hx hy := by
    rcases hx with hxS | hxB <;> rcases hy with hyS | hyB
    · exact Or.inl ((TauCeti.GL2NonSplitTorus F E).mul_mem hxS hyS)
    · refine Or.inr ?_
      rw [mul_assoc]
      exact (TauCeti.GL2NonSplitTorus F E).mul_mem hxS hyB
    · refine Or.inr ?_
      have heq : x * y * nonSplitTorusFrob F E =
          (x * nonSplitTorusFrob F E) *
            (nonSplitTorusFrob F E * y * nonSplitTorusFrob F E) := by
        calc x * y * nonSplitTorusFrob F E
            = x * (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * y *
                nonSplitTorusFrob F E := by
              rw [nonSplitTorusFrob_mul_self, mul_one]
          _ = _ := by group
      rw [heq]
      exact (TauCeti.GL2NonSplitTorus F E).mul_mem hxB (frob_conj_mem_nonSplitTorus hyS)
    · refine Or.inl ?_
      have heq : x * y =
          (x * nonSplitTorusFrob F E) *
            (nonSplitTorusFrob F E * (y * nonSplitTorusFrob F E) *
              nonSplitTorusFrob F E) := by
        calc x * y
            = x * (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * y *
                (nonSplitTorusFrob F E * nonSplitTorusFrob F E) := by
              rw [nonSplitTorusFrob_mul_self, mul_one, mul_one]
          _ = _ := by group
      rw [heq]
      exact (TauCeti.GL2NonSplitTorus F E).mul_mem hxB (frob_conj_mem_nonSplitTorus hyB)
  inv_mem' {x} hx := by
    rcases hx with hxS | hxB
    · exact Or.inl ((TauCeti.GL2NonSplitTorus F E).inv_mem hxS)
    · refine Or.inr ?_
      have hinv : (x * nonSplitTorusFrob F E)⁻¹ ∈ TauCeti.GL2NonSplitTorus F E :=
        (TauCeti.GL2NonSplitTorus F E).inv_mem hxB
      have heq : x⁻¹ * nonSplitTorusFrob F E =
          nonSplitTorusFrob F E * (x * nonSplitTorusFrob F E)⁻¹ * nonSplitTorusFrob F E := by
        calc x⁻¹ * nonSplitTorusFrob F E
            = (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * x⁻¹ *
                nonSplitTorusFrob F E := by
              rw [nonSplitTorusFrob_mul_self, one_mul]
          _ = nonSplitTorusFrob F E * (x * nonSplitTorusFrob F E)⁻¹ * nonSplitTorusFrob F E := by
              rw [_root_.mul_inv_rev, nonSplitTorusFrob_inv]
              group
      rw [heq]
      exact frob_conj_mem_nonSplitTorus hinv

/-- An element of $\mathrm{GL}(2, q)$ belongs to $N(2, q)$ iff it lies in $S(2, q)$ or in the
coset $S(2, q) b$. -/
theorem mem_nonSplitTorusNormalizer_iff {g : GL (Fin 2) F} :
    g ∈ nonSplitTorusNormalizer F E ↔
      g ∈ TauCeti.GL2NonSplitTorus F E ∨
        g * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E := by
  have heq : nonSplitTorusNormalizer F E = nonSplitCosetSubgroup (F := F) (E := E) := by
    apply le_antisymm
    · rw [nonSplitTorusNormalizer_def]
      refine sup_le (fun _ h ↦ Or.inl h) (Subgroup.zpowers_le.mpr (Or.inr ?_))
      rw [nonSplitTorusFrob_mul_self]
      exact (TauCeti.GL2NonSplitTorus F E).one_mem
    · rintro x (hx | hx)
      · exact nonSplitTorus_le_normalizer F E hx
      · have hx' : x = (x * nonSplitTorusFrob F E) * nonSplitTorusFrob F E := by
          rw [mul_assoc, nonSplitTorusFrob_mul_self, mul_one]
        rw [hx']
        exact (nonSplitTorusNormalizer F E).mul_mem
          (nonSplitTorus_le_normalizer F E hx) (nonSplitTorusFrob_mem_normalizer F E)
  rw [heq]
  rfl

/-- An element $g \in \mathrm{GL}(2, F)$ lies in the coset $S(2, q) b$ iff `g * b ∈ S(2, q)`. -/
def inNonSplitCoset (g : GL (Fin 2) F) : Prop :=
  g * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E

@[simp]
lemma inNonSplitCoset_iff {g : GL (Fin 2) F} :
    inNonSplitCoset (F := F) (E := E) g ↔
      g * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E := by
  rfl

lemma inNonSplitCoset_iff_exists_hom {g : GL (Fin 2) F} :
    inNonSplitCoset (F := F) (E := E) g ↔
      ∃ x : Eˣ, g = TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E := by
  rw [inNonSplitCoset_iff, TauCeti.GL2NonSplitTorus.mem_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx, mul_assoc, nonSplitTorusFrob_mul_self, mul_one]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [mul_assoc, nonSplitTorusFrob_mul_self, mul_one]⟩

variable (F E)

/-- The non-split torus $S(2, q)$ is normal in $N(2, q)$. -/
lemma nonSplitTorus_normal_in_normalizer :
    (TauCeti.GL2NonSplitTorus F E).subgroupOf (nonSplitTorusNormalizer F E) |>.Normal := by
  constructor
  intro ⟨s, _⟩ hs ⟨g, hgN⟩
  rw [Subgroup.mem_subgroupOf] at hs ⊢
  rcases mem_nonSplitTorusNormalizer_iff.mp hgN with hgS | hgB
  · exact (TauCeti.GL2NonSplitTorus F E).mul_mem
      ((TauCeti.GL2NonSplitTorus F E).mul_mem hgS hs)
      ((TauCeti.GL2NonSplitTorus F E).inv_mem hgS)
  · have hmul : g * s * g⁻¹ =
        (g * nonSplitTorusFrob F E) *
          (nonSplitTorusFrob F E * s * nonSplitTorusFrob F E) *
          (g * nonSplitTorusFrob F E)⁻¹ := by
      have hb : nonSplitTorusFrob F E * nonSplitTorusFrob F E = 1 :=
        nonSplitTorusFrob_mul_self F E
      calc g * s * g⁻¹
          = g * (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * s *
              (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * g⁻¹ := by
            rw [hb, mul_one, mul_one]
        _ = (g * nonSplitTorusFrob F E) *
              (nonSplitTorusFrob F E * s * nonSplitTorusFrob F E) *
              (g * nonSplitTorusFrob F E)⁻¹ := by
            rw [_root_.mul_inv_rev, nonSplitTorusFrob_inv]
            group
    change g * s * g⁻¹ ∈ TauCeti.GL2NonSplitTorus F E
    rw [hmul]
    exact (TauCeti.GL2NonSplitTorus F E).mul_mem
      ((TauCeti.GL2NonSplitTorus F E).mul_mem hgB (frob_conj_mem_nonSplitTorus hs))
      ((TauCeti.GL2NonSplitTorus F E).inv_mem hgB)

/-- The normalizer of $S(2, q)$ in $\mathrm{GL}(2, q)$ equals $N(2, q) = S(2, q) \rtimes
\langle b \rangle$. -/
theorem nonSplitTorusNormalizer_eq_normalizer_nonSplitTorus :
    nonSplitTorusNormalizer F E =
      Subgroup.normalizer (TauCeti.GL2NonSplitTorus F E : Set (GL (Fin 2) F)) := by
  ext g
  constructor
  · intro hgN
    rw [Subgroup.mem_normalizer_iff]
    intro s
    have hnorm := nonSplitTorus_normal_in_normalizer F E
    constructor
    · intro hs
      have hconj := hnorm.conj_mem ⟨s, nonSplitTorus_le_normalizer F E hs⟩ hs ⟨g, hgN⟩
      exact Subgroup.mem_subgroupOf.mp hconj
    · intro hs
      have hconj := hnorm.conj_mem ⟨g * s * g⁻¹, nonSplitTorus_le_normalizer F E hs⟩ hs
        ⟨g⁻¹, (nonSplitTorusNormalizer F E).inv_mem hgN⟩
      rw [Subgroup.mem_subgroupOf] at hconj
      simpa [mul_assoc] using hconj
  · intro hg
    obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
    have hθ0 : θ ≠ 0 := fun h ↦ hθ ⟨0, by rw [map_zero, h]⟩
    let u := Units.mk0 θ hθ0
    have hconj : g * TauCeti.GL2NonSplitTorusHom F E u * g⁻¹ ∈ TauCeti.GL2NonSplitTorus F E :=
      (Subgroup.mem_normalizer_iff.mp hg _).mp (TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩)
    obtain ⟨v, hv⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp hconj
    have hisconj : IsConj (TauCeti.GL2NonSplitTorusHom F E u)
        (TauCeti.GL2NonSplitTorusHom F E v) :=
      isConj_iff.mpr ⟨g, hv.symm⟩
    have hu : (u : E) ∉ Set.range (algebraMap F E) := by simpa [u] using hθ
    rw [mem_nonSplitTorusNormalizer_iff]
    rcases (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff hu).mp hisconj with
        rfl | rfl
    · left
      rw [← TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom hu,
        Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      calc TauCeti.GL2NonSplitTorusHom F E u * g
          = (g * TauCeti.GL2NonSplitTorusHom F E u * g⁻¹) * g := by rw [← hv]
        _ = g * TauCeti.GL2NonSplitTorusHom F E u := inv_mul_cancel_right _ _
    · right
      have hmem : nonSplitTorusFrob F E * g ∈
          Subgroup.centralizer {TauCeti.GL2NonSplitTorusHom F E u} := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have hconj_u : g * TauCeti.GL2NonSplitTorusHom F E u * g⁻¹ =
            TauCeti.GL2NonSplitTorusHom F E (u ^ Nat.card F) := hv.symm
        have hbg : (nonSplitTorusFrob F E * g) * TauCeti.GL2NonSplitTorusHom F E u *
            (nonSplitTorusFrob F E * g)⁻¹ = TauCeti.GL2NonSplitTorusHom F E u := by
          calc (nonSplitTorusFrob F E * g) * TauCeti.GL2NonSplitTorusHom F E u *
                (nonSplitTorusFrob F E * g)⁻¹
              = nonSplitTorusFrob F E * (g * TauCeti.GL2NonSplitTorusHom F E u * g⁻¹) *
                  (nonSplitTorusFrob F E)⁻¹ := by
                rw [_root_.mul_inv_rev]
                group
            _ = nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E (u ^ Nat.card F) *
                  (nonSplitTorusFrob F E)⁻¹ := by rw [hconj_u]
            _ = TauCeti.GL2NonSplitTorusHom F E ((u ^ Nat.card F) ^ Nat.card F) :=
                nonSplitTorusFrob_conj_hom_inv (u ^ Nat.card F)
            _ = TauCeti.GL2NonSplitTorusHom F E u := by
                rw [TauCeti.FiniteField.units_pow_natCard_pow_natCard]
        calc TauCeti.GL2NonSplitTorusHom F E u * (nonSplitTorusFrob F E * g)
            = ((nonSplitTorusFrob F E * g) * TauCeti.GL2NonSplitTorusHom F E u *
                (nonSplitTorusFrob F E * g)⁻¹) * (nonSplitTorusFrob F E * g) := by
              rw [hbg]
          _ = (nonSplitTorusFrob F E * g) * TauCeti.GL2NonSplitTorusHom F E u :=
              inv_mul_cancel_right _ _
      rw [TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom hu] at hmem
      have hgb : g * nonSplitTorusFrob F E =
          nonSplitTorusFrob F E * (nonSplitTorusFrob F E * g) * nonSplitTorusFrob F E := by
        calc g * nonSplitTorusFrob F E
            = (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * g * nonSplitTorusFrob F E := by
              rw [nonSplitTorusFrob_mul_self, one_mul]
          _ = _ := by group
      rw [hgb]
      exact frob_conj_mem_nonSplitTorus hmem

/-- Every element of $N(2, q)$ is uniquely either $s \in S(2, q)$ or $s b$ with $s \in S(2, q)$. -/
noncomputable def nonSplitNormalizerEquivSum :
    (TauCeti.GL2NonSplitTorus F E ⊕ TauCeti.GL2NonSplitTorus F E) ≃
      nonSplitTorusNormalizer F E where
  toFun
    | Sum.inl s => ⟨s.1, nonSplitTorus_le_normalizer F E s.2⟩
    | Sum.inr s =>
      ⟨s.1 * nonSplitTorusFrob F E,
        (nonSplitTorusNormalizer F E).mul_mem (nonSplitTorus_le_normalizer F E s.2)
          (nonSplitTorusFrob_mem_normalizer F E)⟩
  invFun g :=
    have := Classical.propDecidable
    if h : g.1 ∈ TauCeti.GL2NonSplitTorus F E then Sum.inl ⟨g.1, h⟩
    else Sum.inr ⟨g.1 * nonSplitTorusFrob F E,
      (mem_nonSplitTorusNormalizer_iff.mp g.2).resolve_left h⟩
  left_inv x := by
    classical
    rcases x with s | s
    · simp [s.2]
    · have hnot : s.1 * nonSplitTorusFrob F E ∉ TauCeti.GL2NonSplitTorus F E := by
        intro hmem
        have hb : nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E := by
          have heq : nonSplitTorusFrob F E = s.1⁻¹ * (s.1 * nonSplitTorusFrob F E) := by group
          rw [heq]
          exact (TauCeti.GL2NonSplitTorus F E).mul_mem
            ((TauCeti.GL2NonSplitTorus F E).inv_mem s.2) hmem
        exact nonSplitTorusFrob_notMem_nonSplitTorus hb
      simp [hnot, mul_assoc, nonSplitTorusFrob_mul_self]
  right_inv g := by
    classical
    by_cases h : g.1 ∈ TauCeti.GL2NonSplitTorus F E
    · simp [h]
    · simp [h, mul_assoc, nonSplitTorusFrob_mul_self]

/-- The normalizer $N(2, q)$ of the non-split torus has order $2 (q^2 - 1)$. -/
theorem natCard_nonSplitTorusNormalizer :
    Nat.card (nonSplitTorusNormalizer F E) = 2 * (Nat.card F ^ 2 - 1) := by
  rw [← Nat.card_congr (nonSplitNormalizerEquivSum F E), Nat.card_sum,
    TauCeti.GL2NonSplitTorus.natCard_eq, two_mul]

/-- The non-split torus has index $2$ in its normalizer $N(2, q)$. -/
theorem relIndex_nonSplitTorus_normalizer :
    ((TauCeti.GL2NonSplitTorus F E).subgroupOf (nonSplitTorusNormalizer F E)).index = 2 := by
  have himg : ((TauCeti.GL2NonSplitTorus F E).subgroupOf (nonSplitTorusNormalizer F E)).index =
      Nat.card (nonSplitTorusNormalizer F E ⧸
        (TauCeti.GL2NonSplitTorus F E).subgroupOf (nonSplitTorusNormalizer F E)) :=
    Subgroup.index_eq_card _
  rw [himg]
  have : ((TauCeti.GL2NonSplitTorus F E).subgroupOf (nonSplitTorusNormalizer F E)).Normal :=
    nonSplitTorus_normal_in_normalizer F E
  refine Nat.card_eq_two_iff.mpr ⟨1, QuotientGroup.mk ⟨nonSplitTorusFrob F E,
    nonSplitTorusFrob_mem_normalizer F E⟩, ?_, ?_⟩
  · intro heq
    rw [eq_comm, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at heq
    exact nonSplitTorusFrob_notMem_nonSplitTorus heq
  · ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rcases mem_nonSplitTorusNormalizer_iff.mp g.2 with hg | hg
    · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr hg)
    · refine Or.inr (QuotientGroup.eq.mpr ?_)
      rw [Subgroup.mem_subgroupOf]
      change g.1⁻¹ * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E
      have heq : g.1⁻¹ * nonSplitTorusFrob F E =
          nonSplitTorusFrob F E * (g.1 * nonSplitTorusFrob F E)⁻¹ * nonSplitTorusFrob F E := by
        calc g.1⁻¹ * nonSplitTorusFrob F E
            = (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * g.1⁻¹ *
                nonSplitTorusFrob F E := by
              rw [nonSplitTorusFrob_mul_self, one_mul]
          _ = nonSplitTorusFrob F E * (g.1 * nonSplitTorusFrob F E)⁻¹ * nonSplitTorusFrob F E := by
              rw [_root_.mul_inv_rev, nonSplitTorusFrob_inv]
              group
      rw [heq]
      exact frob_conj_mem_nonSplitTorus ((TauCeti.GL2NonSplitTorus F E).inv_mem hg)

end Extension

end NonSplitTorusNormalizer

/-! ### Conjugacy class counts and counting formulas $\rho(m, H), \delta(m, H)$ -/

section ClassCounting

/-- Conjugacy equivalence relation on subgroups of $G$ satisfying a predicate $P$. -/
def subgroupConjSetoid (G : Type*) [Group G] (P : Subgroup G → Prop) :
    Setoid { K : Subgroup G // P K } where
  r K₁ K₂ := ∃ g : G, MulAut.conj g • K₁.1 = K₂.1
  iseqv :=
    { refl := fun K ↦ ⟨1, by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        rw [← hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by
        rw [map_mul, mul_smul, hg₁, hg₂]⟩ }

lemma subgroupConjSetoid_r {G : Type*} [Group G] {P : Subgroup G → Prop}
    {K₁ K₂ : { K : Subgroup G // P K }} :
    (subgroupConjSetoid G P).r K₁ K₂ ↔ ∃ g : G, MulAut.conj g • K₁.1 = K₂.1 := by
  rfl

/-- The number of $\mathrm{GL}(2, F)$-conjugacy classes of subgroups $K \le \mathrm{GL}(2, F)$
satisfying $P$, of order $m$, and isomorphic to $H$. -/
noncomputable def numConjClasses (F : Type*) [Field F]
    (P : Subgroup (GL (Fin 2) F) → Prop) (m : ℕ) (H : Type*) [Group H] : ℕ :=
  Nat.card (Quotient (subgroupConjSetoid (GL (Fin 2) F)
    fun K ↦ P K ∧ Nat.card K = m ∧ Nonempty (K ≃* H)))

lemma numConjClasses_def (F : Type*) [Field F]
    (P : Subgroup (GL (Fin 2) F) → Prop) (m : ℕ) (H : Type*) [Group H] :
    numConjClasses F P m H =
      Nat.card (Quotient (subgroupConjSetoid (GL (Fin 2) F)
        fun K ↦ P K ∧ Nat.card K = m ∧ Nonempty (K ≃* H))) := by
  rfl

/-- Number $N_{\mathrm{red}}(m, H)$ of $\mathrm{GL}(2, q)$-conjugacy classes of reducible
subgroups of order $m$ isomorphic to $H$. -/
noncomputable def numRedClasses (F : Type*) [Field F]
    (m : ℕ) (H : Type*) [Group H] : ℕ :=
  numConjClasses F Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup m H

lemma numRedClasses_def (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] :
    numRedClasses F m H =
      numConjClasses F Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup m H := by
  rfl

/-- Number $N_{\mathrm{imp}}(m, H)$ of $\mathrm{GL}(2, q)$-conjugacy classes of imprimitive
subgroups of order $m$ isomorphic to $H$. -/
noncomputable def numImpClasses (F : Type*) [Field F]
    (m : ℕ) (H : Type*) [Group H] : ℕ :=
  numConjClasses F IsImprimitiveGL2Subgroup m H

lemma numImpClasses_def (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] :
    numImpClasses F m H = numConjClasses F IsImprimitiveGL2Subgroup m H := by
  rfl

/-- Number $N_{\mathrm{pr}}(m, H)$ of $\mathrm{GL}(2, q)$-conjugacy classes of primitive
subgroups of order $m$ isomorphic to $H$. -/
noncomputable def numPrimClasses (F : Type*) [Field F]
    (m : ℕ) (H : Type*) [Group H] : ℕ :=
  numConjClasses F IsPrimitiveGL2Subgroup m H

lemma numPrimClasses_def (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] :
    numPrimClasses F m H = numConjClasses F IsPrimitiveGL2Subgroup m H := by
  rfl

lemma numConjClasses_eq_one_of_forall_conj {F : Type*} [Field F]
    {P : Subgroup (GL (Fin 2) F) → Prop} {m : ℕ} {H : Subgroup (GL (Fin 2) F)}
    (hPH : P H) (hm : Nat.card H = m)
    (hconj : ∀ K : Subgroup (GL (Fin 2) F),
      P K → Nat.card K = m → Nonempty (K ≃* H) → ∃ g : GL (Fin 2) F, MulAut.conj g • H = K) :
    numConjClasses F P m H = 1 := by
  unfold numConjClasses
  have hsub : Subsingleton (Quotient (subgroupConjSetoid (GL (Fin 2) F)
      fun K ↦ P K ∧ Nat.card K = m ∧ Nonempty (K ≃* H))) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨K₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨K₂, rfl⟩ := Quotient.exists_rep y
    apply Quotient.sound
    obtain ⟨g₁, hg₁⟩ := hconj K₁.1 K₁.2.1 K₁.2.2.1 K₁.2.2.2
    obtain ⟨g₂, hg₂⟩ := hconj K₂.1 K₂.2.1 K₂.2.2.1 K₂.2.2.2
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    rw [← hg₁, ← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, hg₂]
  have hne : Nonempty (Quotient (subgroupConjSetoid (GL (Fin 2) F)
      fun K ↦ P K ∧ Nat.card K = m ∧ Nonempty (K ≃* H))) :=
    ⟨Quotient.mk _ ⟨H, hPH, hm, ⟨MulEquiv.refl _⟩⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩

lemma numConjClasses_eq_zero_of_isEmpty {F : Type*} [Field F]
    {P : Subgroup (GL (Fin 2) F) → Prop} {m : ℕ} {H : Type*} [Group H]
    (hempty : ∀ K : Subgroup (GL (Fin 2) F),
      P K → Nat.card K = m → Nonempty (K ≃* H) → False) :
    numConjClasses F P m H = 0 := by
  unfold numConjClasses
  have hisempty : IsEmpty (Quotient (subgroupConjSetoid (GL (Fin 2) F)
      fun K ↦ P K ∧ Nat.card K = m ∧ Nonempty (K ≃* H))) := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨K, -⟩ := Quotient.exists_rep q
    exact hempty K.1 K.2.1 K.2.2.1 K.2.2.2
  exact Nat.card_of_isEmpty

/-- Predicate expressing that the Sylow $2$-subgroups of $H$ are cyclic. -/
def isSylowTwoCyclic (H : Type*) [Group H] : Prop :=
  ∀ P : Sylow 2 H, IsCyclic P

lemma isSylowTwoCyclic_iff {H : Type*} [Group H] :
    isSylowTwoCyclic H ↔ ∀ P : Sylow 2 H, IsCyclic P := by
  rfl

private lemma isCyclic_sylow_of_mulEquiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    {p : ℕ} [Fact p.Prime] (φ : A ≃* B) (hA : ∀ P : Sylow p A, IsCyclic P) :
    ∀ Q : Sylow p B, IsCyclic Q := by
  intro Q
  let K : Subgroup A := (Q : Subgroup B).comap φ.toMonoidHom
  let eSub : (Q : Subgroup B) ≃* K :=
    { toFun := fun x ↦ ⟨φ.symm x.1, by
        change φ (φ.symm x.1) ∈ (Q : Subgroup B)
        rw [φ.apply_symm_apply]
        exact x.2⟩
      invFun := fun x ↦ ⟨φ x.1, x.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (φ.symm.map_mul x.1 y.1) }
  have hP : IsPGroup p K := Q.isPGroup.of_equiv eSub
  obtain ⟨P, hle⟩ := hP.exists_le_sylow
  have hcard : Nat.card K = Nat.card P := by
    have hcardA := Nat.card_congr φ.toEquiv
    rw [← Nat.card_congr eSub.toEquiv, Q.card_eq_multiplicity, P.card_eq_multiplicity, hcardA]
  have heq : K = P := Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard.symm)
  have hcP : IsCyclic P := hA P
  rw [← heq] at hcP
  exact isCyclic_of_surjective eSub.symm eSub.symm.surjective

lemma isSylowTwoCyclic_congr {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) : isSylowTwoCyclic H₁ ↔ isSylowTwoCyclic H₂ :=
  ⟨isCyclic_sylow_of_mulEquiv e, isCyclic_sylow_of_mulEquiv e.symm⟩

/-- The set of odd prime divisors $q \mid m$ whose Sylow $q$-subgroup of $H$ is cyclic
($\mathcal{I}$ in Theorem `cnjugcy_clss_of_rducble_sbgrps`). -/
noncomputable def oddCyclicPrimes (m : ℕ) (H : Type*) [Group H] : Finset ℕ :=
  let := Classical.propDecidable
  m.primeFactors.filter fun q ↦ 2 < q ∧ ∀ P : Sylow q H, IsCyclic P

lemma mem_oddCyclicPrimes {m : ℕ} {H : Type*} [Group H] {q : ℕ} :
    q ∈ oddCyclicPrimes m H ↔ q ∈ m.primeFactors ∧ 2 < q ∧ ∀ P : Sylow q H, IsCyclic P := by
  classical
  simp [oddCyclicPrimes]

lemma oddCyclicPrimes_congr (m : ℕ) {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) : oddCyclicPrimes m H₁ = oddCyclicPrimes m H₂ := by
  ext q
  simp only [mem_oddCyclicPrimes]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  have hp : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  exact ⟨isCyclic_sylow_of_mulEquiv e, isCyclic_sylow_of_mulEquiv e.symm⟩

/-- The counting term $\rho(m, H)$ for $N_{\mathrm{red}}(m, H)$. -/
noncomputable def rhoFormula (m : ℕ) (H : Type*) [Group H] : ℕ :=
  let := Classical.propDecidable
  let I := oddCyclicPrimes m H
  if 2 ≤ m ∧ Even m ∧ isSylowTwoCyclic H then
    ∏ q ∈ insert 2 I, (q ^ m.factorization q + q ^ (m.factorization q - 1))
  else if 0 < I.card ∧ ((2 < m ∧ Odd m) ∨ ¬ isSylowTwoCyclic H) then
    ∏ q ∈ I, (q ^ m.factorization q + q ^ (m.factorization q - 1))
  else
    1

lemma rhoFormula_def (m : ℕ) (H : Type*) [Group H] :
    rhoFormula m H =
      let := Classical.propDecidable
      let I := oddCyclicPrimes m H
      if 2 ≤ m ∧ Even m ∧ isSylowTwoCyclic H then
        ∏ q ∈ insert 2 I, (q ^ m.factorization q + q ^ (m.factorization q - 1))
      else if 0 < I.card ∧ ((2 < m ∧ Odd m) ∨ ¬ isSylowTwoCyclic H) then
        ∏ q ∈ I, (q ^ m.factorization q + q ^ (m.factorization q - 1))
      else
        1 := by
  rfl

/-- The fixed-point counting term $\delta(m, H)$ for $N_{\mathrm{red}}(m, H)$. -/
noncomputable def deltaFormula (m : ℕ) (H : Type*) [Group H] : ℕ :=
  let := Classical.propDecidable
  let r := (oddCyclicPrimes m H).card
  if m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2 ^ (r + 1) else 2 ^ r

lemma deltaFormula_def (m : ℕ) (H : Type*) [Group H] :
    deltaFormula m H =
      let := Classical.propDecidable
      let r := (oddCyclicPrimes m H).card
      if m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2 ^ (r + 1) else 2 ^ r := by
  rfl

end ClassCounting

end Papers.arxiv_2409_08571
