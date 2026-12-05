module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Conca, "A note on the 𝑉-invariant",
   arXiv:2401.00022v1, https://arxiv.org/abs/2401.00022v1, DOI: https://doi.org/10.1090/proc/16767.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Noetherian.Basic

import PaperLib.RingTheory.GradedAlgebra.GradedPrimeFiltration
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Eventual Linearity of Minimum Degree for Finitely Generated Bigraded Modules

This module formalizes the bigraded polynomial ring construction and the eventual linearity of the
minimum first degree of a finitely generated bigraded module over an $\mathbb{N}$-graded Noetherian
base ring, following Aldo Conca's adaptation in *"A note on the $V$-invariant"*
(`arXiv:2401.00022`) of the arguments of Bruns–Conca–Varbaro and Bruns–Conca–Raicu–Varbaro.

All proofs rely only on standard Lean axioms.

## Main declarations

* `mvPolyBigrade`: the `Lex (ℕ × ℕ)`-bigraded structure on `MvPolynomial (Fin c) R` assigning
  bidegree `(s, 0)` to elements of `𝒜 s` and bidegree `(d i, 1)` to `MvPolynomial.X i`.
* `mem_mvPolyBigrade_iff`, `monomial_mem_mvPolyBigrade`, `C_mem_mvPolyBigrade`,
  `X_mem_mvPolyBigrade`, `X_pow_mem_mvPolyBigrade`.
* `instSetLikeGradedMonoidMvPolyBigrade`, `instDirectSumDecompositionMvPolyBigrade`,
  `instGradedRingMvPolyBigrade`: the `GradedRing` instance on `mvPolyBigrade 𝒜 d`.
* `mem_ideal_of_forall_X_mem`, `mem_ideal_of_lt_mul_of_le_weight`, `prime_minDeg_eq`: exact
  minimum bidegree characterization for prime ideals of `MvPolynomial (Fin c) R`.
* `exists_eventually_linear_minDeg`: for a finitely generated bigraded module over
  `MvPolynomial (Fin c) R` that is nonzero in second degree $n$ for all sufficiently large $n$,
  the minimum first degree $w$ with $\mathcal{M}_{(w,n)} \neq 0$ is eventually linear in $n$ with
  leading coefficient equal to one of the generator weights $d_i$.
-/

public section

namespace Papers.arxiv_2401_00022

open DirectSum

/-! ### Bigraded polynomial ring structure -/

section BigradedMvPolynomial

variable {R σ : Type*} [CommSemiring R] [SetLike σ R] [AddSubmonoidClass σ R] {c : ℕ}

/-- For an `ℕ`-graded commutative semiring `R` with grading `𝒜` and variable weights
`d : Fin c → ℕ`, the `Lex (ℕ × ℕ)`-bigraded component of `MvPolynomial (Fin c) R` in bidegree
`mn = toLex (w, n)` consists of polynomials whose nonzero monomials `α` have total degree `n`,
weighted degree `∑ i, α i * d i ≤ w`, and coefficient in `𝒜 (w - ∑ i, α i * d i)`. -/
def mvPolyBigrade (𝒜 : ℕ → σ) (d : Fin c → ℕ) (mn : Lex (ℕ × ℕ)) :
    AddSubmonoid (MvPolynomial (Fin c) R) where
  carrier := { p | ∀ α : Fin c →₀ ℕ, p.coeff α ≠ 0 →
    α.sum (fun _ k ↦ k) = (ofLex mn).2 ∧
    α.sum (fun i k ↦ k * d i) ≤ (ofLex mn).1 ∧
    p.coeff α ∈ 𝒜 ((ofLex mn).1 - α.sum (fun i k ↦ k * d i)) }
  zero_mem' α h := absurd (by simp) h
  add_mem' {p q} hp hq α hne := by
    have hadd : (p + q).coeff α = p.coeff α + q.coeff α := by simp
    rw [hadd] at hne ⊢
    by_cases hp0 : p.coeff α = 0
    · rw [hp0, zero_add] at hne ⊢
      exact hq α hne
    · by_cases hq0 : q.coeff α = 0
      · rw [hq0, add_zero] at hne ⊢
        exact hp α hp0
      · obtain ⟨h1, h2, h3⟩ := hp α hp0
        obtain ⟨_, _, h3'⟩ := hq α hq0
        exact ⟨h1, h2, add_mem h3 h3'⟩

/-- Membership characterization for `mvPolyBigrade`. -/
@[simp]
theorem mem_mvPolyBigrade_iff {𝒜 : ℕ → σ} {d : Fin c → ℕ} {mn : Lex (ℕ × ℕ)}
    {p : MvPolynomial (Fin c) R} :
    p ∈ mvPolyBigrade 𝒜 d mn ↔
      ∀ α : Fin c →₀ ℕ, p.coeff α ≠ 0 →
        α.sum (fun _ k ↦ k) = (ofLex mn).2 ∧
        α.sum (fun i k ↦ k * d i) ≤ (ofLex mn).1 ∧
        p.coeff α ∈ 𝒜 ((ofLex mn).1 - α.sum (fun i k ↦ k * d i)) :=
  Iff.rfl

/-- A monomial `monomial α r` belongs to `mvPolyBigrade 𝒜 d (toLex (w, n))` when `α` has total
degree `n`, weighted degree `≤ w`, and `r ∈ 𝒜 (w - weightedDeg α)`. -/
theorem monomial_mem_mvPolyBigrade {𝒜 : ℕ → σ} {d : Fin c → ℕ} {α : Fin c →₀ ℕ} {r : R}
    {w n : ℕ} (htot : α.sum (fun _ k ↦ k) = n) (hwt : α.sum (fun i k ↦ k * d i) ≤ w)
    (hr : r ∈ 𝒜 (w - α.sum (fun i k ↦ k * d i))) :
    MvPolynomial.monomial α r ∈ mvPolyBigrade 𝒜 d (toLex (w, n)) := by
  classical
  intro β hβ
  rw [MvPolynomial.coeff_monomial] at hβ ⊢
  split_ifs at hβ with hαβ
  · subst hαβ
    simp only [ofLex_toLex, ↓reduceIte]
    exact ⟨htot, hwt, hr⟩
  · exact absurd rfl hβ

/-- A constant polynomial `C x` with `x ∈ 𝒜 s` has bidegree `(s, 0)`. -/
theorem C_mem_mvPolyBigrade {𝒜 : ℕ → σ} {d : Fin c → ℕ} {s : ℕ} {x : R} (hx : x ∈ 𝒜 s) :
    MvPolynomial.C x ∈ mvPolyBigrade 𝒜 d (toLex (s, 0)) := by
  rw [MvPolynomial.C_apply]
  exact monomial_mem_mvPolyBigrade (by simp) (by simp) (by simpa using hx)

/-- The `i`-th indeterminate `X i` has bidegree `(d i, 1)`. -/
theorem X_mem_mvPolyBigrade {𝒜 : ℕ → σ} [SetLike.GradedOne 𝒜] {d : Fin c → ℕ} (i : Fin c) :
    (MvPolynomial.X i : MvPolynomial (Fin c) R) ∈ mvPolyBigrade 𝒜 d (toLex (d i, 1)) := by
  rw [MvPolynomial.X]
  refine monomial_mem_mvPolyBigrade ?_ ?_ ?_
  · simp [Finsupp.sum_single_index]
  · simp [Finsupp.sum_single_index]
  · simp only [Finsupp.sum_single_index, zero_mul, one_mul, Nat.sub_self]
    exact SetLike.GradedOne.one_mem

private theorem finsupp_sum_total_add (α β : Fin c →₀ ℕ) :
    (α + β).sum (fun _ k ↦ k) = α.sum (fun _ k ↦ k) + β.sum (fun _ k ↦ k) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem finsupp_sum_weight_add (d : Fin c → ℕ) (α β : Fin c →₀ ℕ) :
    (α + β).sum (fun i k ↦ k * d i) =
      α.sum (fun i k ↦ k * d i) + β.sum (fun i k ↦ k * d i) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- The `Lex (ℕ × ℕ)`-bigraded components `mvPolyBigrade 𝒜 d` form a graded monoid. -/
instance instSetLikeGradedMonoidMvPolyBigrade {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜]
    {d : Fin c → ℕ} : SetLike.GradedMonoid (mvPolyBigrade 𝒜 d) where
  one_mem := by
    have h0 : (0 : Lex (ℕ × ℕ)) = toLex (0, 0) := rfl
    rw [h0, ← MvPolynomial.C_1]
    exact C_mem_mvPolyBigrade SetLike.GradedOne.one_mem
  mul_mem {mn₁ mn₂ p q} hp hq := by
    classical
    intro α hα
    rw [MvPolynomial.coeff_mul] at hα ⊢
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have hsum_eq : x₀.1 + x₀.2 = α := Finset.mem_antidiagonal.mp hx₀_mem
    have hp₀ : p.coeff x₀.1 ≠ 0 := left_ne_zero_of_mul hx₀_ne
    have hq₀ : q.coeff x₀.2 ≠ 0 := right_ne_zero_of_mul hx₀_ne
    obtain ⟨hp1, hp2, _⟩ := hp x₀.1 hp₀
    obtain ⟨hq1, hq2, _⟩ := hq x₀.2 hq₀
    have htot : α.sum (fun _ k ↦ k) = (ofLex (mn₁ + mn₂)).2 := by
      rw [← hsum_eq, finsupp_sum_total_add, hp1, hq1]
      rfl
    have hwt : α.sum (fun i k ↦ k * d i) ≤ (ofLex (mn₁ + mn₂)).1 := by
      rw [← hsum_eq, finsupp_sum_weight_add]
      exact Nat.add_le_add hp2 hq2
    refine ⟨htot, hwt, ?_⟩
    refine sum_mem fun x hx ↦ ?_
    by_cases hpx : p.coeff x.1 = 0
    · simp [hpx]
    · by_cases hqx : q.coeff x.2 = 0
      · simp [hqx]
      · obtain ⟨_, hpx2, hpx3⟩ := hp x.1 hpx
        obtain ⟨_, hqx2, hqx3⟩ := hq x.2 hqx
        have hadd_eq : x.1 + x.2 = α := Finset.mem_antidiagonal.mp hx
        have hwt_split : α.sum (fun i k ↦ k * d i) =
            x.1.sum (fun i k ↦ k * d i) + x.2.sum (fun i k ↦ k * d i) := by
          rw [← hadd_eq, finsupp_sum_weight_add]
        have hsub : ((ofLex mn₁).1 - x.1.sum (fun i k ↦ k * d i)) +
            ((ofLex mn₂).1 - x.2.sum (fun i k ↦ k * d i)) =
            (ofLex (mn₁ + mn₂)).1 - α.sum (fun i k ↦ k * d i) := by
          have hfst : (ofLex (mn₁ + mn₂)).1 = (ofLex mn₁).1 + (ofLex mn₂).1 := rfl
          omega
        rw [← hsub]
        exact SetLike.GradedMul.mul_mem hpx3 hqx3

/-- Powers of the `i`-th indeterminate `X i` have bidegree `(n * d i, n)`. -/
theorem X_pow_mem_mvPolyBigrade {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {d : Fin c → ℕ}
    (i : Fin c) (n : ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin c) R) ^ n ∈
      mvPolyBigrade 𝒜 d (toLex (n * d i, n)) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    change (1 : MvPolynomial (Fin c) R) ∈ mvPolyBigrade 𝒜 d 0
    exact SetLike.GradedOne.one_mem
  | succ k ih =>
    rw [pow_succ]
    have hmul := SetLike.GradedMul.mul_mem ih (X_mem_mvPolyBigrade (𝒜 := 𝒜) (d := d) i)
    have hidx : toLex (k * d i, k) + toLex (d i, 1) = toLex ((k + 1) * d i, k + 1) := by
      change toLex (k * d i + d i, k + 1) = toLex ((k + 1) * d i, k + 1)
      rw [Nat.add_mul, one_mul]
    rwa [hidx] at hmul

private theorem directSum_of_eq_of_eq {ι : Type*} [DecidableEq ι] {M σM : Type*}
    [AddCommMonoid M] [SetLike σM M] [AddSubmonoidClass σM M] {ℳ : ι → σM}
    {i j : ι} (hij : i = j) {x : ℳ i} {y : ℳ j} (hxy : (x : M) = (y : M)) :
    DirectSum.of (fun k ↦ ℳ k) i x = DirectSum.of (fun k ↦ ℳ k) j y := by
  subst hij
  congr 1
  exact Subtype.ext hxy

private noncomputable def monomialDecompose (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]
    (d : Fin c → ℕ) (α : Fin c →₀ ℕ) :
    R →+ (⨁ mn : Lex (ℕ × ℕ), mvPolyBigrade 𝒜 d mn) :=
  (DirectSum.toAddMonoid fun s : ℕ ↦
    { toFun := fun x : 𝒜 s ↦
        DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn)
          (toLex (α.sum (fun i k ↦ k * d i) + s, α.sum (fun _ k ↦ k)))
          ⟨MvPolynomial.monomial α (x : R),
            monomial_mem_mvPolyBigrade rfl (Nat.le_add_right _ _) (by simp)⟩
      map_zero' := by
        convert map_zero (DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn)
          (toLex (α.sum (fun i k ↦ k * d i) + s, α.sum (fun _ k ↦ k))))
        ext; simp
      map_add' := fun x y ↦ by rw [← map_add]; congr 1; ext; simp [map_add] }).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

private theorem coe_monomialDecompose (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]
    (d : Fin c → ℕ) (α : Fin c →₀ ℕ) (r : R) :
    DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d) (monomialDecompose 𝒜 d α r) =
      MvPolynomial.monomial α r := by
  have hcomp :
      (DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d)).comp (monomialDecompose 𝒜 d α) =
      (MvPolynomial.monomial α).toAddMonoidHom.comp
        ((DirectSum.coeAddMonoidHom 𝒜).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom) := by
    rw [monomialDecompose, ← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc]
    congr 1
    apply DirectSum.addHom_ext
    intro s x; simp
  have hleft : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 r) = r :=
    DirectSum.Decomposition.left_inv r
  simpa [DirectSum.decomposeAddEquiv_apply, hleft] using DFunLike.congr_fun hcomp r

private noncomputable def mvPolyDecomposeHom (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]
    (d : Fin c → ℕ) :
    MvPolynomial (Fin c) R →+ (⨁ mn : Lex (ℕ × ℕ), mvPolyBigrade 𝒜 d mn) where
  toFun p := ∑ α ∈ p.support, monomialDecompose 𝒜 d α (p.coeff α)
  map_zero' := by simp
  map_add' p q := by
    classical
    let S := p.support ∪ q.support
    have hsub : ∀ f : MvPolynomial (Fin c) R, f.support ⊆ S →
        ∑ α ∈ f.support, monomialDecompose 𝒜 d α (f.coeff α) =
          ∑ α ∈ S, monomialDecompose 𝒜 d α (f.coeff α) := fun f hf ↦
      Finset.sum_subset hf fun α _ hα ↦ by
        rw [not_not.mp (MvPolynomial.mem_support_iff.not.mp hα), map_zero]
    rw [hsub (p + q) MvPolynomial.support_add, hsub p Finset.subset_union_left,
      hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hadd : (p + q).coeff α = p.coeff α + q.coeff α := by simp
    rw [hadd, map_add]

private theorem mvPolyDecomposeHom_of_mem (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]
    (d : Fin c → ℕ) {mn : Lex (ℕ × ℕ)} {p : MvPolynomial (Fin c) R}
    (hp : p ∈ mvPolyBigrade 𝒜 d mn) :
    mvPolyDecomposeHom 𝒜 d p = DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn ⟨p, hp⟩ := by
  classical
  change ∑ α ∈ p.support, monomialDecompose 𝒜 d α (p.coeff α) =
    DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn ⟨p, hp⟩
  have hmem_mon : ∀ α ∈ p.support, MvPolynomial.monomial α (p.coeff α) ∈ mvPolyBigrade 𝒜 d mn := by
    intro α hα
    obtain ⟨htot, hwt, hcoeff⟩ := hp α (MvPolynomial.mem_support_iff.mp hα)
    exact monomial_mem_mvPolyBigrade htot hwt hcoeff
  have hterm : ∀ α : Fin c →₀ ℕ, (hα : α ∈ p.support) →
      monomialDecompose 𝒜 d α (p.coeff α) =
        DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn
          ⟨MvPolynomial.monomial α (p.coeff α), hmem_mon α hα⟩ := by
    intro α hα
    obtain ⟨htot, hwt, hcoeff⟩ := hp α (MvPolynomial.mem_support_iff.mp hα)
    unfold monomialDecompose
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      DirectSum.decomposeAddEquiv_apply]
    rw [DirectSum.decompose_of_mem 𝒜 hcoeff, DirectSum.toAddMonoid_of]
    refine directSum_of_eq_of_eq ?_ rfl
    rw [Nat.add_sub_of_le hwt, htot]; rfl
  rw [← Finset.sum_attach p.support (fun α ↦ monomialDecompose 𝒜 d α (p.coeff α))]
  have hcongr : (∑ α ∈ p.support.attach, monomialDecompose 𝒜 d α.1 (p.coeff α.1)) =
      ∑ α ∈ p.support.attach,
        DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn
          ⟨MvPolynomial.monomial α.1 (p.coeff α.1), hmem_mon α.1 α.2⟩ :=
    Finset.sum_congr rfl fun α _ ↦ hterm α.1 α.2
  rw [hcongr, ← map_sum]
  congr 1
  apply Subtype.ext
  change (mvPolyBigrade 𝒜 d mn).subtype
      (∑ x ∈ p.support.attach,
        (⟨MvPolynomial.monomial x.1 (p.coeff x.1), hmem_mon x.1 x.2⟩ : mvPolyBigrade 𝒜 d mn)) = p
  rw [map_sum]
  change (∑ α ∈ p.support.attach, MvPolynomial.monomial α.1 (p.coeff α.1)) = p
  rw [Finset.sum_attach p.support (fun α ↦ MvPolynomial.monomial α (p.coeff α))]
  exact (MvPolynomial.as_sum p).symm

/-- Direct-sum decomposition of `MvPolynomial (Fin c) R` into the bigraded pieces
`mvPolyBigrade 𝒜 d`. -/
noncomputable instance instDirectSumDecompositionMvPolyBigrade {𝒜 : ℕ → σ}
    [DirectSum.Decomposition 𝒜] {d : Fin c → ℕ} :
    DirectSum.Decomposition (mvPolyBigrade 𝒜 d) where
  decompose' p :=
    ∑ α ∈ p.support,
      DirectSum.toAddMonoid (fun s : ℕ ↦
        { toFun := fun x : 𝒜 s ↦
            DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn)
              (toLex (α.sum (fun i k ↦ k * d i) + s, α.sum (fun _ k ↦ k)))
              ⟨MvPolynomial.monomial α (x : R),
                monomial_mem_mvPolyBigrade rfl (Nat.le_add_right _ _) (by simp)⟩
          map_zero' := by
            convert map_zero (DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn)
              (toLex (α.sum (fun i k ↦ k * d i) + s, α.sum (fun _ k ↦ k))))
            ext; simp
          map_add' := fun x y ↦ by rw [← map_add]; congr 1; ext; simp [map_add] })
        (DirectSum.decompose 𝒜 (p.coeff α))
  left_inv p := by
    change DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d)
        (∑ α ∈ p.support, monomialDecompose 𝒜 d α (p.coeff α)) = p
    rw [map_sum]
    conv_lhs => arg 2; ext α; rw [coe_monomialDecompose]
    exact (MvPolynomial.as_sum p).symm
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero =>
      change mvPolyDecomposeHom 𝒜 d (DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d) 0) = 0
      simp
    | of mn x =>
      change mvPolyDecomposeHom 𝒜 d (DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d)
        (DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn x)) =
        DirectSum.of (fun mn ↦ mvPolyBigrade 𝒜 d mn) mn x
      rw [DirectSum.coeAddMonoidHom_of]
      exact mvPolyDecomposeHom_of_mem 𝒜 d x.2
    | add z₁ z₂ ih₁ ih₂ =>
      change mvPolyDecomposeHom 𝒜 d
        (DirectSum.coeAddMonoidHom (mvPolyBigrade 𝒜 d) (z₁ + z₂)) = z₁ + z₂
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂

/-- The `Lex (ℕ × ℕ)`-bigraded ring structure on `MvPolynomial (Fin c) R`. -/
noncomputable instance instGradedRingMvPolyBigrade {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : Fin c → ℕ} :
    GradedRing (mvPolyBigrade 𝒜 d) where

end BigradedMvPolynomial

/-! ### Bihomogeneous prime minimum degree lemma -/

section PrimeMinDeg

variable {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] {c : ℕ}

private theorem monomial_eq_X_mul_of_pos {α : Fin c →₀ ℕ} {i : Fin c} (hi : 0 < α i) (r : R) :
    MvPolynomial.monomial α r =
      MvPolynomial.X i * MvPolynomial.monomial (α - Finsupp.single i 1) r := by
  classical
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hα : α = Finsupp.single i 1 + (α - Finsupp.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_tsub,
        Pi.sub_apply]
      omega
    · simp [Ne.symm hj]
  rw [← hα]

private theorem exists_pos_of_sum_pos {α : Fin c →₀ ℕ} (h : 0 < α.sum (fun _ k ↦ k)) :
    ∃ i : Fin c, 0 < α i := by
  by_contra hall
  push Not at hall
  have hzero : α = 0 := by
    ext i
    exact Nat.eq_zero_of_le_zero (hall i)
  simp [hzero] at h

/-- If an ideal `P` contains every variable `X i`, then every bigraded element of positive second
degree lies in `P`. -/
theorem mem_ideal_of_forall_X_mem {𝒜 : ℕ → σ} {d : Fin c → ℕ}
    {P : Ideal (MvPolynomial (Fin c) R)} (hX : ∀ i : Fin c, MvPolynomial.X i ∈ P)
    {w n : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin c) R}
    (hp : p ∈ mvPolyBigrade 𝒜 d (toLex (w, n))) : p ∈ P := by
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem P fun α hα ↦ ?_
  obtain ⟨htot, _, _⟩ := hp α (MvPolynomial.mem_support_iff.mp hα)
  have hpos : 0 < α.sum (fun _ k ↦ k) := by
    rw [htot]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  obtain ⟨i, hi⟩ := exists_pos_of_sum_pos hpos
  rw [monomial_eq_X_mul_of_pos hi]
  exact P.mul_mem_right _ (hX i)

/-- If every variable `X i` outside `P` has weight `≥ d₀`, then every bigraded element of bidegree
`(w, n)` with `w < d₀ * n` lies in `P`. -/
theorem mem_ideal_of_lt_mul_of_le_weight {𝒜 : ℕ → σ} {d : Fin c → ℕ}
    {P : Ideal (MvPolynomial (Fin c) R)} {d₀ : ℕ}
    (hd₀ : ∀ i : Fin c, MvPolynomial.X i ∉ P → d₀ ≤ d i)
    {w n : ℕ} (hw : w < d₀ * n) {p : MvPolynomial (Fin c) R}
    (hp : p ∈ mvPolyBigrade 𝒜 d (toLex (w, n))) : p ∈ P := by
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem P fun α hα ↦ ?_
  obtain ⟨htot, hwt, _⟩ := hp α (MvPolynomial.mem_support_iff.mp hα)
  simp only [ofLex_toLex] at htot hwt
  by_cases hbad : ∃ j : Fin c, 0 < α j ∧ MvPolynomial.X j ∈ P
  · obtain ⟨j, hj_pos, hj_mem⟩ := hbad
    rw [monomial_eq_X_mul_of_pos hj_pos]
    exact P.mul_mem_right _ hj_mem
  · exfalso
    push Not at hbad
    have hge : d₀ * n ≤ w := by
      calc d₀ * n
          = d₀ * α.sum (fun _ k ↦ k) := by rw [htot]
        _ = ∑ j ∈ α.support, d₀ * α j := by rw [Finsupp.sum, Finset.mul_sum]
        _ ≤ ∑ j ∈ α.support, d j * α j := by
            refine Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right (α j) ?_
            exact hd₀ j (hbad j (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)))
        _ = α.sum (fun j k ↦ k * d j) := by
            rw [Finsupp.sum]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ ≤ w := hwt
    exact not_lt_of_ge hge hw

/-- Minimum bidegree characterization for a prime ideal `P` of `MvPolynomial (Fin c) R`.
If `P` contains every variable `X i`, then `P` contains every bigraded element of positive second
degree. Otherwise, there exists a variable `X i₀ ∉ P` of minimum weight `d i₀` among variables
outside `P`, and for every `n : ℕ` the minimum first degree `w` for which
`mvPolyBigrade 𝒜 d (toLex (w, n))` is not contained in `P` is `d i₀ * n`. -/
theorem prime_minDeg_eq {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {d : Fin c → ℕ}
    {P : Ideal (MvPolynomial (Fin c) R)} (hP : P.IsPrime) :
    ((∀ i : Fin c, MvPolynomial.X i ∈ P) →
      ∀ w n : ℕ, 1 ≤ n → ∀ p ∈ mvPolyBigrade 𝒜 d (toLex (w, n)), p ∈ P) ∧
    ((∃ i : Fin c, MvPolynomial.X i ∉ P) →
      ∃ i₀ : Fin c, MvPolynomial.X i₀ ∉ P ∧
        (∀ i : Fin c, MvPolynomial.X i ∉ P → d i₀ ≤ d i) ∧
        ∀ n : ℕ,
          (∃ p ∈ mvPolyBigrade 𝒜 d (toLex (d i₀ * n, n)), p ∉ P) ∧
          (∀ w < d i₀ * n, ∀ p ∈ mvPolyBigrade 𝒜 d (toLex (w, n)), p ∈ P)) := by
  classical
  refine ⟨fun hX w n hn p hp ↦ mem_ideal_of_forall_X_mem hX hn hp, fun hex ↦ ?_⟩
  let S := Finset.univ.filter fun i : Fin c ↦ MvPolynomial.X i ∉ P
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS d
  have hXi₀ : MvPolynomial.X i₀ ∉ P := (Finset.mem_filter.mp hi₀_mem).2
  have hmin : ∀ i : Fin c, MvPolynomial.X i ∉ P → d i₀ ≤ d i := fun i hi ↦ by
    rw [← hi₀_eq]
    exact Finset.inf'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  refine ⟨i₀, hXi₀, hmin, fun n ↦ ⟨?_, fun w hw p hp ↦
    mem_ideal_of_lt_mul_of_le_weight hmin hw hp⟩⟩
  refine ⟨(MvPolynomial.X i₀ : MvPolynomial (Fin c) R) ^ n, ?_, ?_⟩
  · rw [mul_comm]
    exact X_pow_mem_mvPolyBigrade i₀ n
  · exact fun hpow ↦ hXi₀ (by
      cases n with
      | zero => exact absurd ((Ideal.eq_top_iff_one P).mpr (by simpa using hpow)) hP.ne_top
      | succ k => exact hP.mem_of_pow_mem (k + 1) hpow)

end PrimeMinDeg

/-! ### Eventual linearity of minimum degree -/

section EventualLinearity

/-- For any finitely generated bigraded module `U` over the bigraded polynomial ring
`MvPolynomial (Fin c) R` (with `R` an `ℕ`-graded commutative Noetherian ring), if the `n`-th
graded slice `⋃ w, ℳ_{(w, n)}` is nonzero for all sufficiently large `n`, then the minimum first
degree `w` with `ℳ_{(w, n)} ≠ 0` is eventually linear in `n` with leading coefficient equal to one
of the variable weights `d i`. -/
theorem exists_eventually_linear_minDeg {R σ σU U : Type*}
    [CommRing R] [IsNoetherianRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    {c : ℕ} (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : Fin c → ℕ)
    [AddCommGroup U] [Module (MvPolynomial (Fin c) R) U]
    [Module.Finite (MvPolynomial (Fin c) R) U]
    [SetLike σU U] [AddSubmonoidClass σU U]
    (ℳ : Lex (ℕ × ℕ) → σU) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (mvPolyBigrade 𝒜 d) ℳ]
    (h_nonempty : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ w : ℕ, ∃ u ∈ ℳ (toLex (w, n)), u ≠ 0) :
    ∃ (i : Fin c) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      ({ w : ℕ | ∃ u ∈ ℳ (toLex (w, n)), u ≠ 0 }).Nonempty ∧
      ((sInf { w : ℕ | ∃ u ∈ ℳ (toLex (w, n)), u ≠ 0 } : ℕ) : ℤ) = (d i : ℤ) * n + b := by
  classical
  obtain ⟨k, N_sub, deg_x, x, P, hN0, hNtop, hNhom, hx, hP, hPprop, hstep⟩ :=
    Submodule.exists_homogeneous_prime_filtration (mvPolyBigrade 𝒜 d) ℳ
  let a : Fin k → ℕ := fun j ↦ (ofLex (deg_x j)).1
  let bdeg : Fin k → ℕ := fun j ↦ (ofLex (deg_x j)).2
  let S : Fin k → Finset (Fin c) :=
    fun j ↦ Finset.univ.filter fun i : Fin c ↦ MvPolynomial.X i ∉ P j
  let J_active : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (S j).Nonempty
  let B_max : ℕ := Finset.univ.sup bdeg
  have hfilt : ∀ w n : ℕ,
      (∃ u ∈ ℳ (toLex (w, n)), u ≠ 0) ↔
        ∃ j : Fin k, ∃ mw mn : ℕ, mw + a j = w ∧ mn + bdeg j = n ∧
          ∃ r ∈ mvPolyBigrade 𝒜 d (toLex (mw, mn)), r ∉ P j := by
    intro w n
    rw [Submodule.exists_ne_zero_in_grade_iff_of_filtration
      (𝒜 := mvPolyBigrade 𝒜 d) hN0 hNtop hNhom hx hP hstep]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, m, hm, r, hrm, hrP⟩
      exact ⟨j, (ofLex m).1, (ofLex m).2, congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).1) hm,
        congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).2) hm, r, hrm, hrP⟩
    · rintro ⟨j, mw, mn, hmw, hmn, r, hrm, hrP⟩
      exact ⟨j, toLex (mw, mn), ofLex.injective (Prod.ext hmw hmn), r, hrm, hrP⟩
  have hactive_of_pos : ∀ {j : Fin k} {mw mn : ℕ} {r : MvPolynomial (Fin c) R},
      1 ≤ mn → r ∈ mvPolyBigrade 𝒜 d (toLex (mw, mn)) → r ∉ P j → (S j).Nonempty := by
    intro j mw mn r hmn hrm hrP
    by_contra hSj
    have hX : ∀ i : Fin c, MvPolynomial.X i ∈ P j := fun i ↦ by
      by_contra hi; exact hSj ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact hrP (mem_ideal_of_forall_X_mem hX hmn hrm)
  have hJ_nonempty : J_active.Nonempty := by
    obtain ⟨N₀, hN₀⟩ := h_nonempty
    let n := max N₀ (B_max + 1)
    obtain ⟨w, u, hu_mem, hu_ne⟩ := hN₀ n (le_max_left _ _)
    obtain ⟨j, mw, mn, _, hmn, r, hrm, hrP⟩ := (hfilt w n).mp ⟨u, hu_mem, hu_ne⟩
    have hb_le : bdeg j ≤ B_max := Finset.le_sup (Finset.mem_univ j)
    have hmn_pos : 1 ≤ mn := by have : B_max + 1 ≤ n := le_max_right _ _; omega
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hactive_of_pos hmn_pos hrm hrP⟩⟩
  let slope : Fin k → ℕ := fun j ↦ if h : (S j).Nonempty then (S j).inf' h d else 0
  let intercept : Fin k → ℤ := fun j ↦ (a j : ℤ) - (slope j : ℤ) * (bdeg j : ℤ)
  let key : Fin k → Lex (ℕ × ℤ) := fun j ↦ toLex (slope j, intercept j)
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := J_active.exists_min_image key hJ_nonempty
  have hSj₀ : (S j₀).Nonempty := (Finset.mem_filter.mp hj₀_mem).2
  have hslope₀ : slope j₀ = (S j₀).inf' hSj₀ d := by simp [slope, hSj₀]
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hSj₀ d
  have hdi₀ : d i₀ = slope j₀ := by rw [hslope₀, hi₀_eq]
  have hXi₀ : MvPolynomial.X i₀ ∉ P j₀ := (Finset.mem_filter.mp hi₀_mem).2
  let N : ℕ := max (B_max + 1)
    (J_active.sup fun j ↦ Int.toNat (intercept j₀ - intercept j))
  refine ⟨i₀, intercept j₀, N, fun n hn ↦ ?_⟩
  let W : Set ℕ := { w : ℕ | ∃ u ∈ ℳ (toLex (w, n)), u ≠ 0 }
  have hn_B : B_max + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hlin : ∀ j : Fin k, ((a j + slope j * (n - bdeg j) : ℕ) : ℤ) =
      (slope j : ℤ) * n + intercept j := fun j ↦ by
    have hbj : bdeg j ≤ n := by have : bdeg j ≤ B_max := Finset.le_sup (Finset.mem_univ j); omega
    simp only [intercept, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub hbj]
    ring
  let w₀ : ℕ := a j₀ + slope j₀ * (n - bdeg j₀)
  have hw₀_int : (w₀ : ℤ) = (d i₀ : ℤ) * n + intercept j₀ := by rw [hlin j₀, hdi₀]
  have hw₀_mem : w₀ ∈ W := by
    change ∃ u ∈ ℳ (toLex (w₀, n)), u ≠ 0
    rw [hfilt w₀ n]
    have hb₀_le : bdeg j₀ ≤ n := by
      have : bdeg j₀ ≤ B_max := Finset.le_sup (Finset.mem_univ j₀); omega
    obtain ⟨i₁, _, hi₁_min, hi₁_spec⟩ :=
      (prime_minDeg_eq (𝒜 := 𝒜) (d := d) (hPprop j₀).1).2 ⟨i₀, hXi₀⟩
    have hdi₁ : d i₁ = slope j₀ := le_antisymm
      (by rw [← hdi₀]; exact hi₁_min i₀ hXi₀)
      (by rw [hslope₀]; exact Finset.inf'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, ‹_›⟩))
    obtain ⟨r, hrm, hrP⟩ := (hi₁_spec (n - bdeg j₀)).1
    exact ⟨j₀, slope j₀ * (n - bdeg j₀), n - bdeg j₀, by omega, Nat.sub_add_cancel hb₀_le,
      r, by rwa [← hdi₁], hrP⟩
  have hW_ge : ∀ w ∈ W, w₀ ≤ w := by
    intro w hw
    obtain ⟨j, mw, mn, hmw, hmn, r, hrm, hrP⟩ := (hfilt w n).mp hw
    have hbj_le : bdeg j ≤ B_max := Finset.le_sup (Finset.mem_univ j)
    have hSj : (S j).Nonempty := hactive_of_pos (by omega) hrm hrP
    have hj_act : j ∈ J_active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hSj⟩
    have hslope_j : slope j = (S j).inf' hSj d := by simp [slope, hSj]
    have hmw_ge : slope j * mn ≤ mw := by
      by_contra hlt; push Not at hlt
      have hd_le : ∀ i : Fin c, MvPolynomial.X i ∉ P j → slope j ≤ d i := fun i hi ↦ by
        rw [hslope_j]; exact Finset.inf'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact hrP (mem_ideal_of_lt_mul_of_le_weight hd_le hlt hrm)
    have hw_ge_j : a j + slope j * (n - bdeg j) ≤ w := by
      have : mn = n - bdeg j := by omega
      rw [← this]; omega
    have hcmp : (slope j₀ : ℤ) * n + intercept j₀ ≤ (slope j : ℤ) * n + intercept j := by
      have hkey : key j₀ ≤ key j := hj₀_min j hj_act
      rw [Prod.Lex.le_iff] at hkey; simp only [key, ofLex_toLex] at hkey
      rcases hkey with hlt | ⟨heq, hle⟩
      · have hn_gap : (Int.toNat (intercept j₀ - intercept j) : ℤ) ≤ n := by
          exact_mod_cast le_trans
            (Finset.le_sup (f := fun j ↦ Int.toNat (intercept j₀ - intercept j)) hj_act)
            (le_trans (le_max_right _ _) hn)
        have hgap : intercept j₀ - intercept j ≤ (n : ℤ) := le_trans (Int.self_le_toNat _) hn_gap
        have hmul : (1 : ℤ) * (n : ℤ) ≤ ((slope j : ℤ) - (slope j₀ : ℤ)) * (n : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
        linarith
      · rw [heq]; linarith
    have hw₀_le_int : (w₀ : ℤ) ≤ (w : ℤ) := calc
      (w₀ : ℤ) = (slope j₀ : ℤ) * n + intercept j₀ := by rw [hw₀_int, hdi₀]
      _ ≤ (slope j : ℤ) * n + intercept j := hcmp
      _ = ((a j + slope j * (n - bdeg j) : ℕ) : ℤ) := (hlin j).symm
      _ ≤ (w : ℤ) := by exact_mod_cast hw_ge_j
    exact_mod_cast hw₀_le_int
  have hsInf : sInf W = w₀ :=
    le_antisymm (Nat.sInf_le hw₀_mem) (le_csInf ⟨w₀, hw₀_mem⟩ hW_ge)
  exact ⟨⟨w₀, hw₀_mem⟩, by rw [hsInf, hw₀_int]⟩

end EventualLinearity

end Papers.arxiv_2401_00022

end
