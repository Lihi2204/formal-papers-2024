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
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Complex.Basic

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Mode Wigner Algebra and Fock Space Representation

Abstract defining relations of the single-mode Wigner (parity-deformed oscillator) algebra
(`IsSingleModeWigner`) and its canonical Fock space realization on `Fock1 := ℕ →₀ ℂ`.

## Main declarations

* `Papers.«arxiv-2407.12157».IsSingleModeWigner`: defining commutator and anticommutator
  relations `[a, a†] = 1 + 2νR`, `[N, a†] = a†`, `[N, a] = -a`, `R^2 = 1`, `{R, a} = 0`,
  `{a†, R} = 0`, `[N, R] = 0` in an associative unital algebra.
* `Papers.«arxiv-2407.12157».Fock1`, `fockKet`, `fockInner`, `fockInnerCore`: single-mode Fock
  space with orthonormal number basis `|n⟩` and Hermitian pairing.
* `Papers.«arxiv-2407.12157».fockDiag`, `fockA`, `fockAd`, `fockN`, `fockR`: diagonal,
  annihilation, creation, number, and reflection operators on `Fock1`.
* `Papers.«arxiv-2407.12157».fock_isSingleModeWigner`, `fockAd_mul_fockA_ket`,
  `fockInner_fockA_eq_fockAd`: full verification of the Wigner algebra relations,
  `a† a |n⟩ = [n]_ν |n⟩`, Hermiticity of `N` and `R`, and formal adjointness of `a` and `a†`
  for `-1 / 2 < ν`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v1`), Section 2 (eqs. (1)–(4),
`Walgebra` and Fock representation lines 158–174).
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial

section AbstractWigner

/-- Defining relations of the single-mode Wigner algebra with deformation parameter `ν : 𝕜` in a
`𝕜`-algebra `A`:
`[a, ad] = 1 + 2νR`, `[N, ad] = ad`, `[N, a] = -a`, `R^2 = 1`, `{R, a} = {ad, R} = 0`,
and `[N, R] = 0`. -/
structure IsSingleModeWigner {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (ν : 𝕜) (a ad N R : A) : Prop where
  comm_a_ad : a * ad - ad * a = 1 + (2 * ν) • R
  comm_N_ad : N * ad - ad * N = ad
  comm_N_a : N * a - a * N = -a
  R_sq : R * R = 1
  anticomm_R_a : R * a + a * R = 0
  anticomm_ad_R : ad * R + R * ad = 0
  comm_N_R : N * R - R * N = 0

/-- `R * ad = -(ad * R)` in a single-mode Wigner algebra. -/
theorem IsSingleModeWigner.R_mul_ad {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {ν : 𝕜} {a ad N R : A} (h : IsSingleModeWigner ν a ad N R) :
    R * ad = -(ad * R) :=
  eq_neg_of_add_eq_zero_right h.anticomm_ad_R

/-- `a * R = -(R * a)` in a single-mode Wigner algebra. -/
theorem IsSingleModeWigner.a_mul_R {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {ν : 𝕜} {a ad N R : A} (h : IsSingleModeWigner ν a ad N R) :
    a * R = -(R * a) :=
  eq_neg_of_add_eq_zero_right h.anticomm_R_a

/-- `IsSingleModeWigner` is preserved under algebra homomorphisms. -/
theorem IsSingleModeWigner.map {𝕜 A B : Type*} [CommRing 𝕜] [Ring A] [Ring B]
    [Algebra 𝕜 A] [Algebra 𝕜 B] {ν : 𝕜} {a ad N R : A}
    (h : IsSingleModeWigner ν a ad N R) (φ : A →ₐ[𝕜] B) :
    IsSingleModeWigner ν (φ a) (φ ad) (φ N) (φ R) where
  comm_a_ad := by
    rw [← map_mul, ← map_mul, ← map_sub, h.comm_a_ad, map_add, map_one, map_smul]
  comm_N_ad := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N_ad]
  comm_N_a := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N_a, map_neg]
  R_sq := by rw [← map_mul, h.R_sq, map_one]
  anticomm_R_a := by rw [← map_mul, ← map_mul, ← map_add, h.anticomm_R_a, map_zero]
  anticomm_ad_R := by rw [← map_mul, ← map_mul, ← map_add, h.anticomm_ad_R, map_zero]
  comm_N_R := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N_R, map_zero]

end AbstractWigner

section FockSpace

/-- Algebraic single-mode Fock space spanned by number states `|n⟩` (`n : ℕ`). -/
abbrev Fock1 : Type := ℕ →₀ ℂ

/-- The `n`-th Fock basis vector `|n⟩`. -/
noncomputable def fockKet (n : ℕ) : Fock1 := Finsupp.single n (1 : ℂ)

/-- Definitional unfolding of `fockKet`. -/
theorem fockKet_def (n : ℕ) : fockKet n = Finsupp.single n (1 : ℂ) := by rfl

/-- Evaluation of `fockKet n` at coordinate `m`. -/
@[simp, grind =]
theorem fockKet_apply (n m : ℕ) : fockKet n m = if n = m then 1 else 0 := by
  rw [fockKet_def, Finsupp.single_apply]

/-- Hermitian inner product `⟪u, v⟫` on `Fock1`, conjugate-linear in `u` and linear in `v`. -/
noncomputable def fockInner (u v : Fock1) : ℂ :=
  u.sum fun n c ↦ star c * v n

/-- Definitional unfolding of `fockInner`. -/
theorem fockInner_def (u v : Fock1) :
    fockInner u v = u.sum fun n c ↦ star c * v n := by rfl

/-- `fockInner` at `0` on the left. -/
@[simp]
theorem fockInner_zero_left (v : Fock1) : fockInner 0 v = 0 := by
  simp [fockInner_def]

/-- `fockInner` at `0` on the right. -/
@[simp]
theorem fockInner_zero_right (u : Fock1) : fockInner u 0 = 0 := by
  simp [fockInner_def]

/-- `fockInner` evaluated against `fockKet n` on the left extracts `v n`. -/
@[simp]
theorem fockInner_ket_left (n : ℕ) (v : Fock1) : fockInner (fockKet n) v = v n := by
  rw [fockInner_def, fockKet_def, Finsupp.sum_single_index] <;> simp

/-- `fockInner` evaluated against `fockKet n` on the right extracts `star (u n)`. -/
@[simp]
theorem fockInner_ket_right (u : Fock1) (n : ℕ) :
    fockInner u (fockKet n) = star (u n) := by
  rw [fockInner_def, Finsupp.sum]
  by_cases hn : n ∈ u.support
  · rw [Finset.sum_eq_single n]
    · simp [fockKet_apply]
    · intro m _ hm
      simp [fockKet_apply, hm.symm]
    · intro habs; exact absurd hn habs
  · have h0 : u n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [h0, star_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : m ≠ n := fun h ↦ hn (h ▸ hm)
    simp [fockKet_apply, hne.symm]

/-- Orthonormality of Fock number states `⟪|m⟩, |n⟩⟫ = δ_{mn}`. -/
theorem fockInner_ket_ket (m n : ℕ) :
    fockInner (fockKet m) (fockKet n) = if m = n then 1 else 0 := by
  simp [fockKet_apply]

/-- Additivity of `fockInner` in the left argument. -/
theorem fockInner_add_left (u₁ u₂ v : Fock1) :
    fockInner (u₁ + u₂) v = fockInner u₁ v + fockInner u₂ v := by
  simp only [fockInner_def]
  rw [Finsupp.sum_add_index'] <;> simp [add_mul]

/-- Conjugate-homogeneity of `fockInner` in the left argument. -/
theorem fockInner_smul_left (c : ℂ) (u v : Fock1) :
    fockInner (c • u) v = star c * fockInner u v := by
  simp only [fockInner_def]
  rw [Finsupp.sum_smul_index']
  · simp [Finsupp.mul_sum, mul_assoc]
  · simp

/-- Additivity of `fockInner` in the right argument. -/
theorem fockInner_add_right (u v₁ v₂ : Fock1) :
    fockInner u (v₁ + v₂) = fockInner u v₁ + fockInner u v₂ := by
  simp only [fockInner_def, Finsupp.coe_add, Pi.add_apply, mul_add, Finsupp.sum]
  rw [Finset.sum_add_distrib]

/-- Homogeneity of `fockInner` in the right argument. -/
theorem fockInner_smul_right (c : ℂ) (u v : Fock1) :
    fockInner u (c • v) = c * fockInner u v := by
  simp only [fockInner_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Conjugate-symmetry of `fockInner`. -/
theorem fockInner_conj_symm (u v : Fock1) :
    star (fockInner v u) = fockInner u v := by
  simp only [fockInner_def, Finsupp.sum]
  rw [star_sum]
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a) ?_ ?_ ?_ ?_
  · intro a _ hnz
    have h2 : u a ≠ 0 := by
      intro h; apply hnz; simp [h]
    exact Finsupp.mem_support_iff.mpr h2
  · intro a₁ _ _ a₂ _ _ h; exact h
  · intro b hb hnz
    refine ⟨b, Finsupp.mem_support_iff.mpr ?_, ?_, rfl⟩
    · intro hv; apply hnz; simp [hv]
    · intro h; apply hnz
      simp only [mul_eq_zero, star_eq_zero] at h
      rcases h with h | h
      · simp [h]
      · exact absurd h (Finsupp.mem_support_iff.mp hb)
  · intro a _ _
    simp [mul_comm]

private theorem complex_star_mul_self_re (z : ℂ) :
    (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem complex_star_mul_self_re_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  rw [complex_star_mul_self_re]
  positivity

/-- Nonnegativity of `re ⟪u, u⟫` on `Fock1`. -/
theorem fockInner_self_nonneg (u : Fock1) : 0 ≤ (fockInner u u).re := by
  rw [fockInner_def, Finsupp.sum, Complex.re_sum]
  exact Finset.sum_nonneg fun n _ ↦ complex_star_mul_self_re_nonneg (u n)

/-- Definiteness of `fockInner`: `⟪u, u⟫ = 0 ↔ u = 0`. -/
theorem fockInner_eq_zero_iff (u : Fock1) : fockInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext n
    have hre : (fockInner u u).re = 0 := by rw [h, Complex.zero_re]
    rw [fockInner_def, Finsupp.sum, Complex.re_sum] at hre
    by_cases hn : n ∈ u.support
    · have hterm : (star (u n) * u n).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ complex_star_mul_self_re_nonneg (u m)).mp
          hre n hn
      rw [complex_star_mul_self_re] at hterm
      have hre0 : (u n).re = 0 := by nlinarith [sq_nonneg (u n).re, sq_nonneg (u n).im]
      have him0 : (u n).im = 0 := by nlinarith [sq_nonneg (u n).re, sq_nonneg (u n).im]
      exact Complex.ext hre0 him0
    · exact Finsupp.notMem_support_iff.mp hn
  · rintro rfl; simp

/-- Bundled `InnerProductSpace.Core ℂ Fock1` witness (defined as a `def`, avoiding orphan
global instances on `ℕ →₀ ℂ`). -/
@[instance_reducible]
noncomputable def fockInnerCore : InnerProductSpace.Core ℂ Fock1 where
  inner := fockInner
  conj_inner_symm := fockInner_conj_symm
  re_inner_nonneg := fockInner_self_nonneg
  definite x h := (fockInner_eq_zero_iff x).mp h
  add_left := fockInner_add_left
  smul_left x y c := fockInner_smul_left c x y

/-- Diagonal linear operator on `Fock1` with eigenvalues `d : ℕ → ℂ`. -/
noncomputable def fockDiag (d : ℕ → ℂ) : Module.End ℂ Fock1 where
  toFun u := u.sum fun n c ↦ (c * d n) • Finsupp.single n 1
  map_add' u v := by
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
  map_smul' r u := by
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [mul_assoc]
    · simp

/-- Action of `fockDiag d` on the number state `|n⟩`. -/
@[simp]
theorem fockDiag_ket (d : ℕ → ℂ) (n : ℕ) :
    fockDiag d (fockKet n) = d n • fockKet n := by
  simp [fockDiag, fockKet_def, Finsupp.sum_single_index]

/-- Number operator `N` on `Fock1`, acting by `N |n⟩ = n |n⟩`. -/
noncomputable def fockN : Module.End ℂ Fock1 :=
  fockDiag (fun n ↦ (n : ℂ))

/-- Definitional unfolding of `fockN`. -/
theorem fockN_def : fockN = fockDiag (fun n ↦ (n : ℂ)) := by rfl

/-- Action of `fockN` on the number state `|n⟩`. -/
@[simp]
theorem fockN_ket (n : ℕ) : fockN (fockKet n) = (n : ℂ) • fockKet n :=
  fockDiag_ket _ n

/-- Reflection (parity) operator `R = (-1)^N` on `Fock1`, acting by `R |n⟩ = (-1)^n |n⟩`. -/
noncomputable def fockR : Module.End ℂ Fock1 :=
  fockDiag (fun n ↦ (-1 : ℂ) ^ n)

/-- Definitional unfolding of `fockR`. -/
theorem fockR_def : fockR = fockDiag (fun n ↦ (-1 : ℂ) ^ n) := by rfl

/-- Action of `fockR` on the number state `|n⟩`. -/
@[simp]
theorem fockR_ket (n : ℕ) : fockR (fockKet n) = (-1 : ℂ) ^ n • fockKet n :=
  fockDiag_ket _ n

/-- Involution property `R^2 = I` on `Fock1`. -/
theorem fockR_mul_self : fockR * fockR = 1 := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = u.sum fun n c ↦ c • fockKet n := by
    calc
      u = u.sum fun n c ↦ Finsupp.single n c := (Finsupp.sum_single u).symm
      _ = u.sum fun n c ↦ c • fockKet n := by
        congr 1; ext n c
        rw [fockKet_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [Finsupp.sum, map_sum, map_smul, mul_apply_eq_comp, one_apply_eq_self, fockR_ket,
    smul_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Annihilation operator `a` on `Fock1`, acting by `a |n⟩ = √[n]_ν |n - 1⟩` and `a |0⟩ = 0`. -/
noncomputable def fockA (ν : ℝ) : Module.End ℂ Fock1 where
  toFun u := u.sum fun n c ↦
    (c * (Real.sqrt (dunklGamma ν n) : ℂ)) • Finsupp.single (n - 1) 1
  map_add' u v := by
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
  map_smul' r u := by
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [mul_assoc]
    · simp

/-- Definitional unfolding of `fockA`. -/
theorem fockA_def (ν : ℝ) :
    fockA ν =
      { toFun := fun u ↦ u.sum fun n c ↦
          (c * (Real.sqrt (dunklGamma ν n) : ℂ)) • Finsupp.single (n - 1) 1
        map_add' := fun u v ↦ by rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
        map_smul' := fun r u ↦ by
          rw [Finsupp.sum_smul_index']
          · rw [Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp [mul_assoc]
          · simp } := by rfl

/-- Ground state condition `a |0⟩ = 0`. -/
theorem fockA_ket_zero (ν : ℝ) : fockA ν (fockKet 0) = 0 := by
  simp [fockA_def, fockKet_def, Finsupp.sum_single_index]

/-- Action of `fockA ν` on `|n⟩`: `a |n⟩ = √[n]_ν |n - 1⟩`. -/
@[simp]
theorem fockA_ket (ν : ℝ) (n : ℕ) :
    fockA ν (fockKet n) = (Real.sqrt (dunklGamma ν n) : ℂ) • fockKet (n - 1) := by
  simp [fockA_def, fockKet_def, Finsupp.sum_single_index]

/-- Creation operator `a†` on `Fock1`, acting by `a† |n⟩ = √[n + 1]_ν |n + 1⟩`. -/
noncomputable def fockAd (ν : ℝ) : Module.End ℂ Fock1 where
  toFun u := u.sum fun n c ↦
    (c * (Real.sqrt (dunklGamma ν (n + 1)) : ℂ)) • Finsupp.single (n + 1) 1
  map_add' u v := by
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
  map_smul' r u := by
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [mul_assoc]
    · simp

/-- Definitional unfolding of `fockAd`. -/
theorem fockAd_def (ν : ℝ) :
    fockAd ν =
      { toFun := fun u ↦ u.sum fun n c ↦
          (c * (Real.sqrt (dunklGamma ν (n + 1)) : ℂ)) • Finsupp.single (n + 1) 1
        map_add' := fun u v ↦ by rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
        map_smul' := fun r u ↦ by
          rw [Finsupp.sum_smul_index']
          · rw [Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp [mul_assoc]
          · simp } := by rfl

/-- Action of `fockAd ν` on `|n⟩`: `a† |n⟩ = √[n + 1]_ν |n + 1⟩`. -/
@[simp]
theorem fockAd_ket (ν : ℝ) (n : ℕ) :
    fockAd ν (fockKet n) = (Real.sqrt (dunklGamma ν (n + 1)) : ℂ) • fockKet (n + 1) := by
  simp [fockAd_def, fockKet_def, Finsupp.sum_single_index]

/-- Extensionality for linear endomorphisms on `Fock1` via basis states `|n⟩`. -/
theorem fockEnd_ext {T₁ T₂ : Module.End ℂ Fock1}
    (h : ∀ n : ℕ, T₁ (fockKet n) = T₂ (fockKet n)) : T₁ = T₂ := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = u.sum fun n c ↦ c • fockKet n := by
    calc
      u = u.sum fun n c ↦ Finsupp.single n c := (Finsupp.sum_single u).symm
      _ = u.sum fun n c ↦ c • fockKet n := by
        congr 1; ext n c
        rw [fockKet_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [Finsupp.sum, map_sum, map_smul, h]

/-- Formal adjointness on `Fock1` reduces to matrix elements on number states `|n⟩`. -/
theorem fockInner_adjoint_of_ket {T₁ T₂ : Module.End ℂ Fock1}
    (h : ∀ m n : ℕ, fockInner (T₁ (fockKet m)) (fockKet n) =
      fockInner (fockKet m) (T₂ (fockKet n))) (u v : Fock1) :
    fockInner (T₁ u) v = fockInner u (T₂ v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [fockInner_add_left, ih₁, ih₂]
  | single m c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp [fockInner_add_right, ih₁, ih₂]
    | single n d =>
      have hsm : Finsupp.single m c = c • fockKet m := by
        rw [fockKet_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsn : Finsupp.single n d = d • fockKet n := by
        rw [fockKet_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsm, hsn, map_smul, map_smul, fockInner_smul_left, fockInner_smul_right,
        fockInner_smul_left, fockInner_smul_right, h m n]

/-- `N` is Hermitian with respect to `fockInner`. -/
theorem fockInner_fockN_hermitian (u v : Fock1) :
    fockInner (fockN u) v = fockInner u (fockN v) := by
  refine fockInner_adjoint_of_ket (fun m n ↦ ?_) u v
  simp only [fockN_ket, fockInner_smul_left, fockInner_smul_right, fockInner_ket_ket]
  split_ifs with h
  · subst h; simp
  · simp

/-- `R` is Hermitian with respect to `fockInner`. -/
theorem fockInner_fockR_hermitian (u v : Fock1) :
    fockInner (fockR u) v = fockInner u (fockR v) := by
  refine fockInner_adjoint_of_ket (fun m n ↦ ?_) u v
  simp only [fockR_ket, fockInner_smul_left, fockInner_smul_right, fockInner_ket_ket]
  split_ifs with h
  · subst h; simp
  · simp

/-- Formal adjointness `⟪a u, v⟫ = ⟪u, a† v⟫` on `Fock1` for all `ν : ℝ`. -/
theorem fockInner_fockA_eq_fockAd (ν : ℝ) (u v : Fock1) :
    fockInner (fockA ν u) v = fockInner u (fockAd ν v) := by
  refine fockInner_adjoint_of_ket (fun m n ↦ ?_) u v
  simp only [fockA_ket, fockAd_ket, fockInner_smul_left, fockInner_smul_right,
    fockInner_ket_ket, Complex.star_def, Complex.conj_ofReal]
  cases m with
  | zero => simp [dunklGamma_zero]
  | succ k =>
    simp only [Nat.add_sub_cancel]
    split_ifs with hk1 hk2
    · subst hk1; rfl
    · omega
    · omega
    · simp

private theorem ofReal_dunklGamma (ν : ℝ) (n : ℕ) :
    ((dunklGamma ν n : ℝ) : ℂ) = dunklGamma (ν : ℂ) n := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow]
  push_cast
  rfl

/-- `a† a |n⟩ = [n]_ν |n⟩` for `-1 / 2 < ν`. -/
theorem fockAd_mul_fockA_ket {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    (fockAd ν * fockA ν) (fockKet n) = dunklGamma (ν : ℂ) n • fockKet n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [mul_apply_eq_comp, fockA_ket, map_smul, Nat.add_sub_cancel, fockAd_ket, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (dunklGamma_nonneg hν (k + 1)),
      Real.sqrt_mul_self (dunklGamma_nonneg hν _), ofReal_dunklGamma]

/-- `a a† |n⟩ = [n + 1]_ν |n⟩` for `-1 / 2 < ν`. -/
theorem fockA_mul_fockAd_ket {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    (fockA ν * fockAd ν) (fockKet n) = dunklGamma (ν : ℂ) (n + 1) • fockKet n := by
  rw [mul_apply_eq_comp, fockAd_ket, map_smul, fockA_ket, Nat.add_sub_cancel, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (dunklGamma_nonneg hν (n + 1)),
    Real.sqrt_mul_self (dunklGamma_nonneg hν _), ofReal_dunklGamma]

/-- Operator identity `a† a = N + ν (1 - R)` on `Fock1` for `-1 / 2 < ν`. -/
theorem fockAd_mul_fockA_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    fockAd ν * fockA ν = fockN + (ν : ℂ) • (1 - fockR) := by
  refine fockEnd_ext fun n ↦ ?_
  rw [fockAd_mul_fockA_ket hν n, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, fockN_ket, fockR_ket,
    dunklGamma_eq_pow (ν : ℂ) n, add_smul, mul_smul, sub_smul, one_smul, smul_sub, smul_smul]

/-- The Fock realization `(fockA ν, fockAd ν, fockN, fockR)` satisfies `IsSingleModeWigner`
for every `ν > -1 / 2`. -/
theorem fock_isSingleModeWigner {ν : ℝ} (hν : -1 / 2 < ν) :
    IsSingleModeWigner (ν : ℂ) (fockA ν) (fockAd ν) fockN fockR where
  comm_a_ad := by
    refine fockEnd_ext fun n ↦ ?_
    rw [LinearMap.sub_apply, fockA_mul_fockAd_ket hν n, fockAd_mul_fockA_ket hν n,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, fockR_ket, smul_smul,
      ← sub_smul]
    nth_rw 2 [← one_smul ℂ (fockKet n)]
    rw [← add_smul]
    congr 1
    rw [dunklGamma_eq_pow, dunklGamma_eq_pow, pow_succ]
    push_cast
    ring
  comm_N_ad := by
    refine fockEnd_ext fun n ↦ ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, fockAd_ket, map_smul,
      fockN_ket, fockN_ket, map_smul, fockAd_ket, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  comm_N_a := by
    refine fockEnd_ext fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, fockA_ket, Nat.add_sub_cancel, map_smul,
        fockN_ket, LinearMap.neg_apply, smul_smul, ← sub_smul, ← neg_smul]
      congr 1
      push_cast
      ring
  R_sq := by
    refine fockEnd_ext fun n ↦ ?_
    simp only [mul_apply_eq_comp, fockR_ket, map_smul, smul_smul, one_apply_eq_self]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  anticomm_R_a := by
    refine fockEnd_ext fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [LinearMap.add_apply, mul_apply_eq_comp, fockA_ket, Nat.add_sub_cancel, map_smul,
        fockR_ket, smul_smul, ← add_smul, LinearMap.zero_apply]
      rw [← zero_smul ℂ (fockKet k)]
      congr 1
      rw [pow_succ]
      ring
  anticomm_ad_R := by
    refine fockEnd_ext fun n ↦ ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, fockAd_ket, fockR_ket, map_smul,
      smul_smul, ← add_smul, LinearMap.zero_apply]
    rw [← zero_smul ℂ (fockKet (n + 1))]
    congr 1
    rw [pow_succ]
    ring
  comm_N_R := by
    refine fockEnd_ext fun n ↦ ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, fockR_ket,
      fockN_ket, map_smul, map_smul, fockN_ket, fockR_ket, smul_smul, smul_smul, ← sub_smul,
      LinearMap.zero_apply, mul_comm, sub_self, zero_smul]

end FockSpace

end Papers.arxiv_2407_12157
