module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Srivastava, "Improved List Size
   for Folded Reed-Solomon Codes", arXiv:2410.09031 (v1), https://arxiv.org/abs/2410.09031.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Formalization Notes Counterexamples for `arXiv:2410.09031v1`

This module formalizes counterexamples to two compiled-source claims in Shashank Srivastava,
"Improved List Size for Folded Reed-Solomon Codes" (`arXiv:2410.09031v1`):

1. **Exact dimension `k - 1` of the list-containing affine subspace (`prelims.tex`)**
(`thm_lin_alg_rs_exact_dim_counterexample`):
   The linear-algebraic list-decoding theorem states that for any `m`-folded Reed–Solomon code
   of blocklength `N = n / m` and rate `R`, any integer `1 ≤ k ≤ m`, and any received word
   `g ∈ (𝔽_q^m)^N`, there exists an affine subspace `H ⊆ 𝔽_q[X]^{< R n}` of exact dimension
   `k - 1` whose folded image contains the list. When `R n < k - 1`, the ambient polynomial
   space `𝔽_q[X]^{< R n}` has dimension `R n < k - 1` and therefore admits no affine subspace of
   dimension `k - 1`. Over `𝔽_{11}` (`ZMod 11`) with `γ = 2`, `m = 4`, `N = 2`, `n = 8 < 11`,
   `K = R n = 1` (`R = 1 / 8`), and `k = 3`, all standing hypotheses hold, yet no affine
   subspace `H` of `Polynomial.degreeLT (ZMod 11) 1` has `Module.finrank (ZMod 11) H.direction = 2`
   (the repaired statement requires `Module.finrank F H.direction ≤ k - 1`).

2. **Ordinary derivatives and root multiplicity in positive characteristic (`main.tex`, lines
230–234)**
   (`ordinary_derivative_multiplicity_char_two_counterexample`):
   The proof of the root-multiplicity claim differentiates `D(X)` using ordinary derivatives
   `D^{(ℓ)}(X)` for `0 ≤ ℓ < d - r_i` and concludes from `D^{(ℓ)}(α) = 0` for `0 ≤ ℓ < d - r_i`
   that `α` is a root of `D(X)` of multiplicity at least `d - r_i`. Over a finite extension field
   `𝔽_{p^s}` (`s ≥ 2`) of characteristic `p` where `p < d - r_i ≤ d ≤ m ≤ m N < p^s`, vanishing
   of ordinary derivatives up to order `d - r_i - 1` does not imply root multiplicity at least
   `d - r_i`. Over `𝔽_8` (`GaloisField 2 3`, `q = 8`) with `m = 3`, `N = 2` (`n = 6 < 8`),
   `K = 3`, `d = 3`, `r_i = 0` (`d - r_i = 3`), and a primitive element `γ` with pairwise
   distinct powers on `Fin (3 * 2)`, `D(X) = (X - 1)^2` is nonzero of degree `2 ≤ d * (K - 1)`
   and satisfies `D^{(ℓ)}(γ^0) = 0` for all `ℓ < 3`, yet has root multiplicity `2 < 3` at
   `γ^0 = 1` (the claim itself holds over all fields via column reduction or Hasse derivatives,
   as in `InformationTheory.pow_sub_rank_dvd_foldedWronskian`).
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2410_09031

section Erratum1

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Counterexample showing that when `R * n < k - 1`, no affine subspace of `𝔽_q[X]^{< R * n}`
can have exact dimension `k - 1`: over `ZMod 11` with `γ = 2`, `m = 4`, `N = 2`, `K = 1`, and
`k = 3`, all standing folded Reed–Solomon hypotheses hold, yet every affine subspace `H` of
`Polynomial.degreeLT (ZMod 11) 1` has `Module.finrank (ZMod 11) H.direction ≤ 1 < 3 - 1`. -/
theorem thm_lin_alg_rs_exact_dim_counterexample :
    (Fintype.card (ZMod 11) = 11 ∧ 4 * 2 < Fintype.card (ZMod 11)) ∧
    Function.Injective (fun t : Fin (4 * 2) ↦ (2 : ZMod 11) ^ (t : ℕ)) ∧
    Module.finrank (ZMod 11) (InformationTheory.frsCode (2 : ZMod 11) 4 2 1) = 1 ∧
    (1 ≤ 3 ∧ 3 ≤ 4) ∧
    ¬ ∃ H : AffineSubspace (ZMod 11) (Polynomial.degreeLT (ZMod 11) 1),
      Module.finrank (ZMod 11) H.direction = 3 - 1 := by
  refine ⟨⟨ZMod.card 11, by rw [ZMod.card]; omega⟩, by decide,
    InformationTheory.finrank_frsCode (by decide) (by omega), by omega, ?_⟩
  rintro ⟨H, hH⟩
  have hfin : Module.Finite (ZMod 11) (Polynomial.degreeLT (ZMod 11) 1) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv (ZMod 11) 1).symm
  have hle : Module.finrank (ZMod 11) H.direction ≤
      Module.finrank (ZMod 11) (Polynomial.degreeLT (ZMod 11) 1) :=
    Submodule.finrank_le H.direction
  rw [(Polynomial.degreeLTEquiv (ZMod 11) 1).finrank_eq, Module.finrank_fin_fun] at hle
  omega

end Erratum1

section Erratum2

/-- Counterexample showing that over a finite extension field of characteristic `2` satisfying all
standing folded Reed–Solomon parameter bounds (`q = 8 > n = 3 * 2`, `1 ≤ d = 3 ≤ m = 3`,
`1 ≤ N = 2`, `K = 3 ≤ m * N`, `r_i = 0`, and injective powers `t ↦ γ ^ t` on `Fin (3 * 2)`),
vanishing of ordinary derivatives `D^{(l)}(γ ^ 0) = 0` for all `0 ≤ l < d - r_i = 3` does not
imply root multiplicity at least `d - r_i`: over `GaloisField 2 3`, `D = (X - C (γ ^ 0)) ^ 2` is
nonzero of degree `≤ d * (K - 1)` and satisfies `(derivative^[l] D).eval (γ ^ 0) = 0` for all
`l < 3`, yet `D.rootMultiplicity (γ ^ 0) = 2 < 3`. -/
theorem ordinary_derivative_multiplicity_char_two_counterexample :
    (Nat.card (GaloisField 2 3) = 8 ∧ 3 * 2 < Nat.card (GaloisField 2 3)) ∧
    (1 ≤ 3 ∧ 3 ≤ 3 ∧ 1 ≤ 2 ∧ 3 ≤ 3 * 2) ∧
    ∃ γ : GaloisField 2 3,
      Function.Injective (fun t : Fin (3 * 2) ↦ γ ^ (t : ℕ)) ∧
      Module.finrank (GaloisField 2 3) (InformationTheory.frsCode γ 3 2 3) = 3 ∧
      let D : (GaloisField 2 3)[X] := (Polynomial.X - Polynomial.C (γ ^ 0)) ^ 2
      D ≠ 0 ∧
      D.natDegree ≤ 3 * (3 - 1) ∧
      (∀ l < 3 - 0, (Polynomial.derivative^[l] D).eval (γ ^ 0) = 0) ∧
      D.rootMultiplicity (γ ^ 0) = 2 ∧
      ¬ (3 - 0 ≤ D.rootMultiplicity (γ ^ 0)) := by
  classical
  have hcard : Nat.card (GaloisField 2 3) = 8 := by
    rw [GaloisField.card 2 3 (by decide : (3 : ℕ) ≠ 0)]
    rfl
  refine ⟨⟨hcard, by omega⟩, by omega, ?_⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 3)ˣ)
  have hu_ord : orderOf u = 7 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hfcard]
  have hγ_ord : orderOf (u : GaloisField 2 3) = 7 := by
    rw [orderOf_units, hu_ord]
  have hinj : Function.Injective (fun t : Fin (3 * 2) ↦ (u : GaloisField 2 3) ^ (t : ℕ)) :=
    InformationTheory.injective_pow_fin_of_le_orderOf u.ne_zero (by omega)
  refine ⟨(u : GaloisField 2 3), hinj, InformationTheory.finrank_frsCode hinj (by omega), ?_⟩
  intro D
  have hD1 : D = (Polynomial.X - Polynomial.C (1 : GaloisField 2 3)) ^ 2 := by
    simp [D]
  have hne : D ≠ 0 := by
    rw [hD1]
    exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (1 : GaloisField 2 3))
  have hdeg : D.natDegree ≤ 3 * (3 - 1) := by
    rw [hD1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    omega
  have hderiv1 : Polynomial.derivative D = 0 := by
    rw [hD1, Polynomial.derivative_pow]
    have h2 : ((2 : ℕ) : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
    rw [h2, map_zero, zero_mul, zero_mul]
  have hderiv : ∀ l < 3 - 0,
      (Polynomial.derivative^[l] D).eval ((u : GaloisField 2 3) ^ 0) = 0 := by
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl2 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl2 with hl1 | rfl
      · obtain rfl : l = 0 := Nat.lt_one_iff.mp hl1
        simp [D]
      · simp [hderiv1]
    · simp [Function.iterate_succ_apply', hderiv1]
  have hmult : D.rootMultiplicity ((u : GaloisField 2 3) ^ 0) = 2 := by
    rw [hD1, pow_zero]
    exact Polynomial.rootMultiplicity_X_sub_C_pow (1 : GaloisField 2 3) 2
  exact ⟨hne, hdeg, hderiv, hmult, by omega⟩

end Erratum2

end Papers.arxiv_2410_09031
