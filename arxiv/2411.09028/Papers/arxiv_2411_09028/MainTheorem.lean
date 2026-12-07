module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v2),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09028.ComplexDQUE
public import Papers.arxiv_2411_09028.FourthMoment
public import Papers.arxiv_2411_09028.RealBasisAndBounds
public import Papers.arxiv_2411_09028.Spectra

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Basic

/-!
# Main No-Real-DQUE Theorem for Prime-Order 4-Regular Circulant Graphs

This module combines the cyclotomic multiplicity classification (`Spectra.lean`), the
eigenbasis sector decomposition (`RealBasisAndBounds.lean`), the rotated Fourier
non-equidistribution bounds (`RealBasisAndBounds.lean`), and the fourth-moment Parseval witness
(`FourthMoment.lean`) to prove the main theorem of Harrison and Pruss (`arXiv:2411.09028v2`,
Theorem 2): for an infinite family of prime-order
`4`-regular circulant graphs `{C_n(a₁, a₂)}_{n ∈ 𝒜}`, there does not exist any family of real
orthonormal adjacency eigenbases exhibiting discrete quantum unique ergodicity (DQUE).

In addition to the fixed-generator theorem (`thm_circulant_graph_no_real_dque`), we also prove:
- `prop_basis_form_general`, `prop_basis_form`, and `prop_basis_form_for_circulant`: the real
  eigenbasis sector classification (Proposition 5, `LMPdraft1.tex:446-450`) from eigenspace
  multiplicity at most `2` and its specialization to prime-order `4`-regular circulant graphs
  with `n ∤ a₁^2 + a₂^2`.
- `prop_ndque_circulant` and `prop_no_dque_max_mult_2_circulant`: graph-family versions of
  Propositions 4 and 6 (`LMPdraft1.tex:403-411, 465-471`).
- `circulantComplexEigenvalue_eq_ofReal_circulantAdjEigenvalue`: identification of complex and
  real circulant adjacency eigenvalues.
- `thm_circulant_graph_no_real_dque_of_generators`, `thm_circulant_graph_no_real_dque_laplacian`,
  `thm_circulant_graph_no_real_dque_varying`,
  `thm_circulant_graph_no_real_dque_varying_of_generators`,
  `thm_circulant_graph_no_real_dque_varying_laplacian`, and `thm_circulant_graph_no_real_dque_seq`:
  non-strict generator, Laplacian, varying-generator, and sequence-indexed forms of Theorem 2.
- `circulant_dque_joint_witness`: a non-degenerate intended-domain witness inhabiting the
  joint hypotheses on `C_7(1, 2)` and the infinite prime-order family `C_p(1, 2)`.

## Source correspondence

- `LMPdraft1.tex` (`arXiv:2411.09028v2`):
  - Section 1 (`\label{thm: circulant graph no real DQUE}`, lines 185-191) and Section 4
    (line 510): `thm_circulant_graph_no_real_dque`,
    `thm_circulant_graph_no_real_dque_of_generators`, `thm_circulant_graph_no_real_dque_varying`,
    `thm_circulant_graph_no_real_dque_varying_of_generators`,
    `thm_circulant_graph_no_real_dque_seq`.
  - Section 2 (line 255): `thm_circulant_graph_no_real_dque_laplacian`,
    `thm_circulant_graph_no_real_dque_varying_laplacian`.
  - Section 3 (lines 261-265): `circulantComplexEigenvalue_eq_ofReal_circulantAdjEigenvalue`.
  - Section 4 (Propositions 4-6, lines 403-471): `prop_ndque_circulant`,
    `prop_basis_form_general`, `prop_basis_form`, `prop_basis_form_for_circulant`,
    `prop_no_dque_max_mult_2_circulant`.

## Formalization notes

None in this module; see `Papers/arxiv_2411_09028/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Basis-Form Classification, Graph-Family Non-DQUE & Eigenvalue Bridge -/

section FixedGeneratorMainTheorem

private lemma prime_and_reg_two_implies_odd_ge_five {n a₁ a₂ : ℕ} (hn : n.Prime)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂]) : Odd n ∧ 5 ≤ n := by
  obtain ⟨hmono, hbd⟩ := (isRegularCirculantGenerators_iff n ![a₁, a₂]).mp ha
  have ha1 : 1 ≤ a₁ := (hbd 0).1
  have ha12 : a₁ < a₂ := hmono (by decide : (0 : Fin 2) < 1)
  have ha2n : 2 * a₂ < n := (hbd 1).2
  have hn5 : 5 ≤ n := by omega
  exact ⟨hn.odd_of_ne_two (by omega), hn5⟩

/-- Real orthonormal eigenbasis classification for general `2m`-regular circulant graphs of odd
order `n ≥ 3`: whenever every real adjacency eigenspace of `circulantGraphFin n a` has
dimension at most `2`, every real orthonormal adjacency eigenbasis `B` coincides with
`rotatedFourierBasis n θ` for some `θ : Fin ((n - 1) / 2) → [0, π / 2]` up to a permutation
`e : ι ≃ Fin n` and `±1` signs `σ`. -/
theorem prop_basis_form_general {n m : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a)
    (hmult : have : NeZero n := ⟨by omega⟩
      ∀ θ : ℝ, Module.finrank ℝ ((circulantGraphFin n a).adjEuclideanEigenspace θ) ≤ 2)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : have : NeZero n := ⟨by omega⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n a) B) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, B i = (σ i : ℝ) • rotatedFourierBasis n θ (e i) := by
  have : NeZero n := ⟨by omega⟩
  have hcycle : ∀ k : Fin n,
      (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
        circulantAdjEigenvalue n a (SimpleGraph.cycleFourierFreq n k) •
          ⇑(SimpleGraph.cycleFourierBasis n k) := fun k ↦ by
    rw [circulantAdjEigenvalue_cycleFourierFreq]
    exact adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha k
  exact exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two hodd hn3
    (circulantGraphFin n a) (circulantAdjEigenvalue n a) hcycle hmult B hB

/-- Real orthonormal eigenbasis classification for `4`-regular circulant graphs of odd order
`n ≥ 3` whose adjacency eigenvalues have multiplicity at most `2`: every real orthonormal
adjacency eigenbasis `B` coincides with `rotatedFourierBasis n θ` for some
`θ : Fin ((n - 1) / 2) → [0, π / 2]` up to a permutation `e : ι ≃ Fin n` and `±1` signs `σ`. -/
theorem prop_basis_form {n a₁ a₂ : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    (hmult : have : NeZero n := ⟨by omega⟩
      ∀ θ : ℝ,
        Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace θ) ≤ 2)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : have : NeZero n := ⟨by omega⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) B) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, B i = (σ i : ℝ) • rotatedFourierBasis n θ (e i) :=
  prop_basis_form_general hodd hn3 ha hmult B hB

/-- Sharp real orthonormal eigenbasis classification for prime-order `4`-regular circulant
graphs: for `n` prime, `1 ≤ a₁ < a₂ < n / 2`, and `n ∤ a₁^2 + a₂^2` (so all eigenvalues have
multiplicity at most `2`), every real orthonormal adjacency eigenbasis `B` coincides with
`rotatedFourierBasis n θ` for some `θ : Fin ((n - 1) / 2) → [0, π / 2]` up to a permutation
`e : ι ≃ Fin n` and `±1` signs `σ`. -/
theorem prop_basis_form_for_circulant {n a₁ a₂ : ℕ} (hn : n.Prime)
    (ha : IsRegularCirculantGenerators n ![a₁, a₂]) (hndvd : ¬ n ∣ a₁ ^ 2 + a₂ ^ 2)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : have : NeZero n := ⟨hn.ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) B) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, B i = (σ i : ℝ) • rotatedFourierBasis n θ (e i) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨hodd, hn5⟩ := prime_and_reg_two_implies_odd_ge_five hn ha
  exact prop_basis_form hodd (by omega) ha
    (prop_spec_multiplicity_not_dvd hn ha hndvd).2.2 B hB

/-- Graph-family form of Proposition 4: for any infinite family of `2d`-regular circulant graphs
`{C_n(a n)}_{n ∈ 𝒜}` of odd order `n ≥ 3`, `SimpleGraph.cycleFourierBasis n` is a real
orthonormal adjacency eigenbasis for each `n ∈ 𝒜`, and the basis family fails to exhibit DQUE. -/
theorem prop_ndque_circulant {𝒜 : Set ℕ} (hinf : 𝒜.Infinite) (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n)
    (d : ℕ) (a : ℕ → Fin d → ℕ) (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n (a n)) :
    (∀ (n : ℕ) (hn : n ∈ 𝒜),
      have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n (a n)) (SimpleGraph.cycleFourierBasis n)) ∧
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ SimpleGraph.cycleFourierBasis n) := by
  refine ⟨fun n hn ↦ ?_, prop_ndque hinf h𝒜⟩
  have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
  exact isAdjEigenbasis_cycleFourierBasis (ha n hn)

/-- Graph-family form of Proposition 6: for any infinite family of `2d`-regular circulant graphs
`{C_n(a n)}_{n ∈ 𝒜}` of odd order `n ≥ 3` and any angle family `θ n j ∈ [0, π / 2]`,
`rotatedFourierBasis n (θ n)` is a real orthonormal adjacency eigenbasis for each `n ∈ 𝒜`, and
the basis family fails to exhibit DQUE. -/
theorem prop_no_dque_max_mult_2_circulant {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n) (d : ℕ) (a : ℕ → Fin d → ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n (a n))
    (θ : ∀ n, Fin ((n - 1) / 2) → ℝ) (hθ : ∀ n ∈ 𝒜, ∀ j, θ n j ∈ Set.Icc 0 (Real.pi / 2)) :
    (∀ (n : ℕ) (hn : n ∈ 𝒜),
      have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n (a n)) (rotatedFourierBasis n (θ n))) ∧
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ rotatedFourierBasis n (θ n)) := by
  refine ⟨fun n hn ↦ ?_, prop_no_dque_max_mult_2 hinf h𝒜 θ hθ⟩
  have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
  exact isAdjEigenbasis_rotatedFourierBasis (h𝒜 n hn).1 (ha n hn) (θ n)

/-- Complex-to-real circulant adjacency eigenvalue identity: for regular circulant generators `a`,
`circulantComplexEigenvalue n a j` coincides with the real cosine sum
`circulantAdjEigenvalue n a j.val` embedded in `ℂ`. -/
theorem circulantComplexEigenvalue_eq_ofReal_circulantAdjEigenvalue (n : ℕ) [NeZero n] {m : ℕ}
    {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (j : Fin n) :
    circulantComplexEigenvalue n a j = (circulantAdjEigenvalue n a j.val : ℂ) := by
  rw [circulantComplexEigenvalue_eq_sum_cos n ha j, circulantAdjEigenvalue_def, Complex.ofReal_sum]

/-- Auxiliary theorem: on any infinite set `𝒜` of odd integers `n ≥ 3`, if every `n ∈ 𝒜` has all
adjacency eigenspaces of `circulantGraphFin n a` of dimension `≤ 2`, then no real orthonormal
eigenbasis family exhibits DQUE. -/
theorem no_real_dque_of_finrank_le_two {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n) (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n (a n))
    (hmult : ∀ n (hn : n ∈ 𝒜) (θ : ℝ),
      have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
      Module.finrank ℝ ((circulantGraphFin n (a n)).adjEuclideanEigenspace θ) ≤ 2)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨by have := (h𝒜 n hn).2; omega⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n (a n)) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B := by
  classical
  have hex : ∀ n, ∃ θ : Fin ((n - 1) / 2) → ℝ,
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (n ∈ 𝒜 → ∃ (e : ι n ≃ Fin n) (σ : ι n → ℤ),
        (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i, B n i = (σ i : ℝ) • rotatedFourierBasis n θ (e i)) := by
    intro n
    by_cases hn : n ∈ 𝒜
    · obtain ⟨hodd, hn3⟩ := h𝒜 n hn
      have : NeZero n := ⟨by omega⟩
      have hcycle : ∀ k : Fin n,
          (circulantGraphFin n (a n)).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
            circulantAdjEigenvalue n (a n) (SimpleGraph.cycleFourierFreq n k) •
              ⇑(SimpleGraph.cycleFourierBasis n k) := fun k ↦ by
        rw [circulantAdjEigenvalue_cycleFourierFreq]
        exact adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis (ha n hn) k
      obtain ⟨e, σ, θ, hθ, hσ, hform⟩ := exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two
        hodd hn3 (circulantGraphFin n (a n)) (circulantAdjEigenvalue n (a n)) hcycle
        (hmult n hn) (B n) (hB n hn)
      exact ⟨θ, hθ, fun _ ↦ ⟨e, σ, hσ, hform⟩⟩
    · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩, fun h ↦ absurd h hn⟩
  choose θ hθ hdecomp using hex
  intro hDQUE
  have hrel : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      ∃ (e : ι n ≃ Fin n) (σ : ι n → ℝ),
        (∀ i, ‖σ i‖ = 1) ∧ ∀ i, B n i = σ i • rotatedFourierBasis n (θ n) (e i) := by
    refine Filter.Eventually.filter_mono inf_le_right ?_
    filter_upwards [Filter.mem_principal_self 𝒜] with n hn𝒜
    obtain ⟨e, σ, hσ, hform⟩ := hdecomp n hn𝒜
    refine ⟨e, fun i ↦ (σ i : ℝ), fun i ↦ ?_, hform⟩
    rcases hσ i with hi | hi <;> simp [hi]
  have hDQUE_rot := (basisFamilyExhibitsDQUE_congr_unit_equiv hrel).mp hDQUE
  exact prop_no_dque_max_mult_2 hinf h𝒜 θ (fun n _ ↦ hθ n) hDQUE_rot

/-- Non-existence of real DQUE for fixed-generator prime-order `4`-regular circulant graphs:
for any infinite set `𝒜` of primes and fixed generators `a₁, a₂` satisfying
`IsRegularCirculantGenerators n ![a₁, a₂]` for all `n ∈ 𝒜`, there does not exist a family
`{B n}_{n ∈ 𝒜}` of real orthonormal eigenbases of `A(C_n(a₁, a₂))` exhibiting DQUE. -/
theorem thm_circulant_graph_no_real_dque {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n ![a₁, a₂])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B := by
  let 𝒜' : Set ℕ := {n ∈ 𝒜 | a₁ ^ 2 + a₂ ^ 2 < n}
  have h𝒜'_sub : 𝒜' ⊆ 𝒜 := fun _ h ↦ h.1
  have h𝒜'_inf : 𝒜'.Infinite := by
    have hs : (𝒜 \ {n : ℕ | n ≤ a₁ ^ 2 + a₂ ^ 2}).Infinite :=
      Set.Infinite.sdiff hinf (Set.finite_le_nat (a₁ ^ 2 + a₂ ^ 2))
    refine hs.mono fun n hn ↦ ?_
    exact ⟨hn.1, Nat.lt_of_not_ge hn.2⟩
  have h𝒜'_odd : ∀ n ∈ 𝒜', Odd n ∧ 3 ≤ n := fun n ⟨hn𝒜, _⟩ ↦ by
    obtain ⟨hodd, hn5⟩ := prime_and_reg_two_implies_odd_ge_five (hprime n hn𝒜) (ha n hn𝒜)
    exact ⟨hodd, by omega⟩
  have hmult' : ∀ n (hn : n ∈ 𝒜') (θ : ℝ),
      have : NeZero n := ⟨by have := (h𝒜'_odd n hn).2; omega⟩
      Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace θ) ≤ 2 := by
    intro n ⟨hn𝒜, hgt⟩ θ
    have hpos_sum : 0 < a₁ ^ 2 + a₂ ^ 2 := by
      have ha1 : 1 ≤ a₁ := ((isRegularCirculantGenerators_iff n ![a₁, a₂]).mp (ha n hn𝒜)).2 0 |>.1
      nlinarith
    have hndvd : ¬ n ∣ a₁ ^ 2 + a₂ ^ 2 := fun hdvd ↦
      Nat.not_lt_of_ge (Nat.le_of_dvd hpos_sum hdvd) hgt
    have : NeZero n := ⟨(hprime n hn𝒜).ne_zero⟩
    exact (prop_spec_multiplicity_not_dvd (hprime n hn𝒜) (ha n hn𝒜) hndvd).2.2 θ
  intro hDQUE
  have hfilter_eq : Filter.atTop ⊓ Filter.principal 𝒜' = Filter.atTop ⊓ Filter.principal 𝒜 := by
    apply le_antisymm
    · exact inf_le_inf_left _ (Filter.principal_mono.mpr h𝒜'_sub)
    · refine le_inf inf_le_left ?_
      rw [Filter.le_principal_iff]
      filter_upwards [(Filter.eventually_gt_atTop (a₁ ^ 2 + a₂ ^ 2)).filter_mono inf_le_left,
        Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)] with n hgt hn𝒜
      exact ⟨hn𝒜, hgt⟩
  have hDQUE' : BasisFamilyExhibitsDQUE 𝒜' B := (basisFamilyExhibitsDQUE_def 𝒜' B).mpr <| by
    intro p S idx hS
    rw [hfilter_eq] at hS ⊢
    exact (basisFamilyExhibitsDQUE_def 𝒜 B).mp hDQUE p S idx hS
  exact no_real_dque_of_finrank_le_two h𝒜'_inf h𝒜'_odd (fun _ ↦ 2) (fun _ ↦ ![a₁, a₂])
    (fun n hn ↦ ha n hn.1) hmult' B (fun n hn ↦ hB n hn.1) hDQUE'

/-- Fixed-generator Theorem 2 under the non-strict circulant generator condition
`IsCirculantGenerators n ![a₁, a₂]` (`1 ≤ a₁ < a₂ ≤ n / 2`). -/
theorem thm_circulant_graph_no_real_dque_of_generators {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ)
    (ha : ∀ n ∈ 𝒜, IsCirculantGenerators n ![a₁, a₂])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B :=
  thm_circulant_graph_no_real_dque hinf hprime a₁ a₂
    (fun n hn ↦ (isRegularCirculantGenerators_two_iff_of_prime (hprime n hn)).mpr (ha n hn)) B hB

/-- Laplacian analogue of `thm_circulant_graph_no_real_dque`: for an infinite family of
prime-order `4`-regular circulant graphs `{C_n(a₁, a₂)}_{n ∈ 𝒜}`, there does not exist a
sequence of real orthonormal eigenbases of the graph Laplacian `L(C_n(a₁, a₂))` exhibiting
DQUE. -/
theorem thm_circulant_graph_no_real_dque_laplacian {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n ![a₁, a₂])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB_lap : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      ∀ i : ι n, ∃ ν : ℝ,
        (circulantGraphFin n ![a₁, a₂]).lapMatrix ℝ *ᵥ ⇑(B n i) = ν • ⇑(B n i)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B := by
  have hB_adj : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁, a₂]) (B n) := by
    intro n hn
    have : NeZero n := ⟨(hprime n hn).ne_zero⟩
    rw [isAdjEigenbasis_iff]
    intro i
    obtain ⟨ν, hν⟩ := hB_lap n hn i
    refine ⟨4 - ν, ?_⟩
    have hlap := lapMatrix_circulantGraphFin_eq_sub ℝ n (ha n hn)
    rw [hlap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hν
    ext v
    have hv := congrFun hν v
    have h4 : ((2 * (Nat.succ 0).succ : ℕ) : ℝ) = 4 := by norm_num
    change (((2 * (Nat.succ 0).succ : ℕ) : ℝ) * B n i v -
      ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ *ᵥ ⇑(B n i)) v) = ν * B n i v at hv
    rw [h4] at hv
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact thm_circulant_graph_no_real_dque hinf hprime a₁ a₂ ha B hB_adj

end FixedGeneratorMainTheorem

/-! ### 2. Varying-Generator, Laplacian, and Sequence-Indexed Generalizations -/

section VaryingGeneratorMainTheorem

/-- Varying-generator non-existence of real DQUE: for any infinite family of prime-order
`4`-regular circulant graphs `{C_n(a₁(n), a₂(n))}_{n ∈ 𝒜}` (with generators permitted to vary
with `n`), there does not exist a sequence `{B n}_{n ∈ 𝒜}` of real orthonormal adjacency
eigenbases exhibiting DQUE. -/
theorem thm_circulant_graph_no_real_dque_varying {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ → ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n ![a₁ n, a₂ n])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁ n, a₂ n]) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B := by
  classical
  intro hDQUE
  have hchoice : ∀ n : ℕ, ∃ S : Finset (Fin n),
      (∀ (_ : n ∈ 𝒜) (_ : 7 ≤ n), S.card = n / 2 ∧
        ∃ i : ι n, (1 / 28 : ℝ) ≤ |quantumVertexMass (B n i) S - ((n / 2 : ℕ) : ℝ) / (n : ℝ)|) ∧
      (∀ (_ : 0 < n), ∃ i : ι n, (n ∈ 𝒜 → 7 ≤ n → S.card = n / 2 ∧
        (1 / 28 : ℝ) ≤ |quantumVertexMass (B n i) S - ((n / 2 : ℕ) : ℝ) / (n : ℝ)|)) := by
    intro n
    by_cases hn_pos : 0 < n
    · by_cases hcond : n ∈ 𝒜 ∧ 7 ≤ n
      · obtain ⟨i, S, hScard, hSdiff⟩ :=
          exists_non_dque_witness_at_prime (hprime n hcond.1) hcond.2 (ha n hcond.1) (B n)
            (hB n hcond.1)
        exact ⟨S, fun _ _ ↦ ⟨hScard, i, hSdiff⟩, fun _ ↦ ⟨i, fun _ _ ↦ ⟨hScard, hSdiff⟩⟩⟩
      · have hne_ι : Nonempty (ι n) := by
          rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_basis (B n).toBasis,
            finrank_euclideanSpace_fin]
          exact hn_pos
        exact ⟨∅, fun hn𝒜 hn7 ↦ absurd ⟨hn𝒜, hn7⟩ hcond,
          fun _ ↦ ⟨Classical.arbitrary _, fun hn𝒜 hn7 ↦ absurd ⟨hn𝒜, hn7⟩ hcond⟩⟩
    · exact ⟨∅, fun _ hn7 ↦ by omega, fun hn ↦ absurd hn hn_pos⟩
  let S : ∀ n : ℕ, Finset (Fin n) := fun n ↦ Classical.choose (hchoice n)
  let idx : ∀ n : ℕ, 0 < n → ι n := fun n hn ↦
    Classical.choose ((Classical.choose_spec (hchoice n)).2 hn)
  have hS_spec : ∀ n ∈ 𝒜, 7 ≤ n → ∀ hn : 0 < n,
      (S n).card = n / 2 ∧
      (1 / 28 : ℝ) ≤ |quantumVertexMass (B n (idx n hn)) (S n) - ((n / 2 : ℕ) : ℝ) / (n : ℝ)| :=
    fun n hn𝒜 hn7 hn ↦ Classical.choose_spec ((Classical.choose_spec (hchoice n)).2 hn) hn𝒜 hn7
  have htend_S : Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds (1 / 2)) := by
    have hmem : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, n ∈ 𝒜 :=
      Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)
    have hge7 : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, 7 ≤ n :=
      (Filter.eventually_ge_atTop 7).filter_mono inf_le_left
    have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜,
        (1 / 2 : ℝ) - 1 / (n : ℝ) ≤ ((S n).card : ℝ) / (n : ℝ) ∧
        ((S n).card : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) := by
      filter_upwards [hmem, hge7] with n hn𝒜 hn7
      have hn : 0 < n := by omega
      have hcard := (hS_spec n hn𝒜 hn7 hn).1
      rw [hcard]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h2le : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      have h2gt : (n : ℝ) - 2 ≤ (2 : ℝ) * ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n / 2) + 2 := by omega
        have h' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
        linarith
      constructor
      · refine le_of_mul_le_mul_right ?_ hn_pos
        rw [sub_mul, one_div_mul_cancel hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne']
        linarith
      · rw [div_le_iff₀ hn_pos]; linarith
    have htend_lo : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ))
        (Filter.atTop ⊓ Filter.principal 𝒜) (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1
      simpa using h2.mono_left inf_le_left
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
      (hbound_ev.mono fun _ h ↦ h.1) (hbound_ev.mono fun _ h ↦ h.2)
  have hDQUE_app := ((basisFamilyExhibitsDQUE_def 𝒜 B).mp hDQUE) (1 / 2) S idx htend_S
  have hfar : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜,
      (1 / 56 : ℝ) ≤ |(if hn : 0 < n then
        quantumVertexMass (B n (idx n hn)) (S n) else 0) - 1 / 2| := by
    have hmem : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, n ∈ 𝒜 :=
      Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)
    have hge56 : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, 56 ≤ n :=
      (Filter.eventually_ge_atTop 56).filter_mono inf_le_left
    filter_upwards [hmem, hge56] with n hn𝒜 hn56
    have hn : 0 < n := by omega
    have hn7 : 7 ≤ n := by omega
    simp only [hn, ↓reduceDIte]
    have hdiff := (hS_spec n hn𝒜 hn7 hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hhalf : |((n / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2| ≤ 1 / (n : ℝ) := by
      have h1 : (n : ℝ) - 1 ≤ (2 : ℝ) * ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have h' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      have hm : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
      rw [abs_le]; constructor
      · have hle :
            ((1 / 2 : ℝ) - 1 / (n : ℝ)) * (n : ℝ) ≤ (((n / 2 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) := by
          rw [div_mul_cancel₀ _ hn_pos.ne']; nlinarith
        linarith [le_of_mul_le_mul_right hle hn_pos]
      · have hle :
            (((n / 2 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) ≤ ((1 / 2 : ℝ) + 1 / (n : ℝ)) * (n : ℝ) := by
          rw [div_mul_cancel₀ _ hn_pos.ne']; nlinarith
        linarith [le_of_mul_le_mul_right hle hn_pos]
    have hn56_inv : 1 / (n : ℝ) ≤ (1 / 56 : ℝ) := by
      rw [one_div_le_one_div hn_pos (by norm_num)]; exact_mod_cast hn56
    have htri : |quantumVertexMass (B n (idx n hn)) (S n) - ((n / 2 : ℕ) : ℝ) / (n : ℝ)| ≤
        |quantumVertexMass (B n (idx n hn)) (S n) - 1 / 2| +
          |((n / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2| := by
      rw [abs_sub_comm (((n / 2 : ℕ) : ℝ) / (n : ℝ)) (1 / 2)]
      exact abs_sub_le _ (1 / 2) _
    linarith
  have htend_dist : Filter.Tendsto
      (fun n ↦ |(if hn : 0 < n then quantumVertexMass (B n (idx n hn)) (S n) else 0) - 1 / 2|)
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds 0) := by
    have hsub := hDQUE_app.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa using hsub.abs
  have hNeBot : (Filter.atTop ⊓ Filter.principal 𝒜).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
    obtain ⟨n, hn𝒜, hnN⟩ := hinf.exists_gt N
    exact ⟨n, hN n hnN.le, hn𝒜⟩
  have hle0 : (1 / 56 : ℝ) ≤ 0 := ge_of_tendsto htend_dist hfar
  linarith

/-- Varying-generator Theorem 2 under the non-strict circulant generator condition
`IsCirculantGenerators n ![a₁ n, a₂ n]` (`1 ≤ a₁(n) < a₂(n) ≤ n / 2`). -/
theorem thm_circulant_graph_no_real_dque_varying_of_generators {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ → ℕ)
    (ha : ∀ n ∈ 𝒜, IsCirculantGenerators n ![a₁ n, a₂ n])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin n ![a₁ n, a₂ n]) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B :=
  thm_circulant_graph_no_real_dque_varying hinf hprime a₁ a₂
    (fun n hn ↦ (isRegularCirculantGenerators_two_iff_of_prime (hprime n hn)).mpr (ha n hn)) B hB

/-- Varying-generator Laplacian analogue of Theorem 2: for any infinite family of prime-order
`4`-regular circulant graphs `{C_n(a₁(n), a₂(n))}_{n ∈ 𝒜}`, there does not exist a sequence
`{B n}_{n ∈ 𝒜}` of real orthonormal eigenbases of `L(C_n(a₁(n), a₂(n)))` exhibiting DQUE. -/
theorem thm_circulant_graph_no_real_dque_varying_laplacian {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (hprime : ∀ n ∈ 𝒜, n.Prime) (a₁ a₂ : ℕ → ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n ![a₁ n, a₂ n])
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hB_lap : ∀ n (hn : n ∈ 𝒜),
      have : NeZero n := ⟨(hprime n hn).ne_zero⟩
      IsLapEigenbasis ℝ (circulantGraphFin n ![a₁ n, a₂ n]) (B n)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 B := by
  refine thm_circulant_graph_no_real_dque_varying hinf hprime a₁ a₂ ha B fun n hn ↦ ?_
  have : NeZero n := ⟨(hprime n hn).ne_zero⟩
  exact (isLapEigenbasis_iff_isAdjEigenbasis ℝ (circulantGraphFin n ![a₁ n, a₂ n])
    (circulantGraphFin_isRegularOfDegree (ha n hn)) (B n)).mp (hB_lap n hn)

private noncomputable def transportONB {ι : Type*} [Fintype ι] {a b : ℕ} (h : a = b)
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin a))) :
    OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin b)) := by
  subst h
  exact B

private noncomputable def seqIdxType (n : ℕ → ℕ) (ι : ℕ → Type*) (m : ℕ) : Type _ :=
  @dite _ (m ∈ Set.range n) (Classical.propDecidable _)
    (fun h ↦ ι (Classical.choose h)) (fun _ ↦ ULift (Fin m))

private noncomputable instance instFintypeSeqIdxType (n : ℕ → ℕ) (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] (m : ℕ) : Fintype (seqIdxType n ι m) :=
  let _ := Classical.propDecidable
  if hm : m ∈ Set.range n then
    Fintype.ofEquiv (ι (Classical.choose hm))
      (Equiv.cast (by dsimp [seqIdxType]; rw [dite_eq_left hm])).symm
  else
    Fintype.ofEquiv (ULift (Fin m))
      (Equiv.cast (by dsimp [seqIdxType]; rw [dite_eq_right hm])).symm

private noncomputable def seqBasisToNat (n : ℕ → ℕ) {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (B : ∀ k, OrthonormalBasis (ι k) ℝ (EuclideanSpace ℝ (Fin (n k)))) (m : ℕ) :
    OrthonormalBasis (seqIdxType n ι m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  let _ := Classical.propDecidable
  if hm : m ∈ Set.range n then
    (transportONB (Classical.choose_spec hm) (B (Classical.choose hm))).reindex
      (Equiv.cast (by dsimp [seqIdxType]; rw [dite_eq_left hm])).symm
  else
    ((SimpleGraph.cycleFourierBasis m).reindex Equiv.ulift.symm).reindex
      (Equiv.cast (by dsimp [seqIdxType]; rw [dite_eq_right hm])).symm

private lemma seqBasisToNat_apply_seq {n : ℕ → ℕ} (hn : StrictMono n) {ι : ℕ → Type*}
    [∀ k, Fintype (ι k)]
    (B : ∀ k, OrthonormalBasis (ι k) ℝ (EuclideanSpace ℝ (Fin (n k)))) (k : ℕ) :
    ∃ e : seqIdxType n ι (n k) ≃ ι k,
      ∀ i : seqIdxType n ι (n k), seqBasisToNat n B (n k) i = B k (e i) := by
  let _ := Classical.propDecidable
  have hm : n k ∈ Set.range n := ⟨k, rfl⟩
  have hk_eq : Classical.choose hm = k := hn.injective (Classical.choose_spec hm)
  have haux : ∀ (k' : ℕ) (heq : n k' = n k), k' = k →
      ∃ e : ι k' ≃ ι k,
        ∀ i : ι k', transportONB heq (B k') i = B k (e i) := by
    rintro k' heq rfl
    exact ⟨Equiv.refl _, fun _ ↦ rfl⟩
  obtain ⟨e₀, he₀⟩ := haux (Classical.choose hm) (Classical.choose_spec hm) hk_eq
  have hcast : seqIdxType n ι (n k) = ι (Classical.choose hm) := by
    dsimp [seqIdxType]
    rw [dite_eq_left hm]
  refine ⟨(Equiv.cast hcast).trans e₀, fun i ↦ ?_⟩
  have h1 : seqBasisToNat n B (n k) i =
      transportONB (Classical.choose_spec hm) (B (Classical.choose hm)) (Equiv.cast hcast i) := by
    dsimp [seqBasisToNat]
    rw [dite_eq_left hm]
    simp [OrthonormalBasis.reindex_apply]
  rw [h1, he₀]
  rfl

/-- Sequence-indexed form of Theorem 2: for any strictly increasing sequence `n : ℕ → ℕ` of
primes and generators `a₁, a₂` satisfying `IsRegularCirculantGenerators (n k) ![a₁, a₂]` for all
`k`, no sequence `B k` of real orthonormal adjacency eigenbases of `C_{n k}(a₁, a₂)` exhibits
discrete quantum unique ergodicity. -/
theorem thm_circulant_graph_no_real_dque_seq (n : ℕ → ℕ) (hn : StrictMono n)
    (hprime : ∀ k, (n k).Prime) (a₁ a₂ : ℕ)
    (ha : ∀ k, IsRegularCirculantGenerators (n k) ![a₁, a₂])
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (B : ∀ k, OrthonormalBasis (ι k) ℝ (EuclideanSpace ℝ (Fin (n k))))
    (hB : ∀ k,
      have : NeZero (n k) := ⟨(hprime k).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin (n k) ![a₁, a₂]) (B k)) :
    ¬ ∀ (p : ℝ) (S : ∀ k, Finset (Fin (n k))) (idx : ∀ k, ι k),
      Filter.Tendsto (fun k ↦ ((S k).card : ℝ) / (n k : ℝ)) Filter.atTop (nhds p) →
      Filter.Tendsto (fun k ↦ quantumVertexMass (B k (idx k)) (S k)) Filter.atTop (nhds p) := by
  intro hDQUE_seq
  have hinf : (Set.range n).Infinite := Set.infinite_range_of_injective hn.injective
  have hprime' : ∀ m ∈ Set.range n, m.Prime := by
    rintro _ ⟨k, rfl⟩
    exact hprime k
  have ha' : ∀ m ∈ Set.range n, IsRegularCirculantGenerators m ![a₁, a₂] := by
    rintro _ ⟨k, rfl⟩
    exact ha k
  have hB' : ∀ m (hm : m ∈ Set.range n),
      have : NeZero m := ⟨(hprime' m hm).ne_zero⟩
      IsAdjEigenbasis ℝ (circulantGraphFin m ![a₁, a₂]) (seqBasisToNat n B m) := by
    rintro _ ⟨k, rfl⟩
    have : NeZero (n k) := ⟨(hprime k).ne_zero⟩
    obtain ⟨e, he⟩ := seqBasisToNat_apply_seq hn B k
    rw [isAdjEigenbasis_iff]
    intro i
    rw [he i]
    exact (isAdjEigenbasis_iff ℝ _ _).mp (hB k) (e i)
  refine thm_circulant_graph_no_real_dque hinf hprime' a₁ a₂ ha' (seqBasisToNat n B) hB' ?_
  rw [basisFamilyExhibitsDQUE_def]
  intro p S idx hS
  have htend_n : Filter.Tendsto n Filter.atTop (Filter.atTop ⊓ Filter.principal (Set.range n)) :=
    Filter.tendsto_inf.mpr
      ⟨hn.tendsto_atTop, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k ↦ ⟨k,
        rfl⟩)⟩
  have hS_seq : Filter.Tendsto (fun k ↦ ((S (n k)).card : ℝ) / (n k : ℝ)) Filter.atTop (nhds p) :=
    hS.comp htend_n
  let idx_seq : ∀ k, ι k := fun k ↦
    (seqBasisToNat_apply_seq hn B k).choose (idx (n k) (hprime k).pos)
  have hmass_seq := hDQUE_seq p (fun k ↦ S (n k)) idx_seq hS_seq
  rw [tendsto_nhds] at hmass_seq ⊢
  intro U hU hpU
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hmass_seq U hU hpU)
  change ∀ᶠ m in Filter.atTop ⊓ Filter.principal (Set.range n),
    (if hn : 0 < m then quantumVertexMass (seqBasisToNat n B m (idx m hn)) (S m) else 0) ∈ U
  rw [Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.mpr ⟨n K, ?_⟩
  rintro m hmN ⟨k, rfl⟩
  have hkK : K ≤ k := hn.le_iff_le.mp hmN
  have hpos : 0 < n k := (hprime k).pos
  rw [dite_eq_left hpos, (seqBasisToNat_apply_seq hn B k).choose_spec]
  exact hK k hkK

end VaryingGeneratorMainTheorem

/-! ### 3. Joint Non-Vacuity Witness on Intended Domain -/

section JointNonVacuityWitness

/-- Joint intended-domain non-vacuity witness checking that all hypotheses of
`prop_circulant_dque`, `prop_spec_multiplicity_not_dvd`, and `thm_circulant_graph_no_real_dque`
are simultaneously satisfied on the concrete prime circulant graph `C_7(1, 2)` and the infinite
prime-order family `{C_p(1, 2)}_{p prime ≥ 7}`:
1. `C_7(1, 2)` is connected, `4`-regular of prime order `7` with `7 ∤ 1^2 + 2^2`.
2. `complexFourierBasis 7` is a complex orthonormal adjacency eigenbasis of `C_7(1, 2)`.
3. `SimpleGraph.cycleFourierBasis 7` is a real orthonormal adjacency eigenbasis of `C_7(1, 2)`.
4. The prime family `{p : ℕ | p.Prime ∧ 7 ≤ p}` is infinite, satisfies
   `IsRegularCirculantGenerators` for `![1, 2]`, admits complex DQUE (`complexFourierBasis`), and
   admits no real DQUE eigenbasis family. -/
theorem circulant_dque_joint_witness :
    let 𝒜 : Set ℕ := {p : ℕ | p.Prime ∧ 7 ≤ p}
    Nat.Prime 7 ∧
      IsRegularCirculantGenerators 7 ![1, 2] ∧
      ¬ (7 ∣ (1 : ℕ) ^ 2 + 2 ^ 2) ∧
      (circulantGraphFin 7 ![1, 2]).Connected ∧
      (circulantGraphFin 7 ![1, 2]).IsRegularOfDegree 4 ∧
      IsAdjEigenbasis ℂ (circulantGraphFin 7 ![1, 2]) (complexFourierBasis 7) ∧
      IsAdjEigenbasis ℝ (circulantGraphFin 7 ![1, 2]) (SimpleGraph.cycleFourierBasis 7) ∧
      𝒜.Infinite ∧
      (∀ p ∈ 𝒜, p.Prime ∧ IsRegularCirculantGenerators p ![1, 2]) ∧
      BasisFamilyExhibitsDQUE 𝒜 complexFourierBasis ∧
      ¬ BasisFamilyExhibitsDQUE 𝒜 (fun p ↦ SimpleGraph.cycleFourierBasis p) := by
  intro 𝒜
  have h7_prime : Nat.Prime 7 := by decide
  have h7_reg : IsRegularCirculantGenerators 7 ![1, 2] := (isRegularCirculantGenerators_iff 7 _).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun k ↦ by fin_cases k <;> decide⟩
  have h7_conn : (circulantGraphFin 7 ![1, 2]).Connected := by
    rw [connected_circulantGraphFin_iff]; decide
  have h7_deg : (circulantGraphFin 7 ![1, 2]).IsRegularOfDegree 4 := by
    simpa using circulantGraphFin_isRegularOfDegree h7_reg
  have h𝒜_inf : 𝒜.Infinite := by
    have hinf_primes : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    refine (hinf_primes.sdiff (Set.finite_lt_nat 7)).mono fun p hp ↦ ?_
    exact ⟨hp.1, not_lt.mp hp.2⟩
  have h𝒜_reg : ∀ p ∈ 𝒜, p.Prime ∧ IsRegularCirculantGenerators p ![1, 2] := fun p ⟨hp, hp7⟩ ↦ by
    refine ⟨hp, (isRegularCirculantGenerators_iff p _).mpr ?_⟩
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun k ↦ ?_⟩
    fin_cases k <;> simp <;> omega
  have hno_real : ¬ BasisFamilyExhibitsDQUE 𝒜 (fun p ↦ SimpleGraph.cycleFourierBasis p) :=
    thm_circulant_graph_no_real_dque h𝒜_inf (fun p hp ↦ hp.1) 1 2
      (fun p hp ↦ (h𝒜_reg p hp).2) (fun p ↦ SimpleGraph.cycleFourierBasis p)
      (fun p hp ↦ by
        have : NeZero p := ⟨hp.1.ne_zero⟩
        exact isAdjEigenbasis_cycleFourierBasis (h𝒜_reg p hp).2)
  exact ⟨h7_prime, h7_reg, by decide, h7_conn, h7_deg,
    isAdjEigenbasis_complex_circulant 7 ![1, 2], isAdjEigenbasis_cycleFourierBasis h7_reg,
    h𝒜_inf, h𝒜_reg, basisFamilyExhibitsDQUE_complexFourierBasis 𝒜, hno_real⟩

end JointNonVacuityWitness

end Papers.arxiv_2411_09028
