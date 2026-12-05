module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QuantumWalk.ContinuousWalk
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Preliminaries on Quantum Pair State Transfer and Automorphism Obstructions

This module formalizes pair states, perfect pair state transfer (PPST), pair periodicity, pretty
good pair state transfer (pair-PGST), pair strong cospectrality, and automorphism obstructions for
continuous-time quantum walks `Matrix.quantumWalk` on weighted and simple graphs from Section 2 of
Hiranmoy Pal and Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches*
(`arXiv:2402.07078`), proved under standard Lean axioms. (Theorem 1 `\label{2t_1}` is proved in
`Periodicity.lean`, and equitable partitions `\label{ep1}` are formalized in `EquitablePart.lean`.)

## Main declarations

- **Quantum walk conjugation & pair states**: `map_star_quantumWalk`, `star_quantumWalk_mulVec`,
  `norm_quantumWalk_mulVec`, `pairDiffVec`, `pairStateVec`, `AreLinearlyIndependentPairs`,
  `areLinearlyIndependentPairs_iff_linearIndependent`.
- **PPST, periodicity, pair-PGST & cospectrality**: `HasWeightedPPSTAt`, `HasWeightedPPST`,
  `IsWeightedPairPeriodicAt`, `IsWeightedPairPeriodic`, `HasWeightedPairPGSTWith`,
  `HasWeightedPairPGST`, `HasPerfectPairStateTransferAt`, `HasPerfectPairStateTransfer`,
  `IsPairPeriodicAt`, `IsPairPeriodic`, `HasPrettyGoodPairStateTransferWith`,
  `HasPrettyGoodPairStateTransfer`, `pairEigenvalueSupport`, `ArePairStronglyCospectral`.
- **Periodicity necessity, monogamy & neighborhood identity**:
  `HasWeightedPPSTAt.isWeightedPairPeriodicAt_two_mul`,
  `HasPerfectPairStateTransfer.isPairPeriodic`, `HasWeightedPPST.pair_set_eq_of_isSymm`,
  `HasPerfectPairStateTransfer.pair_set_eq`,
  `HasPrettyGoodPairStateTransfer.arePairStronglyCospectral`,
  `ArePairStronglyCospectral.card_neighborFinset_union_sub_inter_eq`.
- **Automorphisms & Cayley graphs**: `IsWeightAut`, `IsWeightAut.quantumWalk_apply`,
  `HasWeightedPairPGST.map_aut`, `HasWeightedPairPGST.aut_fix_iff`,
  `HasWeightedPairPGST.aut_pair_set_eq_iff`, `not_hasWeightedPairPGST_of_unique_fixed_point`,
  `not_hasPrettyGoodPairStateTransfer_addCayley_of_odd_card`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 2
(`\label{2s2}`, lines 122–182, excluding Theorem 1 `\label{2t_1}` in `Periodicity.lean` and
Proposition 2 `\label{ep1}` in `EquitablePart.lean`):
- `\label{equ1}`, `\label{ppgst}` (lines 123–134, 150–155): quantum walk, pair states, PPST,
  periodicity necessity, monogamy of PPST, pair-PGST, and pair strong cospectrality.
- `\label{2c1}` (Proposition 1, lines 135–138):
  `ArePairStronglyCospectral.card_neighborFinset_union_sub_inter_eq`.
- `\label{al1}`, `\label{al2}` (Lemmas 1–3, lines 156–180): stabilizer/orbit
  invariance, unique-fixed-point obstruction, and odd-order abelian Cayley non-existence.

## Formalization notes

None in this module; see `EquitablePart.lean` and `Papers/arxiv_2402_07078/README.md`
(`## Formalization Notes`) for the negative-weight sign convention in Section 2.2.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2402_07078

/-! ### 1. Continuous-Time Quantum Walk Helpers and Pair States -/

section QuantumWalkHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise complex conjugation of `A.quantumWalk t` equals `A.quantumWalk (-t)` for symmetric
real `A`. -/
theorem map_star_quantumWalk {A : Matrix V V ℝ} (hA : A.IsSymm) (t : ℝ) :
    (A.quantumWalk t).map star = A.quantumWalk (-t) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← Matrix.quantumWalk_conjTranspose hHerm]; ext u v
  simp [Matrix.conjTranspose_apply, Matrix.quantumWalk_apply_comm hHerm t u v]

/-- Complex conjugation of `A.quantumWalk t *ᵥ x` equals `A.quantumWalk (-t) *ᵥ star x` for
symmetric real `A`. -/
theorem star_quantumWalk_mulVec {A : Matrix V V ℝ} (hA : A.IsSymm) (t : ℝ) (x : V → ℂ) :
    star (A.quantumWalk t *ᵥ x) = A.quantumWalk (-t) *ᵥ star x := by
  rw [← map_star_quantumWalk hA]; ext u; simp [Matrix.mulVec, dotProduct]

/-- Euclidean `ℓ²`-norm preservation under `A.quantumWalk t` for symmetric real `A`. -/
theorem norm_quantumWalk_mulVec {A : Matrix V V ℝ} (hA : A.IsSymm) (t : ℝ) (x : V → ℂ) :
    ∑ v : V, ‖(A.quantumWalk t *ᵥ x) v‖ ^ 2 = ∑ v : V, ‖x v‖ ^ 2 := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hre := congrArg Complex.re <|
    show star (A.quantumWalk t *ᵥ x) ⬝ᵥ (A.quantumWalk t *ᵥ x) = star x ⬝ᵥ x by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.quantumWalk_conjTranspose_mul hHerm, Matrix.vecMul_one]
  have hnorm (y : V → ℂ) : (star y ⬝ᵥ y).re = ∑ v : V, ‖y v‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rwa [hnorm, hnorm] at hre

end QuantumWalkHelpers

section PairDiffRing

variable {V R : Type*} [DecidableEq V] [Ring R]

/-- Unnormalized pair difference vector `e_a - e_b` over a ring `R`. -/
def pairDiffVec (a b : V) : V → R := Pi.single a 1 - Pi.single b 1

theorem pairDiffVec_def (a b : V) :
    (pairDiffVec a b : V → R) = Pi.single a 1 - Pi.single b 1 := by rfl

@[simp, grind =]
theorem pairDiffVec_apply (a b v : V) :
    (pairDiffVec a b : V → R) v = (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
  simp [pairDiffVec_def, Pi.single_apply]

@[simp, grind =]
theorem pairDiffVec_self (a : V) : (pairDiffVec a a : V → R) = 0 := sub_self _

/-- Antisymmetry `e_b - e_a = -(e_a - e_b)` of `pairDiffVec`. -/
theorem pairDiffVec_swap (a b : V) : (pairDiffVec b a : V → R) = -pairDiffVec a b := by
  rw [pairDiffVec_def, pairDiffVec_def, neg_sub]

/-- Nonvanishing of `pairDiffVec a b` over a nontrivial ring when `a ≠ b`. -/
theorem pairDiffVec_ne_zero [Nontrivial R] {a b : V} (h : a ≠ b) :
    (pairDiffVec a b : V → R) ≠ 0 := fun h0 ↦ by have ha := congrFun h0 a; simp [h] at ha

end PairDiffRing

section PairStates

variable {V : Type*}

/-- Two vertex pairs `(a, b)` and `(c, d)` form distinct non-degenerate unordered pairs. -/
def AreLinearlyIndependentPairs (a b c d : V) : Prop :=
  a ≠ b ∧ c ≠ d ∧ ({a, b} : Set V) ≠ {c, d}

theorem areLinearlyIndependentPairs_def (a b c d : V) :
    AreLinearlyIndependentPairs a b c d ↔ a ≠ b ∧ c ≠ d ∧ ({a, b} : Set V) ≠ {c, d} := Iff.rfl

@[simp, grind =]
theorem areLinearlyIndependentPairs_iff (a b c d : V) :
    AreLinearlyIndependentPairs a b c d ↔ a ≠ b ∧ c ≠ d ∧ ({a, b} : Set V) ≠ {c, d} := Iff.rfl

theorem AreLinearlyIndependentPairs.swap_left {a b c d : V}
    (h : AreLinearlyIndependentPairs a b c d) : AreLinearlyIndependentPairs b a c d :=
  ⟨h.1.symm, h.2.1, by rw [Set.pair_comm]; exact h.2.2⟩

theorem AreLinearlyIndependentPairs.swap_right {a b c d : V}
    (h : AreLinearlyIndependentPairs a b c d) : AreLinearlyIndependentPairs a b d c :=
  ⟨h.1, h.2.1.symm, by rw [Set.pair_comm d c]; exact h.2.2⟩

theorem AreLinearlyIndependentPairs.symm {a b c d : V}
    (h : AreLinearlyIndependentPairs a b c d) : AreLinearlyIndependentPairs c d a b :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem areLinearlyIndependentPairs_swap_left (a b c d : V) :
    AreLinearlyIndependentPairs b a c d ↔ AreLinearlyIndependentPairs a b c d :=
  ⟨AreLinearlyIndependentPairs.swap_left, AreLinearlyIndependentPairs.swap_left⟩

theorem areLinearlyIndependentPairs_swap_right (a b c d : V) :
    AreLinearlyIndependentPairs a b d c ↔ AreLinearlyIndependentPairs a b c d :=
  ⟨AreLinearlyIndependentPairs.swap_right, AreLinearlyIndependentPairs.swap_right⟩

theorem areLinearlyIndependentPairs_comm (a b c d : V) :
    AreLinearlyIndependentPairs c d a b ↔ AreLinearlyIndependentPairs a b c d :=
  ⟨AreLinearlyIndependentPairs.symm, AreLinearlyIndependentPairs.symm⟩

private lemma pair_set_eq_iff_cases {a b c d : V} (hab : a ≠ b) :
    ({a, b} : Set V) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha : a = c ∨ a = d := by simpa using (Set.ext_iff.mp h a).mp (Set.mem_insert a _)
    have hb : b = c ∨ b = d := by
      simpa using (Set.ext_iff.mp h b).mp (Set.mem_insert_of_mem a (Set.mem_singleton b))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [rfl, Set.pair_comm _ _]

variable [DecidableEq V]

@[simp]
theorem star_pairDiffVec (a b : V) : star (pairDiffVec a b : V → ℂ) = pairDiffVec a b := by
  ext v; by_cases hva : v = a <;> by_cases hvb : v = b <;> simp [hva, hvb]

/-- Compatibility of real-to-complex matrix coercion with `pairDiffVec`. -/
theorem map_ofRealHom_mulVec_pairDiffVec {W : Type*} [Fintype V] (M : Matrix W V ℝ) (a b : V) :
    M.map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ) =
      fun w ↦ ((M *ᵥ pairDiffVec a b) w : ℂ) := by
  rw [pairDiffVec_def, pairDiffVec_def, Matrix.mulVec_sub, Matrix.mulVec_sub]
  simp only [Matrix.mulVec_single_one]; ext w; simp

/-- Squared `ℓ²`-norm `∑ v, ‖(e_a - e_b) v‖ ^ 2 = 2` for `a ≠ b`. -/
theorem sum_norm_sq_pairDiffVec_of_ne [Fintype V] {a b : V} (hab : a ≠ b) :
    ∑ v : V, ‖(pairDiffVec a b : V → ℂ) v‖ ^ 2 = 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))]
  · rw [Finset.sum_pair hab]; simp [hab, hab.symm]; norm_num
  · intro v _ hv; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; simp [hv.1, hv.2]

/-- Scalar proportionality criterion for complex pair difference vectors when `a ≠ b`, `c ≠ d`. -/
theorem pairDiffVec_eq_smul_iff {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (α : ℂ) :
    (pairDiffVec a b : V → ℂ) = α • pairDiffVec c d ↔
      (a = c ∧ b = d ∧ α = 1) ∨ (a = d ∧ b = c ∧ α = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha := congrFun h a; have hb := congrFun h b
    simp only [pairDiffVec_apply, hab, hab.symm, ↓reduceIte, sub_zero, zero_sub, Pi.smul_apply,
      smul_eq_mul] at ha hb
    have hacd : a = c ∨ a = d := by by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at ha
    have hbcd : b = c ∨ b = d := by by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hb
    rcases hacd with rfl | rfl <;> rcases hbcd with rfl | rfl
    · exact absurd rfl hab
    · simp only [↓reduceIte, hab, sub_zero, mul_one] at ha; exact Or.inl ⟨rfl, rfl, ha.symm⟩
    · simp only [hab, ↓reduceIte, zero_sub, mul_neg, mul_one] at ha
      exact Or.inr ⟨rfl, rfl, by linear_combination ha⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact (one_smul _ _).symm
    · rw [neg_one_smul, ← pairDiffVec_swap]

private lemma pair_set_eq_of_pairDiffVec_eq_smul {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    {α : ℂ} (h : (pairDiffVec a b : V → ℂ) = α • pairDiffVec c d) :
    ({a, b} : Set V) = {c, d} := by
  rcases (pairDiffVec_eq_smul_iff hab hcd α).mp h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  exacts [rfl, Set.pair_comm _ _]

/-- Normalized quantum pair state `(1 / √2) (e_a - e_b)` in `V → ℂ`. -/
noncomputable def pairStateVec (a b : V) : V → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • pairDiffVec a b

theorem pairStateVec_def (a b : V) :
    pairStateVec a b = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pairDiffVec a b := by rfl

@[simp, grind =]
theorem pairStateVec_apply (a b v : V) :
    pairStateVec a b v = ((1 / Real.sqrt 2 : ℝ) : ℂ) * pairDiffVec a b v := by rfl

@[simp, grind =]
theorem pairStateVec_self (a : V) : pairStateVec a a = 0 := by simp [pairStateVec_def]

/-- Antisymmetry of `pairStateVec` under swapping vertices. -/
theorem pairStateVec_swap (a b : V) : pairStateVec b a = -pairStateVec a b := by
  rw [pairStateVec_def, pairStateVec_def, pairDiffVec_swap, smul_neg]

private lemma inv_sqrt_two_complex_ne_zero : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))

/-- Equivalence of `AreLinearlyIndependentPairs a b c d` with `ℂ`-linear independence of
`pairStateVec a b` and `pairStateVec c d`. -/
theorem areLinearlyIndependentPairs_iff_linearIndependent (a b c d : V) :
    AreLinearlyIndependentPairs a b c d ↔
      a ≠ b ∧ c ≠ d ∧ LinearIndependent ℂ ![pairStateVec a b, pairStateVec c d] := by
  rw [areLinearlyIndependentPairs_iff]
  refine and_congr_right fun hab ↦ and_congr_right fun hcd ↦ ?_
  rw [Fintype.linearIndependent_iff]; refine ⟨fun hne g hg ↦ ?_, fun hli heq ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pairStateVec_def,
      smul_comm (g _), ← smul_add] at hg
    have hg' := (smul_eq_zero.mp hg).resolve_left inv_sqrt_two_complex_ne_zero
    have hg0 : g 0 = 0 := by
      by_contra h0
      refine hne (pair_set_eq_of_pairDiffVec_eq_smul hab hcd (α := -(g 0)⁻¹ * g 1) ?_)
      ext v; have hv := congrFun hg' v
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hv ⊢
      calc (pairDiffVec a b : V → ℂ) v = (g 0)⁻¹ * (g 0 * pairDiffVec a b v) := by
            rw [inv_mul_cancel_left₀ h0]
        _ = (-(g 0)⁻¹ * g 1) * pairDiffVec c d v := by linear_combination (g 0)⁻¹ * hv
    rw [hg0, zero_smul, zero_add] at hg'
    have hg1 := (smul_eq_zero.mp hg').resolve_right (pairDiffVec_ne_zero hcd)
    intro i; fin_cases i <;> assumption
  · rcases (pair_set_eq_iff_cases hab).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 := hli ![1, -1] (by simp [Fin.sum_univ_two]) 0; norm_num at h0
    · have h0 := hli ![1, 1] (by simp [Fin.sum_univ_two, pairStateVec_swap a b]) 0; norm_num at h0

end PairStates

/-! ### 2. Weighted and Simple PPST, Pair Periodicity, Pair-PGST, and Cospectrality -/

section WeightedTransfer

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mulVec_pairStateVec_eq_smul_iff (M : Matrix V V ℂ) (a b c d : V) (γ : ℂ) :
    M *ᵥ pairStateVec a b = γ • pairStateVec c d ↔ M *ᵥ pairDiffVec a b = γ • pairDiffVec c d := by
  simp only [pairStateVec_def, Matrix.mulVec_smul, smul_comm γ]
  exact ⟨fun h ↦ smul_right_injective _ inv_sqrt_two_complex_ne_zero h, congrArg _⟩

private lemma tendsto_sum_norm_sq_of_quantumWalk {A : Matrix V V ℝ} (hA : A.IsSymm)
    {t : ℕ → ℝ} {x y : V → ℂ}
    (ht : Filter.Tendsto (fun k ↦ A.quantumWalk (t k) *ᵥ x) Filter.atTop (𝓝 y)) :
    ∑ v : V, ‖y v‖ ^ 2 = ∑ v : V, ‖x v‖ ^ 2 := by
  have hcont : Continuous (fun z : V → ℂ ↦ ∑ v : V, ‖z v‖ ^ 2) := by fun_prop
  exact tendsto_nhds_unique ((hcont.tendsto y).comp ht)
    (by simp_rw [Function.comp_def, norm_quantumWalk_mulVec hA]; exact tendsto_const_nhds)

omit [DecidableEq V] in
private lemma tendsto_zero_of_sum_norm_sq {f : ℕ → V → ℂ}
    (h : Filter.Tendsto (fun k ↦ ∑ v : V, ‖f k v‖ ^ 2) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun w ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp <| squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ Finset.single_le_sum (f := fun v ↦ ‖f k v‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ w)) h

/-- Weighted perfect pair state transfer (PPST) for `A` from `(a, b)` to `(c, d)` at time `τ`. -/
def HasWeightedPPSTAt (A : Matrix V V ℝ) (a b c d : V) (τ : ℝ) : Prop :=
  AreLinearlyIndependentPairs a b c d ∧
    ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d

theorem hasWeightedPPSTAt_def (A : Matrix V V ℝ) (a b c d : V) (τ : ℝ) :
    HasWeightedPPSTAt A a b c d τ ↔ AreLinearlyIndependentPairs a b c d ∧
      ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d := Iff.rfl

theorem hasWeightedPPSTAt_iff_pairStateVec (A : Matrix V V ℝ) (a b c d : V) (τ : ℝ) :
    HasWeightedPPSTAt A a b c d τ ↔ AreLinearlyIndependentPairs a b c d ∧
      ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairStateVec a b = γ • pairStateVec c d := by
  simp only [hasWeightedPPSTAt_def, mulVec_pairStateVec_eq_smul_iff]

/-- Any phase realizing `A.quantumWalk τ *ᵥ (e_a - e_b) = γ • (e_c - e_d)` on symmetric `A` has
unit modulus. -/
theorem norm_eq_one_of_quantumWalk_pairDiffVec {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) {τ : ℝ} {γ : ℂ}
    (h : A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d) : ‖γ‖ = 1 := by
  have hsum := norm_quantumWalk_mulVec hA τ (pairDiffVec a b)
  rw [h, sum_norm_sq_pairDiffVec_of_ne hab] at hsum
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    sum_norm_sq_pairDiffVec_of_ne hcd] at hsum
  nlinarith [norm_nonneg γ]

private lemma quantumWalk_pairDiffVec_symm {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) {τ : ℝ} {γ : ℂ}
    (h : A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d) :
    A.quantumWalk τ *ᵥ pairDiffVec c d = γ • pairDiffVec a b := by
  have hγ := norm_eq_one_of_quantumWalk_pairDiffVec hA hab hcd h
  have hconj : A.quantumWalk (-τ) *ᵥ pairDiffVec a b = star γ • pairDiffVec c d := by
    simpa [star_quantumWalk_mulVec hA] using congrArg star h
  have hstep : (pairDiffVec a b : V → ℂ) = star γ • (A.quantumWalk τ *ᵥ pairDiffVec c d) :=
    calc (pairDiffVec a b : V → ℂ) = A.quantumWalk (τ + -τ) *ᵥ pairDiffVec a b := by simp
      _ = star γ • (A.quantumWalk τ *ᵥ pairDiffVec c d) := by
          rw [Matrix.quantumWalk_add, ← Matrix.mulVec_mulVec, hconj, Matrix.mulVec_smul]
  have hunit : γ * star γ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow,
      Complex.ofReal_one]
  have hsmul := congrArg (γ • ·) hstep; rwa [smul_smul, hunit, one_smul, eq_comm] at hsmul

/-- Weighted PPST never occurs at time `0`. -/
theorem HasWeightedPPSTAt.ne_zero {A : Matrix V V ℝ} {a b c d : V} {τ : ℝ}
    (h : HasWeightedPPSTAt A a b c d τ) : τ ≠ 0 := fun h0 ↦ by
  obtain ⟨⟨hab, hcd, hne⟩, γ, hmul⟩ := h
  rw [h0, Matrix.quantumWalk_zero, Matrix.one_mulVec] at hmul
  exact hne (pair_set_eq_of_pairDiffVec_eq_smul hab hcd hmul)

theorem HasWeightedPPSTAt.neg {A : Matrix V V ℝ} (hA : A.IsSymm) {a b c d : V} {τ : ℝ}
    (h : HasWeightedPPSTAt A a b c d τ) : HasWeightedPPSTAt A a b c d (-τ) :=
  let ⟨hlip, γ, hmul⟩ := h
  ⟨hlip, star γ, by simpa [star_quantumWalk_mulVec hA] using congrArg star hmul⟩

theorem HasWeightedPPSTAt.symm {A : Matrix V V ℝ} (hA : A.IsSymm) {a b c d : V} {τ : ℝ}
    (h : HasWeightedPPSTAt A a b c d τ) : HasWeightedPPSTAt A c d a b τ :=
  let ⟨hlip, γ, hmul⟩ := h
  ⟨hlip.symm, γ, quantumWalk_pairDiffVec_symm hA hlip.1 hlip.2.1 hmul⟩

/-- Weighted perfect pair state transfer (PPST) at some real time `τ`. -/
def HasWeightedPPST (A : Matrix V V ℝ) (a b c d : V) : Prop :=
  ∃ τ : ℝ, HasWeightedPPSTAt A a b c d τ

theorem hasWeightedPPST_def (A : Matrix V V ℝ) (a b c d : V) :
    HasWeightedPPST A a b c d ↔ ∃ τ : ℝ, HasWeightedPPSTAt A a b c d τ := Iff.rfl

/-- For symmetric `A`, weighted PPST occurs at some real `τ` iff it occurs at some `τ > 0`. -/
theorem hasWeightedPPST_iff_exists_pos {A : Matrix V V ℝ} (hA : A.IsSymm) (a b c d : V) :
    HasWeightedPPST A a b c d ↔ ∃ τ > 0, HasWeightedPPSTAt A a b c d τ := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨τ, _, hτ⟩ ↦ ⟨τ, hτ⟩⟩
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · exact ⟨-τ, neg_pos.mpr hlt, hτ.neg hA⟩
  · exact absurd rfl hτ.ne_zero
  · exact ⟨τ, hgt, hτ⟩

theorem HasWeightedPPST.symm {A : Matrix V V ℝ} (hA : A.IsSymm) {a b c d : V}
    (h : HasWeightedPPST A a b c d) : HasWeightedPPST A c d a b := h.imp fun _ hτ ↦ hτ.symm hA

theorem HasWeightedPPST.swap_left {A : Matrix V V ℝ} {a b c d : V}
    (h : HasWeightedPPST A a b c d) : HasWeightedPPST A b a c d :=
  h.imp fun _ ⟨hlip, γ, hmul⟩ ↦
    ⟨hlip.swap_left, -γ, by rw [pairDiffVec_swap, Matrix.mulVec_neg, hmul, neg_smul]⟩

theorem HasWeightedPPST.swap_right {A : Matrix V V ℝ} {a b c d : V}
    (h : HasWeightedPPST A a b c d) : HasWeightedPPST A a b d c :=
  h.imp fun _ ⟨hlip, γ, hmul⟩ ↦
    ⟨hlip.swap_right, -γ, by rw [hmul, pairDiffVec_swap d c, smul_neg, neg_smul]⟩

/-- Weighted pair periodicity at `(a, b)` at nonzero time `τ`. -/
def IsWeightedPairPeriodicAt (A : Matrix V V ℝ) (a b : V) (τ : ℝ) : Prop :=
  a ≠ b ∧ τ ≠ 0 ∧ ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec a b

theorem isWeightedPairPeriodicAt_def (A : Matrix V V ℝ) (a b : V) (τ : ℝ) :
    IsWeightedPairPeriodicAt A a b τ ↔ a ≠ b ∧ τ ≠ 0 ∧
      ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec a b := Iff.rfl

theorem isWeightedPairPeriodicAt_iff_pairStateVec (A : Matrix V V ℝ) (a b : V) (τ : ℝ) :
    IsWeightedPairPeriodicAt A a b τ ↔ a ≠ b ∧ τ ≠ 0 ∧
      ∃ γ : ℂ, A.quantumWalk τ *ᵥ pairStateVec a b = γ • pairStateVec a b := by
  simp only [isWeightedPairPeriodicAt_def, mulVec_pairStateVec_eq_smul_iff]

theorem IsWeightedPairPeriodicAt.neg {A : Matrix V V ℝ} (hA : A.IsSymm) {a b : V} {τ : ℝ}
    (h : IsWeightedPairPeriodicAt A a b τ) : IsWeightedPairPeriodicAt A a b (-τ) :=
  let ⟨hab, hτ, γ, hmul⟩ := h
  ⟨hab, neg_ne_zero.mpr hτ, star γ,
    by simpa [star_quantumWalk_mulVec hA] using congrArg star hmul⟩

/-- Weighted pair periodicity at `(a, b)` at some nonzero time. -/
def IsWeightedPairPeriodic (A : Matrix V V ℝ) (a b : V) : Prop :=
  ∃ τ : ℝ, IsWeightedPairPeriodicAt A a b τ

theorem isWeightedPairPeriodic_def (A : Matrix V V ℝ) (a b : V) :
    IsWeightedPairPeriodic A a b ↔ ∃ τ : ℝ, IsWeightedPairPeriodicAt A a b τ := Iff.rfl

/-- For symmetric `A`, weighted pair periodicity holds iff it holds at some `τ > 0`. -/
theorem isWeightedPairPeriodic_iff_exists_pos {A : Matrix V V ℝ} (hA : A.IsSymm) (a b : V) :
    IsWeightedPairPeriodic A a b ↔ ∃ τ > 0, IsWeightedPairPeriodicAt A a b τ := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨τ, _, hτ⟩ ↦ ⟨τ, hτ⟩⟩
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · exact ⟨-τ, neg_pos.mpr hlt, hτ.neg hA⟩
  · exact absurd rfl hτ.2.1
  · exact ⟨τ, hgt, hτ⟩

/-- Weighted pretty good pair state transfer (pair-PGST) with phase `γ` along `t : ℕ → ℝ`. -/
def HasWeightedPairPGSTWith (A : Matrix V V ℝ) (a b c d : V) (γ : ℂ) (t : ℕ → ℝ) : Prop :=
  AreLinearlyIndependentPairs a b c d ∧
    Filter.Tendsto (fun k ↦ A.quantumWalk (t k) *ᵥ pairDiffVec a b) Filter.atTop
      (𝓝 (γ • pairDiffVec c d))

theorem hasWeightedPairPGSTWith_def (A : Matrix V V ℝ) (a b c d : V) (γ : ℂ) (t : ℕ → ℝ) :
    HasWeightedPairPGSTWith A a b c d γ t ↔ AreLinearlyIndependentPairs a b c d ∧
      Filter.Tendsto (fun k ↦ A.quantumWalk (t k) *ᵥ pairDiffVec a b) Filter.atTop
        (𝓝 (γ • pairDiffVec c d)) := Iff.rfl

theorem hasWeightedPairPGSTWith_iff_pairStateVec (A : Matrix V V ℝ) (a b c d : V) (γ : ℂ)
    (t : ℕ → ℝ) :
    HasWeightedPairPGSTWith A a b c d γ t ↔ AreLinearlyIndependentPairs a b c d ∧
      Filter.Tendsto (fun k ↦ A.quantumWalk (t k) *ᵥ pairStateVec a b) Filter.atTop
        (𝓝 (γ • pairStateVec c d)) := by
  rw [hasWeightedPairPGSTWith_def]; refine and_congr_right fun _ ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · simpa only [pairStateVec_def, Matrix.mulVec_smul, smul_comm γ] using
      ht.const_smul ((1 / Real.sqrt 2 : ℝ) : ℂ)
  · simpa only [pairStateVec_def, Matrix.mulVec_smul, smul_comm γ,
      inv_smul_smul₀ inv_sqrt_two_complex_ne_zero] using
      ht.const_smul (((1 / Real.sqrt 2 : ℝ) : ℂ))⁻¹

/-- Any pair-PGST phase `γ` on a symmetric matrix `A` satisfies `‖γ‖ = 1`. -/
theorem HasWeightedPairPGSTWith.norm_phase_eq_one {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} {γ : ℂ} {t : ℕ → ℝ} (h : HasWeightedPairPGSTWith A a b c d γ t) :
    ‖γ‖ = 1 := by
  have heq := tendsto_sum_norm_sq_of_quantumWalk hA h.2
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    sum_norm_sq_pairDiffVec_of_ne h.1.1, sum_norm_sq_pairDiffVec_of_ne h.1.2.1] at heq
  nlinarith [norm_nonneg γ]

/-- Time-reversed symmetry of `HasWeightedPairPGSTWith` via `A.quantumWalk (-t k)`. -/
theorem HasWeightedPairPGSTWith.symm_neg {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} {γ : ℂ} {t : ℕ → ℝ} (h : HasWeightedPairPGSTWith A a b c d γ t) :
    HasWeightedPairPGSTWith A c d a b (star γ) (fun k ↦ -t k) := by
  have hγ : ‖γ‖ = 1 := h.norm_phase_eq_one hA
  have hunit : star γ * γ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow,
      Complex.ofReal_one]
  let y : ℕ → V → ℂ := fun k ↦ A.quantumWalk (t k) *ᵥ pairDiffVec a b - γ • pairDiffVec c d
  have hy : Filter.Tendsto y Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using h.2.sub (tendsto_const_nhds (x := γ • (pairDiffVec c d : V → ℂ)))
  have hcont : Continuous (fun x : V → ℂ ↦ ∑ v : V, ‖x v‖ ^ 2) := by fun_prop
  have hz : Filter.Tendsto (fun k ↦ A.quantumWalk (-t k) *ᵥ y k) Filter.atTop (𝓝 0) :=
    tendsto_zero_of_sum_norm_sq <| by
      simp_rw [norm_quantumWalk_mulVec hA]
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hy
  have hstep := by
    simpa only [smul_zero, sub_zero] using
      (tendsto_const_nhds (x := star γ • (pairDiffVec a b : V → ℂ))).sub (hz.const_smul (star γ))
  have heq : (fun k ↦ A.quantumWalk (-t k) *ᵥ (pairDiffVec c d : V → ℂ)) =
      fun k ↦ star γ • (pairDiffVec a b : V → ℂ) -
        star γ • (A.quantumWalk (-t k) *ᵥ y k) := funext fun k ↦ by
    dsimp only [y]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.quantumWalk_add,
      neg_add_cancel, Matrix.quantumWalk_zero, Matrix.one_mulVec, smul_sub, smul_smul, hunit,
      one_smul, sub_sub_cancel]
  exact ⟨h.1.symm, heq ▸ hstep⟩

/-- Symmetry of `HasWeightedPairPGSTWith` along the same sequence `t` and phase `γ`. -/
theorem HasWeightedPairPGSTWith.symm {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} {γ : ℂ} {t : ℕ → ℝ} (h : HasWeightedPairPGSTWith A a b c d γ t) :
    HasWeightedPairPGSTWith A c d a b γ t := by
  have hneg := h.symm_neg hA
  have hcont : Continuous (star : (V → ℂ) → (V → ℂ)) :=
    continuous_pi fun v ↦ Complex.continuous_conj.comp (continuous_apply v)
  have heq (k : ℕ) : star (A.quantumWalk (-t k) *ᵥ (pairDiffVec c d : V → ℂ)) =
      A.quantumWalk (t k) *ᵥ pairDiffVec c d := by
    rw [star_quantumWalk_mulVec hA, neg_neg, star_pairDiffVec]
  exact ⟨hneg.1, by simpa [Function.comp_def, heq, star_smul] using (hcont.tendsto _).comp hneg.2⟩

/-- Weighted pretty good pair state transfer (pair-PGST) between `(a, b)` and `(c, d)`. -/
def HasWeightedPairPGST (A : Matrix V V ℝ) (a b c d : V) : Prop :=
  ∃ γ : ℂ, ∃ t : ℕ → ℝ, HasWeightedPairPGSTWith A a b c d γ t

theorem hasWeightedPairPGST_def (A : Matrix V V ℝ) (a b c d : V) :
    HasWeightedPairPGST A a b c d ↔
      ∃ γ : ℂ, ∃ t : ℕ → ℝ, HasWeightedPairPGSTWith A a b c d γ t := Iff.rfl

theorem HasWeightedPairPGST.symm {A : Matrix V V ℝ} (hA : A.IsSymm) {a b c d : V}
    (h : HasWeightedPairPGST A a b c d) : HasWeightedPairPGST A c d a b :=
  let ⟨γ, t, ht⟩ := h; ⟨γ, t, ht.symm hA⟩

theorem HasWeightedPairPGST.swap_left {A : Matrix V V ℝ} {a b c d : V}
    (h : HasWeightedPairPGST A a b c d) : HasWeightedPairPGST A b a c d :=
  let ⟨γ, t, hlip, ht⟩ := h
  ⟨-γ, t, hlip.swap_left, by simpa [pairDiffVec_swap b a, Matrix.mulVec_neg, neg_smul] using ht.neg⟩

theorem HasWeightedPairPGST.swap_right {A : Matrix V V ℝ} {a b c d : V}
    (h : HasWeightedPairPGST A a b c d) : HasWeightedPairPGST A a b d c :=
  let ⟨γ, t, hlip, ht⟩ := h
  ⟨-γ, t, hlip.swap_right, by simpa [pairDiffVec_swap d c, smul_neg, neg_smul] using ht⟩

theorem HasWeightedPPSTAt.hasWeightedPairPGSTWith {A : Matrix V V ℝ} {a b c d : V} {τ : ℝ}
    (h : HasWeightedPPSTAt A a b c d τ) :
    ∃ γ : ℂ, HasWeightedPairPGSTWith A a b c d γ (fun _ ↦ τ) :=
  let ⟨hlip, γ, hmul⟩ := h; ⟨γ, hlip, by simp [hmul]⟩

/-- Weighted PPST implies weighted pair-PGST. -/
theorem HasWeightedPPST.hasWeightedPairPGST {A : Matrix V V ℝ} {a b c d : V}
    (h : HasWeightedPPST A a b c d) : HasWeightedPairPGST A a b c d :=
  let ⟨τ, hτ⟩ := h; let ⟨γ, hγ⟩ := hτ.hasWeightedPairPGSTWith; ⟨γ, fun _ ↦ τ, hγ⟩

end WeightedTransfer

section SimpleTransfer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Perfect pair state transfer (PPST) on a simple graph `G` at time `τ`. -/
def HasPerfectPairStateTransferAt (a b c d : V) (τ : ℝ) : Prop :=
  AreLinearlyIndependentPairs a b c d ∧
    ∃ γ : ℂ, G.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d

theorem hasPerfectPairStateTransferAt_def (a b c d : V) (τ : ℝ) :
    HasPerfectPairStateTransferAt G a b c d τ ↔ AreLinearlyIndependentPairs a b c d ∧
      ∃ γ : ℂ, G.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec c d := Iff.rfl

@[simp]
theorem hasPerfectPairStateTransferAt_iff_weighted (a b c d : V) (τ : ℝ) :
    HasPerfectPairStateTransferAt G a b c d τ ↔ HasWeightedPPSTAt (G.adjMatrix ℝ) a b c d τ := by
  simp [hasPerfectPairStateTransferAt_def, hasWeightedPPSTAt_def, G.adjMatrix_quantumWalk]

/-- Perfect pair state transfer (PPST) on a simple graph `G`. -/
def HasPerfectPairStateTransfer (a b c d : V) : Prop :=
  ∃ τ : ℝ, HasPerfectPairStateTransferAt G a b c d τ

theorem hasPerfectPairStateTransfer_def (a b c d : V) :
    HasPerfectPairStateTransfer G a b c d ↔ ∃ τ : ℝ, HasPerfectPairStateTransferAt G a b c d τ :=
  Iff.rfl

@[simp]
theorem hasPerfectPairStateTransfer_iff_weighted (a b c d : V) :
    HasPerfectPairStateTransfer G a b c d ↔ HasWeightedPPST (G.adjMatrix ℝ) a b c d := by
  simp [hasPerfectPairStateTransfer_def, hasWeightedPPST_def]

/-- Simple-graph PPST occurs at some real `τ` iff it occurs at some `τ > 0`. -/
theorem hasPerfectPairStateTransfer_iff_exists_pos (a b c d : V) :
    HasPerfectPairStateTransfer G a b c d ↔ ∃ τ > 0, HasPerfectPairStateTransferAt G a b c d τ := by
  simp [hasWeightedPPST_iff_exists_pos G.isSymm_adjMatrix]

/-- Pair periodicity on a simple graph `G` at `(a, b)` at nonzero time `τ`. -/
def IsPairPeriodicAt (a b : V) (τ : ℝ) : Prop :=
  a ≠ b ∧ τ ≠ 0 ∧ ∃ γ : ℂ, G.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec a b

theorem isPairPeriodicAt_def (a b : V) (τ : ℝ) :
    IsPairPeriodicAt G a b τ ↔
      a ≠ b ∧ τ ≠ 0 ∧ ∃ γ : ℂ, G.quantumWalk τ *ᵥ pairDiffVec a b = γ • pairDiffVec a b := Iff.rfl

@[simp]
theorem isPairPeriodicAt_iff_weighted (a b : V) (τ : ℝ) :
    IsPairPeriodicAt G a b τ ↔ IsWeightedPairPeriodicAt (G.adjMatrix ℝ) a b τ := by
  simp [isPairPeriodicAt_def, isWeightedPairPeriodicAt_def, G.adjMatrix_quantumWalk]

/-- Pair periodicity on a simple graph `G` at `(a, b)`. -/
def IsPairPeriodic (a b : V) : Prop := ∃ τ : ℝ, IsPairPeriodicAt G a b τ

theorem isPairPeriodic_def (a b : V) :
    IsPairPeriodic G a b ↔ ∃ τ : ℝ, IsPairPeriodicAt G a b τ := Iff.rfl

@[simp]
theorem isPairPeriodic_iff_weighted (a b : V) :
    IsPairPeriodic G a b ↔ IsWeightedPairPeriodic (G.adjMatrix ℝ) a b := by
  simp [isPairPeriodic_def, isWeightedPairPeriodic_def]

/-- Simple-graph pair periodicity holds iff it holds at some `τ > 0`. -/
theorem isPairPeriodic_iff_exists_pos (a b : V) :
    IsPairPeriodic G a b ↔ ∃ τ > 0, IsPairPeriodicAt G a b τ := by
  simp [isWeightedPairPeriodic_iff_exists_pos G.isSymm_adjMatrix]

/-- Pretty good pair state transfer on a simple graph `G` with phase `γ` along `t : ℕ → ℝ`. -/
def HasPrettyGoodPairStateTransferWith (a b c d : V) (γ : ℂ) (t : ℕ → ℝ) : Prop :=
  AreLinearlyIndependentPairs a b c d ∧
    Filter.Tendsto (fun k ↦ G.quantumWalk (t k) *ᵥ pairDiffVec a b) Filter.atTop
      (𝓝 (γ • pairDiffVec c d))

theorem hasPrettyGoodPairStateTransferWith_def (a b c d : V) (γ : ℂ) (t : ℕ → ℝ) :
    HasPrettyGoodPairStateTransferWith G a b c d γ t ↔ AreLinearlyIndependentPairs a b c d ∧
      Filter.Tendsto (fun k ↦ G.quantumWalk (t k) *ᵥ pairDiffVec a b) Filter.atTop
        (𝓝 (γ • pairDiffVec c d)) := Iff.rfl

@[simp]
theorem hasPrettyGoodPairStateTransferWith_iff_weighted (a b c d : V) (γ : ℂ) (t : ℕ → ℝ) :
    HasPrettyGoodPairStateTransferWith G a b c d γ t ↔
      HasWeightedPairPGSTWith (G.adjMatrix ℝ) a b c d γ t := by
  simp [hasPrettyGoodPairStateTransferWith_def, hasWeightedPairPGSTWith_def,
    G.adjMatrix_quantumWalk]

/-- Pretty good pair state transfer (pair-PGST) on a simple graph `G`. -/
def HasPrettyGoodPairStateTransfer (a b c d : V) : Prop :=
  ∃ γ : ℂ, ∃ t : ℕ → ℝ, HasPrettyGoodPairStateTransferWith G a b c d γ t

theorem hasPrettyGoodPairStateTransfer_def (a b c d : V) :
    HasPrettyGoodPairStateTransfer G a b c d ↔
      ∃ γ : ℂ, ∃ t : ℕ → ℝ, HasPrettyGoodPairStateTransferWith G a b c d γ t := Iff.rfl

@[simp]
theorem hasPrettyGoodPairStateTransfer_iff_weighted (a b c d : V) :
    HasPrettyGoodPairStateTransfer G a b c d ↔ HasWeightedPairPGST (G.adjMatrix ℝ) a b c d := by
  simp [hasPrettyGoodPairStateTransfer_def, hasWeightedPairPGST_def]

/-- Eigenvalue support `\sigma_{ab}` of the pair `(a, b)` in a simple graph `G`. -/
noncomputable def pairEigenvalueSupport (a b : V) : Finset ℝ :=
  G.spectrumMultiset.toFinset.filter (fun θ ↦ G.spectralProj θ *ᵥ pairDiffVec a b ≠ 0)

theorem pairEigenvalueSupport_def (a b : V) :
    pairEigenvalueSupport G a b =
      G.spectrumMultiset.toFinset.filter (fun θ ↦ G.spectralProj θ *ᵥ pairDiffVec a b ≠ 0) := by
  rfl

@[simp, grind =]
theorem mem_pairEigenvalueSupport_iff (a b : V) (θ : ℝ) :
    θ ∈ pairEigenvalueSupport G a b ↔ G.spectralProj θ *ᵥ pairDiffVec a b ≠ 0 := by
  rw [pairEigenvalueSupport_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
  by_contra hnot; rw [G.spectrumMultiset_def] at hnot
  rw [G.spectralProj_eq_zero_of_notMem hnot, Matrix.zero_mulVec] at hne; exact hne rfl

theorem pairEigenvalueSupport_subset_spectrum (a b : V) :
    pairEigenvalueSupport G a b ⊆ G.spectrumMultiset.toFinset := by
  rw [pairEigenvalueSupport_def]; exact Finset.filter_subset _ _

theorem pairEigenvalueSupport_comm (a b : V) :
    pairEigenvalueSupport G b a = pairEigenvalueSupport G a b := by
  ext θ; simp [pairDiffVec_swap b a, Matrix.mulVec_neg]

/-- Spectral decomposition of `G.quantumWalk t *ᵥ pairDiffVec a b` over `pairEigenvalueSupport`. -/
theorem quantumWalk_mulVec_pairDiffVec_eq_sum_pairEigenvalueSupport (t : ℝ) (a b : V) :
    G.quantumWalk t *ᵥ pairDiffVec a b =
      ∑ θ ∈ pairEigenvalueSupport G a b,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
          ((G.spectralProj θ).map Complex.ofRealHom *ᵥ pairDiffVec a b) := by
  rw [G.quantumWalk_eq_sum_spectralProj, Matrix.sum_mulVec]; simp_rw [Matrix.smul_mulVec]; symm
  refine Finset.sum_subset (pairEigenvalueSupport_subset_spectrum G a b) fun θ _ hnot ↦ ?_
  rw [mem_pairEigenvalueSupport_iff, not_not] at hnot
  rw [map_ofRealHom_mulVec_pairDiffVec, hnot]; ext w; simp

/-- Pair strong cospectrality `E_\theta (e_a - e_b) = \pm E_\theta (e_c - e_d)` for all `θ : ℝ`. -/
def ArePairStronglyCospectral (a b c d : V) : Prop :=
  ∀ θ : ℝ, G.spectralProj θ *ᵥ pairDiffVec a b = G.spectralProj θ *ᵥ pairDiffVec c d ∨
    G.spectralProj θ *ᵥ pairDiffVec a b = -(G.spectralProj θ *ᵥ pairDiffVec c d)

theorem arePairStronglyCospectral_def (a b c d : V) :
    ArePairStronglyCospectral G a b c d ↔
      ∀ θ : ℝ, G.spectralProj θ *ᵥ pairDiffVec a b = G.spectralProj θ *ᵥ pairDiffVec c d ∨
        G.spectralProj θ *ᵥ pairDiffVec a b = -(G.spectralProj θ *ᵥ pairDiffVec c d) := Iff.rfl

theorem arePairStronglyCospectral_iff_forall_mem_spectrum (a b c d : V) :
    ArePairStronglyCospectral G a b c d ↔
      ∀ θ ∈ G.spectrumMultiset.toFinset,
        G.spectralProj θ *ᵥ pairDiffVec a b = G.spectralProj θ *ᵥ pairDiffVec c d ∨
          G.spectralProj θ *ᵥ pairDiffVec a b = -(G.spectralProj θ *ᵥ pairDiffVec c d) := by
  rw [arePairStronglyCospectral_def]; refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  by_cases hθ : θ ∈ G.spectrumMultiset.toFinset
  · exact h θ hθ
  · rw [G.spectrumMultiset_def] at hθ
    left; rw [G.spectralProj_eq_zero_of_notMem hθ, Matrix.zero_mulVec, Matrix.zero_mulVec]

theorem ArePairStronglyCospectral.refl (a b : V) : ArePairStronglyCospectral G a b a b :=
  fun _ ↦ Or.inl rfl

end SimpleTransfer

section SimpleTransferSymm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c d : V}

theorem HasPerfectPairStateTransferAt.ne_zero {τ : ℝ}
    (h : HasPerfectPairStateTransferAt G a b c d τ) : τ ≠ 0 :=
  ((hasPerfectPairStateTransferAt_iff_weighted G a b c d τ).mp h).ne_zero

theorem HasPerfectPairStateTransfer.symm (h : HasPerfectPairStateTransfer G a b c d) :
    HasPerfectPairStateTransfer G c d a b := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h ⊢; exact h.symm G.isSymm_adjMatrix

theorem HasPerfectPairStateTransfer.swap_left (h : HasPerfectPairStateTransfer G a b c d) :
    HasPerfectPairStateTransfer G b a c d := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h ⊢; exact h.swap_left

theorem HasPerfectPairStateTransfer.swap_right (h : HasPerfectPairStateTransfer G a b c d) :
    HasPerfectPairStateTransfer G a b d c := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h ⊢; exact h.swap_right

/-- Simple-graph PPST implies simple-graph pair-PGST. -/
theorem HasPerfectPairStateTransfer.hasPrettyGoodPairStateTransfer
    (h : HasPerfectPairStateTransfer G a b c d) : HasPrettyGoodPairStateTransfer G a b c d := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h
  exact (hasPrettyGoodPairStateTransfer_iff_weighted G a b c d).mpr h.hasWeightedPairPGST

theorem HasPrettyGoodPairStateTransfer.symm (h : HasPrettyGoodPairStateTransfer G a b c d) :
    HasPrettyGoodPairStateTransfer G c d a b := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h ⊢; exact h.symm G.isSymm_adjMatrix

theorem HasPrettyGoodPairStateTransfer.swap_left (h : HasPrettyGoodPairStateTransfer G a b c d) :
    HasPrettyGoodPairStateTransfer G b a c d := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h ⊢; exact h.swap_left

theorem HasPrettyGoodPairStateTransfer.swap_right (h : HasPrettyGoodPairStateTransfer G a b c d) :
    HasPrettyGoodPairStateTransfer G a b d c := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h ⊢; exact h.swap_right

theorem ArePairStronglyCospectral.symm (h : ArePairStronglyCospectral G a b c d) :
    ArePairStronglyCospectral G c d a b := fun θ ↦
  (h θ).imp Eq.symm fun h2 ↦ neg_eq_iff_eq_neg.mp h2.symm

theorem ArePairStronglyCospectral.trans {e f : V} (h₁ : ArePairStronglyCospectral G a b c d)
    (h₂ : ArePairStronglyCospectral G c d e f) : ArePairStronglyCospectral G a b e f := fun θ ↦ by
  rcases h₁ θ with h1 | h1 <;> rcases h₂ θ with h2 | h2 <;> simp [h1, h2]

end SimpleTransferSymm

/-! ### 3. Periodicity Necessity, Monogamy of PPST, and Strong Cospectrality Consequences -/

section PeriodicityMonogamyCospectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted PPST at time `τ` on symmetric `A` implies pair periodicity at `2 * τ`. -/
theorem HasWeightedPPSTAt.isWeightedPairPeriodicAt_two_mul {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c d : V} {τ : ℝ} (h : HasWeightedPPSTAt A a b c d τ) :
    IsWeightedPairPeriodicAt A a b (2 * τ) := by
  have hne0 := h.ne_zero
  obtain ⟨hlip, γ, hmul⟩ := h
  have hrev := quantumWalk_pairDiffVec_symm hA hlip.1 hlip.2.1 hmul
  refine ⟨hlip.1, mul_ne_zero two_ne_zero hne0, γ ^ 2, ?_⟩
  rw [two_mul, Matrix.quantumWalk_add, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hrev,
    smul_smul, sq]

/-- Weighted PPST on symmetric `A` implies weighted pair periodicity. -/
theorem HasWeightedPPST.isWeightedPairPeriodic {A : Matrix V V ℝ} (hA : A.IsSymm) {a b c d : V}
    (h : HasWeightedPPST A a b c d) : IsWeightedPairPeriodic A a b :=
  let ⟨τ, hτ⟩ := h; ⟨2 * τ, hτ.isWeightedPairPeriodicAt_two_mul hA⟩

theorem HasPerfectPairStateTransferAt.isPairPeriodicAt_two_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} {τ : ℝ}
    (h : HasPerfectPairStateTransferAt G a b c d τ) : IsPairPeriodicAt G a b (2 * τ) := by
  rw [hasPerfectPairStateTransferAt_iff_weighted] at h
  exact (isPairPeriodicAt_iff_weighted G a b (2 * τ)).mpr
    (h.isWeightedPairPeriodicAt_two_mul G.isSymm_adjMatrix)

/-- Simple-graph PPST implies pair periodicity. -/
theorem HasPerfectPairStateTransfer.isPairPeriodic {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c d : V} (h : HasPerfectPairStateTransfer G a b c d) : IsPairPeriodic G a b :=
  let ⟨τ, hτ⟩ := h; ⟨2 * τ, hτ.isPairPeriodicAt_two_mul⟩

/-- Monogamy of weighted PPST: if symmetric `A` exhibits PPST from `(a, b)` to both `(c₁, d₁)`
and `(c₂, d₂)`, then `{c₁, d₁} = {c₂, d₂}`. -/
theorem HasWeightedPPST.pair_set_eq_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm)
    {a b c₁ d₁ c₂ d₂ : V} (h₁ : HasWeightedPPST A a b c₁ d₁)
    (h₂ : HasWeightedPPST A a b c₂ d₂) : ({c₁, d₁} : Set V) = {c₂, d₂} := by
  obtain ⟨τ₁, hτ₁⟩ := h₁; obtain ⟨τ₂, hτ₂⟩ := h₂; have hab : a ≠ b := hτ₁.1.1
  let u : V → ℂ := pairDiffVec a b
  let P : Set ℝ := {t : ℝ | ∃ γ : ℂ, A.quantumWalk t *ᵥ u = γ • u}
  have hP_neg : ∀ {t : ℝ}, t ∈ P → -t ∈ P := fun ⟨γ, hγ⟩ ↦
    ⟨star γ, by simpa [u, star_quantumWalk_mulVec hA] using congrArg star hγ⟩
  have hP_add : ∀ {s t : ℝ}, s ∈ P → t ∈ P → s + t ∈ P := fun ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ ↦
    ⟨γ₂ * γ₁, by rw [Matrix.quantumWalk_add, ← Matrix.mulVec_mulVec, hγ₂, Matrix.mulVec_smul,
      hγ₁, smul_smul]⟩
  have hP_nsmul (n : ℕ) {s : ℝ} (hs : s ∈ P) : (n : ℝ) * s ∈ P := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih => push_cast; rw [add_mul, one_mul]; exact hP_add ih hs
  have hP_zsmul (m : ℤ) {s : ℝ} (hs : s ∈ P) : (m : ℝ) * s ∈ P := by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact_mod_cast hP_nsmul n hs
    · push_cast; rw [neg_mul]; exact hP_neg (hP_nsmul n hs)
  have hP_closed : IsClosed P := by
    have hEq : P = {t : ℝ | A.quantumWalk t *ᵥ u =
        ((A.quantumWalk t *ᵥ u) a) • u} := by
      ext t; refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ht ↦ ⟨_, ht⟩⟩
      have ha := congrFun hγ a
      simp only [u, pairDiffVec_apply, ↓reduceIte, hab, sub_zero, Pi.smul_apply, smul_eq_mul,
        mul_one] at ha
      change A.quantumWalk t *ᵥ u = _ • u; rw [ha]; exact hγ
    have hU := Matrix.continuous_quantumWalk A
    have hcont : Continuous (fun t : ℝ ↦ A.quantumWalk t *ᵥ u) :=
      continuous_pi fun v ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    rw [hEq]; exact isClosed_eq hcont (((continuous_apply a).comp hcont).smul continuous_const)
  have hnotP {c d : V} {τ : ℝ} : HasWeightedPPSTAt A a b c d τ → τ ∉ P := by
    rintro ⟨⟨_, hcd, hne⟩, γ, hmul⟩ ⟨γ', hmul'⟩
    have hγ := norm_eq_one_of_quantumWalk_pairDiffVec hA hab hcd hmul
    have hγ_ne : γ ≠ 0 := norm_ne_zero_iff.mp (hγ.symm ▸ one_ne_zero)
    have hprop : (pairDiffVec c d : V → ℂ) = (γ⁻¹ * γ') • u := by
      simpa [inv_smul_smul₀ hγ_ne, smul_smul] using congrArg (γ⁻¹ • ·) (hmul.symm.trans hmul')
    exact hne (pair_set_eq_of_pairDiffVec_eq_smul hcd hab hprop).symm
  have h2τ₁ : 2 * τ₁ ∈ P := (hτ₁.isWeightedPairPeriodicAt_two_mul hA).2.2
  have h2τ₂ : 2 * τ₂ ∈ P := (hτ₂.isWeightedPairPeriodicAt_two_mul hA).2.2
  have hne_pos : (P ∩ Set.Ioi 0).Nonempty := by
    rcases lt_trichotomy (2 * τ₁) 0 with hlt | heq | hgt
    · exact ⟨-(2 * τ₁), hP_neg h2τ₁, neg_pos.mpr hlt⟩
    · exact absurd heq (hτ₁.isWeightedPairPeriodicAt_two_mul hA).2.1
    · exact ⟨2 * τ₁, h2τ₁, hgt⟩
  have hbdd : BddBelow (P ∩ Set.Ioi 0) := ⟨0, fun _ hx ↦ le_of_lt hx.2⟩
  set τ₀ := sInf (P ∩ Set.Ioi 0)
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_of_le_of_ne (le_csInf hne_pos fun _ hx ↦ le_of_lt hx.2) fun h0 ↦ hnotP hτ₁ ?_
    rw [← hP_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨s, ⟨hsP, hs_pos⟩, hs_lt⟩ := (csInf_lt_iff hbdd hne_pos).mp (h0 ▸ hε)
    refine ⟨(⌊τ₁ / s⌋ : ℝ) * s, hP_zsmul ⌊τ₁ / s⌋ hsP, ?_⟩
    have hlo := (le_div_iff₀ hs_pos).mp (Int.floor_le (τ₁ / s))
    have hhi := (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one (τ₁ / s))
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hτ₀_mem : τ₀ ∈ P :=
    hP_closed.closure_eq ▸ closure_mono Set.inter_subset_left (csInf_mem_closure hne_pos hbdd)
  have hP_zmult {t : ℝ} (ht : t ∈ P) : ∃ m : ℤ, t = (m : ℝ) * τ₀ := by
    let m : ℤ := ⌊t / τ₀⌋; let r : ℝ := t - (m : ℝ) * τ₀
    have hrP : r ∈ P := hP_add ht (hP_neg (hP_zsmul m hτ₀_mem))
    have hr_nn : 0 ≤ r := by
      have h1 := (le_div_iff₀ hτ₀_pos).mp (Int.floor_le (t / τ₀)); dsimp [r, m]; linarith
    have hr_lt : r < τ₀ := by
      have h2 := (div_lt_iff₀ hτ₀_pos).mp (Int.lt_floor_add_one (t / τ₀)); dsimp [r, m]; linarith
    exact ⟨m, sub_eq_zero.mp <| by
      by_contra hr_ne
      exact not_lt_of_ge (csInf_le hbdd ⟨hrP, lt_of_le_of_ne hr_nn (Ne.symm hr_ne)⟩) hr_lt⟩
  obtain ⟨m₁, hm₁⟩ := hP_zmult h2τ₁; obtain ⟨m₂, hm₂⟩ := hP_zmult h2τ₂
  have hodd₁ : ¬ Even m₁ := fun ⟨k₁, hk₁⟩ ↦ hnotP hτ₁
    ((by subst hk₁; push_cast at hm₁; linarith : τ₁ = (k₁ : ℝ) * τ₀) ▸ hP_zsmul k₁ hτ₀_mem)
  have hodd₂ : ¬ Even m₂ := fun ⟨k₂, hk₂⟩ ↦ hnotP hτ₂
    ((by subst hk₂; push_cast at hm₂; linarith : τ₂ = (k₂ : ℝ) * τ₀) ▸ hP_zsmul k₂ hτ₀_mem)
  obtain ⟨k, hk⟩ : Even (m₂ - m₁) := Int.even_sub.mpr (iff_of_false hodd₂ hodd₁)
  have hdiff_eq : τ₂ - τ₁ = (k : ℝ) * τ₀ := by
    have h2 : 2 * (τ₂ - τ₁) = ((m₂ - m₁ : ℤ) : ℝ) * τ₀ := by push_cast; linarith
    rw [hk] at h2; push_cast at h2; linarith
  obtain ⟨γ₀, hγ₀⟩ := hdiff_eq ▸ hP_zsmul k hτ₀_mem
  obtain ⟨hlip₁, γ₁, hmul₁⟩ := hτ₁; obtain ⟨hlip₂, γ₂, hmul₂⟩ := hτ₂
  have hγ₂ := norm_eq_one_of_quantumWalk_pairDiffVec hA hab hlip₂.2.1 hmul₂
  have hγ₂_ne : γ₂ ≠ 0 := norm_ne_zero_iff.mp (hγ₂.symm ▸ one_ne_zero)
  have hcomb : γ₂ • (pairDiffVec c₂ d₂ : V → ℂ) = (γ₀ * γ₁) • pairDiffVec c₁ d₁ :=
    calc γ₂ • (pairDiffVec c₂ d₂ : V → ℂ)
          = A.quantumWalk (τ₁ + (τ₂ - τ₁)) *ᵥ u := by rw [add_sub_cancel, hmul₂]
      _ = (γ₀ * γ₁) • pairDiffVec c₁ d₁ := by
          rw [Matrix.quantumWalk_add, ← Matrix.mulVec_mulVec, hγ₀, Matrix.mulVec_smul, hmul₁,
            smul_smul]
  have hprop : (pairDiffVec c₂ d₂ : V → ℂ) = (γ₂⁻¹ * (γ₀ * γ₁)) • pairDiffVec c₁ d₁ := by
    simpa [inv_smul_smul₀ hγ₂_ne, smul_smul] using congrArg (γ₂⁻¹ • ·) hcomb
  exact (pair_set_eq_of_pairDiffVec_eq_smul hlip₂.2.1 hlip₁.2.1 hprop).symm

/-- Monogamy of simple-graph PPST: target unordered pair `{c, d}` is uniquely determined. -/
theorem HasPerfectPairStateTransfer.pair_set_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c₁ d₁ c₂ d₂ : V} (h₁ : HasPerfectPairStateTransfer G a b c₁ d₁)
    (h₂ : HasPerfectPairStateTransfer G a b c₂ d₂) : ({c₁, d₁} : Set V) = {c₂, d₂} := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h₁ h₂
  exact h₁.pair_set_eq_of_isSymm G.isSymm_adjMatrix h₂

private lemma complex_eq_one_or_neg_one {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have hsq : z.re ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq, hnorm, one_pow] at h; exact h
  exact (sq_eq_one_iff.mp hsq).imp (fun h ↦ Complex.ext h him)
    fun h ↦ Complex.ext (by simpa using h) (by simpa using him)

/-- Pair-PGST implies pair strong cospectrality on any finite simple graph `G`. -/
theorem HasPrettyGoodPairStateTransfer.arePairStronglyCospectral {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (h : HasPrettyGoodPairStateTransfer G a b c d) :
    ArePairStronglyCospectral G a b c d := by
  obtain ⟨γ, t, hpgst⟩ := h
  have hγ : ‖γ‖ = 1 :=
    ((hasPrettyGoodPairStateTransferWith_iff_weighted G a b c d γ t).mp hpgst).norm_phase_eq_one
      G.isSymm_adjMatrix
  have hγ_ne : γ ≠ 0 := norm_ne_zero_iff.mp (hγ.symm ▸ one_ne_zero)
  rw [arePairStronglyCospectral_def]; intro θ
  have hproj_tend (w : V) : Filter.Tendsto
      (fun k ↦ Complex.exp (Complex.I * (t k : ℂ) * (θ : ℂ)) *
        ((G.spectralProj θ *ᵥ pairDiffVec a b) w : ℂ))
      Filter.atTop (𝓝 (γ * ((G.spectralProj θ *ᵥ pairDiffVec c d) w : ℂ))) := by
    have hcont : Continuous
        (fun x : V → ℂ ↦ ((G.spectralProj θ).map Complex.ofRealHom *ᵥ x) w) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have heq (k : ℕ) :
        ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (G.quantumWalk (t k) *ᵥ pairDiffVec a b)) w =
          Complex.exp (Complex.I * (t k : ℂ) * (θ : ℂ)) *
            ((G.spectralProj θ *ᵥ pairDiffVec a b) w : ℂ) := by
      rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec,
        map_ofRealHom_mulVec_pairDiffVec]; rfl
    have hrhs : ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (γ • pairDiffVec c d)) w =
        γ * ((G.spectralProj θ *ᵥ pairDiffVec c d) w : ℂ) := by
      rw [Matrix.mulVec_smul, map_ofRealHom_mulVec_pairDiffVec]; rfl
    simpa only [Function.comp_def, heq, hrhs] using (hcont.tendsto _).comp hpgst.2
  have hnorm_exp (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show Complex.I * (r : ℂ) * (θ : ℂ) = ((r * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  obtain ⟨μ, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun k : ℕ ↦ Complex.exp (Complex.I * (t k : ℂ) * (θ : ℂ))) fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_exp]
  have hμ : ‖μ‖ = 1 := tendsto_nhds_unique hφ_tend.norm
    (by simp_rw [Function.comp_def, hnorm_exp]; exact tendsto_const_nhds)
  let α : ℂ := γ⁻¹ * μ
  have hα_coord (w : V) : α * ((G.spectralProj θ *ᵥ pairDiffVec a b) w : ℂ) =
      ((G.spectralProj θ *ᵥ pairDiffVec c d) w : ℂ) := by
    have hcoord := tendsto_nhds_unique (hφ_tend.mul tendsto_const_nhds)
      ((hproj_tend w).comp hφ_mono.tendsto_atTop)
    rw [show α * ((G.spectralProj θ *ᵥ pairDiffVec a b) w : ℂ) =
      γ⁻¹ * (μ * ((G.spectralProj θ *ᵥ pairDiffVec a b) w : ℂ)) by ring,
      hcoord, inv_mul_cancel_left₀ hγ_ne]
  by_cases hu0 : G.spectralProj θ *ᵥ pairDiffVec a b = 0
  · left; rw [hu0]; funext w
    exact (Complex.ofReal_eq_zero.mp (by rw [← hα_coord w, congrFun hu0 w]; simp)).symm
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, (G.spectralProj θ *ᵥ pairDiffVec a b) w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext hall)
    have him : α.im = 0 := by
      have h0 := congrArg Complex.im (hα_coord w₀)
      simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hw₀
    rcases complex_eq_one_or_neg_one (by simp [α, hγ, hμ]) him with hα1 | hαneg
    · left; funext w; have hw := hα_coord w; rw [hα1, one_mul] at hw; exact Complex.ofReal_inj.mp hw
    · right; funext w; have hw := hα_coord w
      rw [hαneg, neg_one_mul, ← Complex.ofReal_neg] at hw
      exact neg_eq_iff_eq_neg.mp (Complex.ofReal_inj.mp hw)

/-- Simple-graph PPST implies pair strong cospectrality. -/
theorem HasPerfectPairStateTransfer.arePairStronglyCospectral {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (h : HasPerfectPairStateTransfer G a b c d) :
    ArePairStronglyCospectral G a b c d :=
  h.hasPrettyGoodPairStateTransfer.arePairStronglyCospectral

/-- Pair strongly cospectral pairs have identical eigenvalue supports. -/
theorem ArePairStronglyCospectral.pairEigenvalueSupport_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (h : ArePairStronglyCospectral G a b c d) :
    pairEigenvalueSupport G a b = pairEigenvalueSupport G c d := by
  ext θ; rw [mem_pairEigenvalueSupport_iff, mem_pairEigenvalueSupport_iff]
  rcases h θ with heq | hneg; exacts [by rw [heq], by rw [hneg, ne_eq, neg_eq_zero]]

/-- Pair strongly cospectral pairs have equal quadratic walk moments for all `k : ℕ`. -/
theorem ArePairStronglyCospectral.dotProduct_adjMatrix_pow_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (h : ArePairStronglyCospectral G a b c d) (k : ℕ) :
    (pairDiffVec a b : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ pairDiffVec a b) =
      (pairDiffVec c d : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ pairDiffVec c d) := by
  have hproj (θ : ℝ) : (pairDiffVec a b : V → ℝ) ⬝ᵥ (G.spectralProj θ *ᵥ pairDiffVec a b) =
      (pairDiffVec c d : V → ℝ) ⬝ᵥ (G.spectralProj θ *ᵥ pairDiffVec c d) := by
    have hsq (x : V → ℝ) :
        x ⬝ᵥ (G.spectralProj θ *ᵥ x) = (G.spectralProj θ *ᵥ x) ⬝ᵥ (G.spectralProj θ *ᵥ x) := by
      conv_lhs => rw [← G.spectralProj_mul_self θ, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec]; nth_rw 1 [← G.spectralProj_transpose θ]
      rw [Matrix.vecMul_transpose]
    rw [hsq, hsq]; rcases h θ with heq | hneg
    exacts [by rw [heq], by rw [hneg, neg_dotProduct, dotProduct_neg, neg_neg]]
  rw [← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [hproj θ]

private lemma dotProduct_adjMatrix_sq_pairDiffVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    (pairDiffVec a b : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ 2) *ᵥ pairDiffVec a b) =
      (((G.neighborFinset a ∪ G.neighborFinset b).card -
        (G.neighborFinset a ∩ G.neighborFinset b).card : ℕ) : ℝ) := by
  have hsq : (pairDiffVec a b : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ 2) *ᵥ pairDiffVec a b) =
      (G.adjMatrix ℝ *ᵥ pairDiffVec a b) ⬝ᵥ (G.adjMatrix ℝ *ᵥ pairDiffVec a b) := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]; nth_rw 1 [← G.transpose_adjMatrix]
    rw [Matrix.vecMul_transpose]
  rw [hsq, dotProduct]
  have hterm (w : V) : (G.adjMatrix ℝ *ᵥ (pairDiffVec a b : V → ℝ)) w *
      (G.adjMatrix ℝ *ᵥ (pairDiffVec a b : V → ℝ)) w =
      if w ∈ (G.neighborFinset a ∪ G.neighborFinset b) \
        (G.neighborFinset a ∩ G.neighborFinset b) then (1 : ℝ) else 0 := by
    rw [pairDiffVec_def, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one]
    simp only [Matrix.col_apply, SimpleGraph.adjMatrix_apply, G.adj_comm w, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    by_cases ha : G.Adj a w <;> by_cases hb : G.Adj b w <;> simp [ha, hb]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_union]

/-- Neighborhood cardinality identity
`|N(a) ∪ N(b)| - |N(a) ∩ N(b)| = |N(c) ∪ N(d)| - |N(c) ∩ N(d)|` for strongly cospectral pairs in
a simple graph `G`. -/
theorem ArePairStronglyCospectral.card_neighborFinset_union_sub_inter_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (h : ArePairStronglyCospectral G a b c d) :
    (G.neighborFinset a ∪ G.neighborFinset b).card -
        (G.neighborFinset a ∩ G.neighborFinset b).card =
      (G.neighborFinset c ∪ G.neighborFinset d).card -
        (G.neighborFinset c ∩ G.neighborFinset d).card := by
  have h2 := h.dotProduct_adjMatrix_pow_eq 2
  rw [dotProduct_adjMatrix_sq_pairDiffVec, dotProduct_adjMatrix_sq_pairDiffVec] at h2
  exact Nat.cast_injective h2

end PeriodicityMonogamyCospectral

/-! ### 4. Automorphism Properties and Odd-Order Abelian Cayley Obstruction -/

section AutomorphismDefs

/-- Weight-preserving permutation `f : V ≃ V` of a real matrix `A : Matrix V V ℝ`. -/
def IsWeightAut {V : Type*} (A : Matrix V V ℝ) (f : V ≃ V) : Prop :=
  ∀ u v : V, A (f u) (f v) = A u v

theorem isWeightAut_def {V : Type*} (A : Matrix V V ℝ) (f : V ≃ V) :
    IsWeightAut A f ↔ ∀ u v : V, A (f u) (f v) = A u v := by rfl

@[simp]
theorem isWeightAut_refl {V : Type*} (A : Matrix V V ℝ) : IsWeightAut A (Equiv.refl V) :=
  fun _ _ ↦ rfl

theorem IsWeightAut.symm {V : Type*} {A : Matrix V V ℝ} {f : V ≃ V} (hf : IsWeightAut A f) :
    IsWeightAut A f.symm := fun u v ↦ by simpa using (hf (f.symm u) (f.symm v)).symm

@[simp]
theorem isWeightAut_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G ≃g G) : IsWeightAut (G.adjMatrix ℝ) φ.toEquiv := fun u v ↦ by
  simp [SimpleGraph.adjMatrix_apply, φ.map_rel_iff]

theorem pairDiffVec_comp_symm {V R : Type*} [DecidableEq V] [Ring R] (f : V ≃ V) (a b : V) :
    (pairDiffVec a b : V → R) ∘ f.symm = pairDiffVec (f a) (f b) := by
  ext w; simp [pairDiffVec_apply, Equiv.symm_apply_eq]

end AutomorphismDefs

section AutomorphismQuantumWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise equivariance of `Matrix.quantumWalk` under a weight automorphism `f`. -/
theorem IsWeightAut.quantumWalk_apply {A : Matrix V V ℝ} {f : V ≃ V}
    (hf : IsWeightAut A f) (t : ℝ) (u v : V) :
    A.quantumWalk t (f u) (f v) = A.quantumWalk t u v := by
  have hsub : A.submatrix f f = A := by ext x y; exact hf x y
  rw [← Matrix.quantumWalk_submatrix_equiv A f t u v, hsub]

/-- Matrix-vector equivariance `(A.quantumWalk t *ᵥ (x ∘ f.symm)) (f u) = (A.quantumWalk t *ᵥ x) u`.
-/
theorem IsWeightAut.quantumWalk_mulVec_comp_symm {A : Matrix V V ℝ} {f : V ≃ V}
    (hf : IsWeightAut A f) (t : ℝ) (x : V → ℂ) (u : V) :
    (A.quantumWalk t *ᵥ (x ∘ f.symm)) (f u) = (A.quantumWalk t *ᵥ x) u := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]; rw [← Equiv.sum_comp f]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hf.quantumWalk_apply, f.symm_apply_apply]

theorem IsWeightAut.quantumWalk_mulVec_pairDiffVec {A : Matrix V V ℝ} {f : V ≃ V}
    (hf : IsWeightAut A f) (t : ℝ) (a b : V) :
    A.quantumWalk t *ᵥ (pairDiffVec (f a) (f b) : V → ℂ) =
      (A.quantumWalk t *ᵥ pairDiffVec a b) ∘ f.symm := by
  ext w; rw [← pairDiffVec_comp_symm f a b]
  simpa using hf.quantumWalk_mulVec_comp_symm t (pairDiffVec a b) (f.symm w)

theorem HasWeightedPPST.map_aut {A : Matrix V V ℝ} {f : V ≃ V} (hf : IsWeightAut A f)
    {a b c d : V} (h : HasWeightedPPST A a b c d) : HasWeightedPPST A (f a) (f b) (f c) (f d) := by
  obtain ⟨τ, ⟨hab, hcd, hne⟩, γ, hmul⟩ := h
  refine ⟨τ, ⟨f.injective.ne hab, f.injective.ne hcd, fun heq ↦ hne ?_⟩, γ, ?_⟩
  · rcases (pair_set_eq_iff_cases (f.injective.ne hab)).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [f.injective h1, f.injective h2]
    · rw [f.injective h1, f.injective h2, Set.pair_comm]
  · rw [hf.quantumWalk_mulVec_pairDiffVec, hmul, ← pairDiffVec_comp_symm]; rfl

/-- Orbit invariance of weighted pair-PGST with explicit phase and time sequence. -/
theorem HasWeightedPairPGSTWith.map_aut {A : Matrix V V ℝ} {f : V ≃ V} (hf : IsWeightAut A f)
    {a b c d : V} {γ : ℂ} {t : ℕ → ℝ} (h : HasWeightedPairPGSTWith A a b c d γ t) :
    HasWeightedPairPGSTWith A (f a) (f b) (f c) (f d) γ t := by
  obtain ⟨⟨hab, hcd, hne⟩, ht⟩ := h
  refine ⟨⟨f.injective.ne hab, f.injective.ne hcd, fun heq ↦ hne ?_⟩,
    tendsto_pi_nhds.mpr fun w ↦ ?_⟩
  · rcases (pair_set_eq_iff_cases (f.injective.ne hab)).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [f.injective h1, f.injective h2]
    · rw [f.injective h1, f.injective h2, Set.pair_comm]
  · have hlhs (k : ℕ) := congrFun (hf.quantumWalk_mulVec_pairDiffVec (t k) a b) w
    dsimp only [Function.comp_apply] at hlhs
    have hrhs : (γ • (pairDiffVec (f c) (f d) : V → ℂ)) w =
        (γ • (pairDiffVec c d : V → ℂ)) (f.symm w) := by rw [← pairDiffVec_comp_symm f c d]; rfl
    simpa only [hlhs, hrhs] using tendsto_pi_nhds.mp ht (f.symm w)

/-- Orbit invariance of weighted pair-PGST under `IsWeightAut`. -/
theorem HasWeightedPairPGST.map_aut {A : Matrix V V ℝ} {f : V ≃ V} (hf : IsWeightAut A f)
    {a b c d : V} (h : HasWeightedPairPGST A a b c d) :
    HasWeightedPairPGST A (f a) (f b) (f c) (f d) :=
  let ⟨γ, t, ht⟩ := h; ⟨γ, t, ht.map_aut hf⟩

/-- Ordered-pair stabilizer invariance for weighted pair-PGST on symmetric `A`. -/
theorem HasWeightedPairPGST.aut_fix_iff {A : Matrix V V ℝ} (hA : A.IsSymm) {f : V ≃ V}
    (hf : IsWeightAut A f) {a b c d : V} (h : HasWeightedPairPGST A a b c d) :
    (f a = a ∧ f b = b) ↔ (f c = c ∧ f d = d) := by
  have hf_imp {x y z w : V} (hxy : HasWeightedPairPGST A x y z w) (hfx : f x = x)
      (hfy : f y = y) : f z = z ∧ f w = w := by
    obtain ⟨γ, t, hpgst⟩ := hxy
    have hγ := hpgst.norm_phase_eq_one hA
    have hγ_ne : γ ≠ 0 := norm_ne_zero_iff.mp (hγ.symm ▸ one_ne_zero)
    have hmap := (hpgst.map_aut hf).2; rw [hfx, hfy] at hmap
    have hvec : (pairDiffVec (f z) (f w) : V → ℂ) = (1 : ℂ) • pairDiffVec z w := by
      rw [one_smul]; exact smul_right_injective _ hγ_ne (tendsto_nhds_unique hmap hpgst.2)
    rcases (pairDiffVec_eq_smul_iff (f.injective.ne hpgst.1.2.1) hpgst.1.2.1 1).mp hvec with
      ⟨hz, hw, _⟩ | ⟨_, _, h1⟩
    · exact ⟨hz, hw⟩
    · norm_num at h1
  exact ⟨fun ⟨hfa, hfb⟩ ↦ hf_imp h hfa hfb, fun ⟨hfc, hfd⟩ ↦ hf_imp (h.symm hA) hfc hfd⟩

/-- Unordered-pair stabilizer invariance for weighted pair-PGST on symmetric `A`. -/
theorem HasWeightedPairPGST.aut_pair_set_eq_iff {A : Matrix V V ℝ} (hA : A.IsSymm) {f : V ≃ V}
    (hf : IsWeightAut A f) {a b c d : V} (h : HasWeightedPairPGST A a b c d) :
    ({f a, f b} : Set V) = {a, b} ↔ ({f c, f d} : Set V) = {c, d} := by
  have hf_imp {x y z w : V} (hxy : HasWeightedPairPGST A x y z w)
      (hset : ({f x, f y} : Set V) = {x, y}) : ({f z, f w} : Set V) = {z, w} := by
    have ⟨γ, t, hpgst⟩ := hxy
    rcases (pair_set_eq_iff_cases (f.injective.ne hpgst.1.1)).mp hset with
      ⟨hfx, hfy⟩ | ⟨hfx, hfy⟩
    · obtain ⟨hfz, hfw⟩ := (hxy.aut_fix_iff hA hf).mp ⟨hfx, hfy⟩; rw [hfz, hfw]
    · have hγ := hpgst.norm_phase_eq_one hA
      have hγ_ne : γ ≠ 0 := norm_ne_zero_iff.mp (hγ.symm ▸ one_ne_zero)
      have hmap := (hpgst.map_aut hf).2; rw [hfx, hfy, pairDiffVec_swap x y] at hmap
      have hneg : Filter.Tendsto
          (fun k ↦ A.quantumWalk (t k) *ᵥ (-(pairDiffVec x y : V → ℂ)))
          Filter.atTop (𝓝 ((-γ) • pairDiffVec z w)) := by
        simpa [Matrix.mulVec_neg, neg_smul] using hpgst.2.neg
      have hvec : (pairDiffVec (f z) (f w) : V → ℂ) = (-1 : ℂ) • pairDiffVec z w :=
        smul_right_injective _ hγ_ne (by simpa [smul_smul] using tendsto_nhds_unique hmap hneg)
      exact pair_set_eq_of_pairDiffVec_eq_smul (f.injective.ne hpgst.1.2.1) hpgst.1.2.1 hvec
  exact ⟨hf_imp h, hf_imp (h.symm hA)⟩

theorem HasPerfectPairStateTransfer.map_aut {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G ≃g G) {a b c d : V} (h : HasPerfectPairStateTransfer G a b c d) :
    HasPerfectPairStateTransfer G (φ a) (φ b) (φ c) (φ d) := by
  rw [hasPerfectPairStateTransfer_iff_weighted] at h ⊢
  exact h.map_aut (isWeightAut_adjMatrix G φ)

/-- Orbit invariance of simple-graph pair-PGST under `φ : G ≃g G`. -/
theorem HasPrettyGoodPairStateTransfer.map_aut {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G ≃g G) {a b c d : V} (h : HasPrettyGoodPairStateTransfer G a b c d) :
    HasPrettyGoodPairStateTransfer G (φ a) (φ b) (φ c) (φ d) := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h ⊢
  exact h.map_aut (isWeightAut_adjMatrix G φ)

/-- Ordered-pair stabilizer invariance for simple-graph pair-PGST under `φ : G ≃g G`. -/
theorem HasPrettyGoodPairStateTransfer.aut_fix_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G ≃g G) {a b c d : V} (h : HasPrettyGoodPairStateTransfer G a b c d) :
    (φ a = a ∧ φ b = b) ↔ (φ c = c ∧ φ d = d) := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h
  exact h.aut_fix_iff G.isSymm_adjMatrix (isWeightAut_adjMatrix G φ)

/-- Unordered-pair stabilizer invariance for simple-graph pair-PGST under `φ : G ≃g G`. -/
theorem HasPrettyGoodPairStateTransfer.aut_pair_set_eq_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G ≃g G) {a b c d : V}
    (h : HasPrettyGoodPairStateTransfer G a b c d) :
    ({φ a, φ b} : Set V) = {a, b} ↔ ({φ c, φ d} : Set V) = {c, d} := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at h
  exact h.aut_pair_set_eq_iff G.isSymm_adjMatrix (isWeightAut_adjMatrix G φ)

/-- Unique-fixed-point automorphism obstruction to weighted pair-PGST on symmetric `A`. -/
theorem not_hasWeightedPairPGST_of_unique_fixed_point {A : Matrix V V ℝ} (hA : A.IsSymm)
    {f : V ≃ V} (hf : IsWeightAut A f) {a b c d : V} (hfa : f a = a)
    (hfix : ∀ x : V, x ≠ a → f x ≠ x) (hac : a ≠ c) (had : a ≠ d) :
    ¬ HasWeightedPairPGST A a b c d := by
  rintro ⟨γ, t, hpgst⟩
  have hab : a ≠ b := hpgst.1.1; have hcd : c ≠ d := hpgst.1.2.1
  have hγ := hpgst.norm_phase_eq_one hA
  have hmap := (hpgst.map_aut hf).2; rw [hfa] at hmap
  have hdiff_vec : (pairDiffVec a (f b) : V → ℂ) - pairDiffVec a b = pairDiffVec b (f b) := by
    ext v; simp [pairDiffVec_apply]
  have hsub : Filter.Tendsto
      (fun k ↦ A.quantumWalk (t k) *ᵥ (pairDiffVec b (f b) : V → ℂ)) Filter.atTop
      (𝓝 (γ • ((pairDiffVec (f c) (f d) : V → ℂ) - pairDiffVec c d))) := by
    simpa only [← Matrix.mulVec_sub, hdiff_vec, smul_sub] using hmap.sub hpgst.2
  have heq := tendsto_sum_norm_sq_of_quantumWalk hA hsub
  rw [sum_norm_sq_pairDiffVec_of_ne (hfix b hab.symm).symm] at heq
  let w : V → ℂ := (pairDiffVec (f c) (f d) : V → ℂ) - pairDiffVec c d
  have hsum_w : ∑ v : V, ‖w v‖ ^ 2 = 2 := by simpa [w, Pi.smul_apply, norm_smul, hγ] using heq
  have hfc_c : f c ≠ c := hfix c hac.symm; have hfd_d : f d ≠ d := hfix d had.symm
  have hfc_fd : f c ≠ f d := f.injective.ne hcd
  have hge4 : (4 : ℝ) ≤ ∑ v : V, ‖w v‖ ^ 2 := by
    by_cases h1 : f c = d
    · have hwd : ‖w d‖ ^ 2 = 4 := by simp [w, h1, hfd_d.symm, hcd.symm]; norm_num
      rw [← hwd]; exact Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖w v‖) (Finset.mem_univ d)
    · by_cases h2 : f d = c
      · have hwc : ‖w c‖ ^ 2 = 4 := by simp [w, h2, hfc_c.symm, hcd]; norm_num
        rw [← hwc]; exact Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖w v‖) (Finset.mem_univ c)
      · have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({c, d, f c, f d} : Finset V)) (fun v _ _ ↦ sq_nonneg ‖w v‖)
        have hc_not : c ∉ ({d, f c, f d} : Finset V) := by simp [hcd, hfc_c.symm, Ne.symm h2]
        have hd_not : d ∉ ({f c, f d} : Finset V) := by simp [Ne.symm h1, hfd_d.symm]
        rw [Finset.sum_insert hc_not, Finset.sum_insert hd_not, Finset.sum_pair hfc_fd] at hle
        have hwc : ‖w c‖ ^ 2 = 1 := by simp [w, hfc_c.symm, Ne.symm h2, hcd]
        have hwd : ‖w d‖ ^ 2 = 1 := by simp [w, Ne.symm h1, hfd_d.symm, hcd.symm]
        have hwfc : ‖w (f c)‖ ^ 2 = 1 := by simp [w, hfc_fd, hfc_c, h1]
        have hwfd : ‖w (f d)‖ ^ 2 = 1 := by simp [w, hfc_fd.symm, h2, hfd_d]
        linarith
  linarith

/-- Unique-fixed-point automorphism obstruction to simple-graph pair-PGST. -/
theorem not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G ≃g G) {a b c d : V} (hφa : φ a = a)
    (hfix : ∀ x : V, x ≠ a → φ x ≠ x) (hac : a ≠ c) (had : a ≠ d) :
    ¬ HasPrettyGoodPairStateTransfer G a b c d := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted]
  exact not_hasWeightedPairPGST_of_unique_fixed_point G.isSymm_adjMatrix
    (isWeightAut_adjMatrix G φ) hφa hfix hac had

end AutomorphismQuantumWalk

/-- Non-existence of pair-PGST on Cayley graphs over finite abelian groups of odd order. -/
theorem not_hasPrettyGoodPairStateTransfer_addCayley_of_odd_card {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] [DecidableEq Γ] (hodd : Odd (Fintype.card Γ)) (S : Set Γ)
    [DecidablePred (· ∈ S)] (a b c d : Γ) :
    ¬ HasPrettyGoodPairStateTransfer (SimpleGraph.addCayley S) a b c d := by
  intro h
  have hrefl_aut (x₀ : Γ) : ∃ φ : SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S,
      φ x₀ = x₀ ∧ ∀ x : Γ, x ≠ x₀ → φ x ≠ x := by
    let f : Γ → Γ := fun u ↦ x₀ + x₀ - u
    have hinv : Function.Involutive f := fun u ↦ by dsimp [f]; abel
    let e : Γ ≃ Γ := { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }
    let φ : SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S :=
      { toEquiv := e
        map_rel_iff' := by
          intro u v
          rw [SimpleGraph.addCayley_adj, SimpleGraph.addCayley_adj, e.injective.ne_iff]
          have h1 : -(e u) + e v = -v + u := by change -(x₀ + x₀ - u) + (x₀ + x₀ - v) = _; abel
          have h2 : -(e v) + e u = -u + v := by change -(x₀ + x₀ - v) + (x₀ + x₀ - u) = _; abel
          rw [h1, h2, or_comm] }
    refine ⟨φ, by change x₀ + x₀ - x₀ = x₀; abel, fun x hx hfx ↦ hx ?_⟩
    change x₀ + x₀ - x = x at hfx
    have h2 : (2 : ℕ) • (x - x₀) = 0 := by
      rw [two_nsmul]; calc (x - x₀) + (x - x₀) = x - (x₀ + x₀ - x) := by abel
        _ = 0 := by rw [hfx, sub_self]
    obtain ⟨k, hk⟩ := hodd
    have hcard : Fintype.card Γ • (x - x₀) = 0 := card_nsmul_eq_zero
    rw [hk, add_nsmul, one_nsmul, mul_nsmul, h2, nsmul_zero, zero_add] at hcard
    exact sub_eq_zero.mp hcard
  have ⟨_, _, hlip, _⟩ := h
  by_cases ha : a ≠ c ∧ a ≠ d
  · obtain ⟨φ, hφa, hfix⟩ := hrefl_aut a
    exact not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point φ hφa hfix ha.1 ha.2 h
  · have hb : b ≠ c ∧ b ≠ d := by
      by_contra hb_not
      have ha_mem : a = c ∨ a = d := by tauto
      have hb_mem : b = c ∨ b = d := by tauto
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact hlip.1 rfl
      · exact hlip.2.2 rfl
      · exact hlip.2.2 (Set.pair_comm _ _)
      · exact hlip.1 rfl
    obtain ⟨φ, hφb, hfix⟩ := hrefl_aut b
    exact not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point φ hφb hfix hb.1 hb.2 h.swap_left

end Papers.arxiv_2402_07078
