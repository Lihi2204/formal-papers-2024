module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Arati, P. Devaraj, Shankhadeep Mondal,
   "Optimal dual pairs of frames for erasures", arXiv:2412.15709,
   https://arxiv.org/abs/2412.15709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15709.Basic

/-!
# Numerical-Radius Optimal Dual Pairs for Erasures

Formalization of the numerical-radius erasure optimality analysis for dual pairs of finite frames
in a finite-dimensional complex Hilbert space `H`.

## Main declarations

* `numMaxError`: worst-case numerical radius of the `m`-erasure error operator `erasureErrorOp`
  over all `m`-element subsets of `Fin N`, with `numMaxError_nonneg`, `numMaxError_eq_sup'`,
  `numMaxError_one_eq_sup`, `numMaxError_one_eq_sup'`, and `numMaxError_comp_unitary`.
* `numOptInf`, `NumOptimalDualPairs`: nested optimal numerical-radius infima and optimal dual-pair
  sets, with equation lemmas (`numOptInf_zero`, `numOptInf_succ`, `mem_numOptimalDualPairs_zero`,
  `mem_numOptimalDualPairs_succ`), `isDualPair_of_mem_numOptimalDualPairs`, and
  `numOptimalDualPairs_antitone`.
* `numOptInf_one_eq_finrank_div`, `mem_numOptimalOne_iff`, `inner_eq_div_of_mem_numOptimalOne`,
  `isOneUniform_of_mem_numOptimalOne`: exact infimum `(finrank ℂ H : ℝ) / N`, characterization of
  `1`-erasure numerically optimal dual pairs via `‖F i‖ * ‖G i‖ = n / N`, and `1`-uniformity.
* `example5point2Frame`, `example5point2Dual`, `isFrame_example5point2Frame`,
  `canonicalDual_example5point2Frame`, `isDualPair_example5point2`, `isOneUniform_example5point2`,
  `two_thirds_lt_numMaxError_one_example5point2`, `not_mem_numOptimalOne_example5point2`,
  `exists_isOneUniform_not_mem_numOptimalOne`: explicit `3`-vector frame in `ℂ²` and its
  canonical dual showing that `1`-uniformity does not imply `1`-erasure numerical-radius
  optimality.
* `isEqualNormParseval_canonicalParseval_of_mem_numOptimalOne`,
  `eq_canonicalDual_of_mem_numOptimalOne`: canonical-dual numerical-radius optimality implies the
  canonical Parseval frame is equal-norm Parseval and forces `G = canonicalDual ℂ F` for every
  other numerically optimal dual `G`.
* `mem_numOptimalDualPairs_unitary_iff`, `mem_numOptimalOne_unitary_iff`: unitary invariance of
  `m`-erasure numerically optimal dual pairs.

## Source correspondence

Corresponds to Section 5 ("Optimality analysis using numerical radius", lines 421--503) of
`main.tex`:
* Lines 423--431 (`\eta_{F,G}^{(m)}`, `\eta^{(m)}`, `\mathcal{N}^{(m)}`): `numMaxError`,
  `numOptInf`, `NumOptimalDualPairs`.
* `thm5point1` and `E:5point1`: `numOptInf_one_eq_finrank_div`, `mem_numOptimalOne_iff`,
  `inner_eq_div_of_mem_numOptimalOne`, `isOneUniform_of_mem_numOptimalOne`.
* `Eg:5.2`: `example5point2Frame`, `example5point2Dual`, `isFrame_example5point2Frame`,
  `canonicalDual_example5point2Frame`, `isDualPair_example5point2`, `isOneUniform_example5point2`,
  `two_thirds_lt_numMaxError_one_example5point2`, `not_mem_numOptimalOne_example5point2`,
  `exists_isOneUniform_not_mem_numOptimalOne`.
* Lines 473--490 (`E:eqn5.2`, `E:eqn5.3`):
  `isEqualNormParseval_canonicalParseval_of_mem_numOptimalOne`,
  `eq_canonicalDual_of_mem_numOptimalOne`.
* Lines 492--502: `mem_numOptimalDualPairs_unitary_iff`, `mem_numOptimalOne_unitary_iff`.
-/

noncomputable section

open Module (finrank)
open scoped InnerProductSpace ComplexConjugate

@[expose] public section

namespace Papers.arxiv_2412_15709

section NumericalMaxError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Worst-case numerical radius of the erasure error operator over all `m`-element erasure
subsets of `Fin N`. -/
def numMaxError {N : ℕ} (F G : Fin N → H) (m : ℕ) : ℝ :=
  sSup ((fun Λ ↦ numRadius (erasureErrorOp F G Λ)) '' (erasureSubsets N m : Set (Finset (Fin N))))

/-- Definitional equation for `numMaxError`. -/
theorem numMaxError_def {N : ℕ} (F G : Fin N → H) (m : ℕ) :
    numMaxError F G m =
      sSup ((fun Λ ↦ numRadius (erasureErrorOp F G Λ)) ''
        (erasureSubsets N m : Set (Finset (Fin N)))) :=
  rfl

/-- Nonnegativity of `numMaxError`. -/
theorem numMaxError_nonneg {N : ℕ} (F G : Fin N → H) (m : ℕ) : 0 ≤ numMaxError F G m := by
  rw [numMaxError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Λ, _, rfl⟩
  exact numRadius_nonneg _

/-- Any `m`-element erasure subset bounds `numMaxError` from below. -/
theorem le_numMaxError_of_mem {N m : ℕ} {F G : Fin N → H} {Λ : Finset (Fin N)}
    (hΛ : Λ ∈ erasureSubsets N m) :
    numRadius (erasureErrorOp F G Λ) ≤ numMaxError F G m := by
  rw [numMaxError_def]
  exact le_csSup ((erasureSubsets N m).finite_toSet.image _).bddAbove ⟨Λ, hΛ, rfl⟩

/-- Upper-bound characterization for `numMaxError` when `m ≤ N`. -/
theorem numMaxError_le_iff {N m : ℕ} (hm : m ≤ N) {F G : Fin N → H} {c : ℝ} :
    numMaxError F G m ≤ c ↔ ∀ Λ ∈ erasureSubsets N m, numRadius (erasureErrorOp F G Λ) ≤ c := by
  refine ⟨fun h Λ hΛ ↦ (le_numMaxError_of_mem hΛ).trans h, fun h ↦ ?_⟩
  rw [numMaxError_def]
  obtain ⟨Λ₀, hΛ₀⟩ := erasureSubsets_nonempty hm
  refine csSup_le ⟨_, ⟨Λ₀, hΛ₀, rfl⟩⟩ ?_
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact h Λ hΛ

/-- Finite supremum formula for `numMaxError` when `m ≤ N`. -/
theorem numMaxError_eq_sup' {N m : ℕ} (hm : m ≤ N) (F G : Fin N → H) :
    numMaxError F G m =
      (erasureSubsets N m).sup' (erasureSubsets_nonempty hm)
        (fun Λ ↦ numRadius (erasureErrorOp F G Λ)) := by
  refine le_antisymm ?_ ?_
  · exact (numMaxError_le_iff hm).mpr fun Λ hΛ ↦
      Finset.le_sup' (fun Λ ↦ numRadius (erasureErrorOp F G Λ)) hΛ
  · exact Finset.sup'_le (erasureSubsets_nonempty hm) _ fun Λ hΛ ↦ le_numMaxError_of_mem hΛ

/-- Single-erasure worst-case numerical radius as a finite supremum over singletons `{i}`. -/
theorem numMaxError_one_eq_sup {N : ℕ} (hN : 0 < N) (F G : Fin N → H) :
    numMaxError F G 1 =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun i ↦ numRadius (erasureErrorOp F G {i})) := by
  rw [numMaxError_eq_sup' hN]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (erasureSubsets_nonempty hN) _ fun Λ hΛ ↦ ?_
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_erasureSubsets_iff.mp hΛ)
    exact Finset.le_sup' (fun j ↦ numRadius (erasureErrorOp F G {j})) (Finset.mem_univ i)
  · refine Finset.sup'_le ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
    exact Finset.le_sup' (fun Λ ↦ numRadius (erasureErrorOp F G Λ))
      (mem_erasureSubsets_iff.mpr (Finset.card_singleton i))

/-- Explicit single-erasure worst-case numerical radius via `(‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2`.
-/
theorem numMaxError_one_eq_sup' {N : ℕ} (hN : 0 < N) (F G : Fin N → H) :
    numMaxError F G 1 =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun i ↦ (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2) := by
  rw [numMaxError_one_eq_sup hN]
  refine congrArg (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩) ?_
  funext i
  exact numRadius_erasureErrorOp_singleton' F G i

/-- Each singleton term `(‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2` is bounded above by
`numMaxError F G 1`. -/
theorem numRadius_singleton_le_numMaxError_one {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 ≤ numMaxError F G 1 := by
  rw [← numRadius_erasureErrorOp_singleton']
  exact le_numMaxError_of_mem (mem_erasureSubsets_iff.mpr (Finset.card_singleton i))

end NumericalMaxError

end Papers.arxiv_2412_15709

end

public section

namespace Papers.arxiv_2412_15709

section OptimalDualPairsDef

mutual

private def numOptInfAux.{u} (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) : ℕ → ULift.{u, 0} ℝ
  | 0 => ULift.up 0
  | m + 1 =>
      ULift.up (sInf ((fun p : (Fin N → H) × (Fin N → H) ↦ numMaxError p.1 p.2 (m + 1)) ''
        numOptimalDualPairsAux H N m))
termination_by m => (m, 0)

private def numOptimalDualPairsAux.{u} (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) : ℕ → Set ((Fin N → H) × (Fin N → H))
  | 0 => {p | IsDualPair p.1 p.2}
  | m + 1 =>
      {p ∈ numOptimalDualPairsAux H N m |
        numMaxError p.1 p.2 (m + 1) = (numOptInfAux H N (m + 1)).down}
termination_by m => (m, 1)

end

/-- Nested optimal infima `\eta^{(m)}` of worst-case numerical radius for `m` erasures, with
base value `0` at `m = 0`. -/
def numOptInf (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (N m : ℕ) : ℝ :=
  (numOptInfAux H N m).down

/-- Nested sets `\mathcal{N}^{(m)}` of `m`-erasure numerically optimal dual pairs, starting from
all dual pairs at `m = 0`. -/
def NumOptimalDualPairs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N m : ℕ) : Set ((Fin N → H) × (Fin N → H)) :=
  numOptimalDualPairsAux H N m

/-- Base value `numOptInf H N 0 = 0`. -/
@[simp]
theorem numOptInf_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (N : ℕ) :
    numOptInf H N 0 = 0 := by
  rw [numOptInf, numOptInfAux.eq_1]

/-- Recursive step equation for `numOptInf`. -/
theorem numOptInf_succ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (N m : ℕ) :
    numOptInf H N (m + 1) =
      sInf ((fun p : (Fin N → H) × (Fin N → H) ↦ numMaxError p.1 p.2 (m + 1)) ''
        NumOptimalDualPairs H N m) := by
  rw [numOptInf, numOptInfAux.eq_2]
  rfl

/-- Nonnegativity of `numOptInf`. -/
theorem numOptInf_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N m : ℕ) : 0 ≤ numOptInf H N m := by
  cases m with
  | zero => simp
  | succ m =>
      rw [numOptInf_succ]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨p, _, rfl⟩
      exact numMaxError_nonneg p.1 p.2 (m + 1)

end OptimalDualPairsDef

section OptimalDualPairsProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Base membership characterization for `NumOptimalDualPairs` at `m = 0`. -/
@[simp, grind =]
theorem mem_numOptimalDualPairs_zero {N : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ NumOptimalDualPairs H N 0 ↔ IsDualPair p.1 p.2 := by
  rw [NumOptimalDualPairs, numOptimalDualPairsAux.eq_1]
  rfl

/-- Recursive membership characterization for `NumOptimalDualPairs` at `m + 1`. -/
@[simp, grind =]
theorem mem_numOptimalDualPairs_succ {N m : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ NumOptimalDualPairs H N (m + 1) ↔
      p ∈ NumOptimalDualPairs H N m ∧ numMaxError p.1 p.2 (m + 1) = numOptInf H N (m + 1) := by
  rw [NumOptimalDualPairs, numOptimalDualPairsAux.eq_2]
  rfl

end OptimalDualPairsProps

/-- Nested optimal dual-pair sets form an antitone family in `m`. -/
theorem numOptimalDualPairs_antitone (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) : Antitone (NumOptimalDualPairs H N) := by
  intro a b hab p hp
  induction b with
  | zero =>
      obtain rfl := Nat.le_zero.mp hab
      exact hp
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hp
      · exact ih (Nat.lt_succ_iff.mp hlt) (mem_numOptimalDualPairs_succ.mp hp).1

section OptimalDualPairsSubsets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Inclusion of `NumOptimalDualPairs` under `a ≤ b`. -/
theorem numOptimalDualPairs_subset_of_le {N a b : ℕ} (hab : a ≤ b) :
    NumOptimalDualPairs H N b ⊆ NumOptimalDualPairs H N a :=
  numOptimalDualPairs_antitone H N hab

/-- Every member of `NumOptimalDualPairs H N m` is a dual pair. -/
theorem isDualPair_of_mem_numOptimalDualPairs {N m : ℕ} {p : (Fin N → H) × (Fin N → H)}
    (hp : p ∈ NumOptimalDualPairs H N m) : IsDualPair p.1 p.2 :=
  mem_numOptimalDualPairs_zero.mp (numOptimalDualPairs_subset_of_le (Nat.zero_le m) hp)

end OptimalDualPairsSubsets

end Papers.arxiv_2412_15709

end

@[expose] public section

namespace Papers.arxiv_2412_15709

section OneErasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteNumOne : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- Lower bound `finrank ℂ H / N ≤ numMaxError F G 1` for every dual pair `(F, G)` when `0 < N`.
-/
theorem finrank_div_le_numMaxError_one {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : IsDualPair F G) :
    (finrank ℂ H : ℝ) / (N : ℝ) ≤ numMaxError F G 1 := by
  have htr : (finrank ℂ H : ℝ) = ∑ i : Fin N, (⟪G i, F i⟫_ℂ).re := by
    have htrC := congrArg Complex.re (trace_dualPair_inner_symm_eq_finrank h)
    simpa [Complex.re_sum] using htrC.symm
  have hbound : ∀ i : Fin N, (⟪G i, F i⟫_ℂ).re ≤ numMaxError F G 1 := fun i ↦ by
    have hre : (⟪G i, F i⟫_ℂ).re ≤ ‖⟪G i, F i⟫_ℂ‖ := Complex.re_le_norm _
    have hcs : ‖⟪G i, F i⟫_ℂ‖ ≤ (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 := by
      have hmul : ‖⟪G i, F i⟫_ℂ‖ ≤ ‖F i‖ * ‖G i‖ := by
        rw [mul_comm]
        exact norm_inner_le_norm (G i) (F i)
      linarith
    exact hre.trans (hcs.trans (numRadius_singleton_le_numMaxError_one F G i))
  have hsum : (finrank ℂ H : ℝ) ≤ (N : ℝ) * numMaxError F G 1 := by
    calc
      (finrank ℂ H : ℝ)
          = ∑ i : Fin N, (⟪G i, F i⟫_ℂ).re := htr
      _ ≤ ∑ _i : Fin N, numMaxError F G 1 :=
          Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (N : ℝ) * numMaxError F G 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith)

/-- Exact value of the `1`-erasure optimal numerical-radius infimum:
`numOptInf H N 1 = finrank ℂ H / N` whenever `0 < N` and `finrank ℂ H ≤ N`. -/
theorem numOptInf_one_eq_finrank_div {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    numOptInf H N 1 = (finrank ℂ H : ℝ) / (N : ℝ) := by
  rw [numOptInf_succ]
  obtain ⟨F₀, hF₀⟩ := exists_equalNormParsevalFrame (H := H) hle
  have hpair₀ : IsDualPair F₀ F₀ := isDualPair_self_of_isParseval hF₀.isParseval
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have herr₀ : numMaxError F₀ F₀ 1 = (finrank ℂ H : ℝ) / (N : ℝ) := by
    rw [numMaxError_one_eq_sup' hN]
    have hterm : ∀ i : Fin N,
        (‖F₀ i‖ * ‖F₀ i‖ + ‖⟪F₀ i, F₀ i⟫_ℂ‖) / 2 = (finrank ℂ H : ℝ) / (N : ℝ) := fun i ↦ by
      have hsq : ‖F₀ i‖ ^ 2 = (finrank ℂ H : ℝ) / (N : ℝ) := by
        simpa [Fintype.card_fin] using hF₀.norm_sq_eq_finrank_div_card i
      have hinner : ‖⟪F₀ i, F₀ i⟫_ℂ‖ = ‖F₀ i‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [← sq, hinner, hsq]
      ring
    simp_rw [hterm]
    exact Finset.sup'_const _ _
  have hmem : (finrank ℂ H : ℝ) / (N : ℝ) ∈
      (fun p : (Fin N → H) × (Fin N → H) ↦ numMaxError p.1 p.2 1) ''
        NumOptimalDualPairs H N 0 :=
    ⟨(F₀, F₀), mem_numOptimalDualPairs_zero.mpr hpair₀, herr₀⟩
  refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨p, _, rfl⟩; exact numMaxError_nonneg _ _ _⟩ hmem)
    (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact finrank_div_le_numMaxError_one hN (mem_numOptimalDualPairs_zero.mp hp)

/-- Characterization of `1`-erasure numerically optimal dual pairs: `(F, G)` is optimal iff
it is a dual pair satisfying `‖F i‖ * ‖G i‖ = finrank ℂ H / N` for every `i : Fin N`. -/
theorem mem_numOptimalOne_iff {N : ℕ} (hN : 0 < N) {F G : Fin N → H} :
    (F, G) ∈ NumOptimalDualPairs H N 1 ↔
      IsDualPair F G ∧ ∀ i : Fin N, ‖F i‖ * ‖G i‖ = (finrank ℂ H : ℝ) / (N : ℝ) := by
  constructor
  · intro hmem
    have hpair : IsDualPair F G := isDualPair_of_mem_numOptimalDualPairs hmem
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hpair
    have herr : numMaxError F G 1 = (finrank ℂ H : ℝ) / (N : ℝ) := by
      rw [(mem_numOptimalDualPairs_succ.mp hmem).2, numOptInf_one_eq_finrank_div hN hle]
    have hle_term : ∀ i : Fin N,
        (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 ≤ (finrank ℂ H : ℝ) / (N : ℝ) := fun i ↦ by
      rw [← herr]
      exact numRadius_singleton_le_numMaxError_one F G i
    have hcs : ∀ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ ≤ (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 := fun i ↦ by
      have hmul : ‖⟪G i, F i⟫_ℂ‖ ≤ ‖F i‖ * ‖G i‖ := by
        rw [mul_comm]
        exact norm_inner_le_norm (G i) (F i)
      linarith
    have htr : (finrank ℂ H : ℝ) = ∑ i : Fin N, (⟪G i, F i⟫_ℂ).re := by
      have htrC := congrArg Complex.re (trace_dualPair_inner_symm_eq_finrank hpair)
      simpa [Complex.re_sum] using htrC.symm
    have hsum_const : ∑ _i : Fin N, (finrank ℂ H : ℝ) / (N : ℝ) = (finrank ℂ H : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    have hsum_eq1 :
        ∑ i : Fin N, (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 =
          ∑ _i : Fin N, (finrank ℂ H : ℝ) / (N : ℝ) := by
      refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hle_term i) ?_
      rw [hsum_const, htr]
      exact Finset.sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans (hcs i)
    have hterm_eq : ∀ i : Fin N,
        (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 = (finrank ℂ H : ℝ) / (N : ℝ) := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_term j)).mp hsum_eq1 i (Finset.mem_univ i)
    have hsum_eq2 :
        ∑ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ =
          ∑ i : Fin N, (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 := by
      refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hcs i) ?_
      rw [hsum_eq1, hsum_const, htr]
      exact Finset.sum_le_sum fun i _ ↦ Complex.re_le_norm _
    have hcs_eq : ∀ i : Fin N,
        ‖⟪G i, F i⟫_ℂ‖ = (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hcs j)).mp hsum_eq2 i (Finset.mem_univ i)
    refine ⟨hpair, fun i ↦ ?_⟩
    linarith [hterm_eq i, hcs_eq i]
  · rintro ⟨hpair, hnorm⟩
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hpair
    refine mem_numOptimalDualPairs_succ.mpr ⟨mem_numOptimalDualPairs_zero.mpr hpair, ?_⟩
    rw [numOptInf_one_eq_finrank_div hN hle]
    refine le_antisymm ?_ (finrank_div_le_numMaxError_one hN hpair)
    rw [numMaxError_one_eq_sup' hN]
    refine Finset.sup'_le ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
    have hmul : ‖⟪G i, F i⟫_ℂ‖ ≤ ‖F i‖ * ‖G i‖ := by
      rw [mul_comm]
      exact norm_inner_le_norm (G i) (F i)
    linarith [hnorm i]

/-- Every `1`-erasure numerically optimal dual pair satisfies
`⟪G i, F i⟫_ℂ = ((finrank ℂ H : ℝ) / N : ℝ)` for every `i : Fin N`. -/
theorem inner_eq_div_of_mem_numOptimalOne {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : (F, G) ∈ NumOptimalDualPairs H N 1) (i : Fin N) :
    ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hpair, hnorm⟩ := (mem_numOptimalOne_iff hN).mp h
  have htr : (finrank ℂ H : ℝ) = ∑ j : Fin N, (⟪G j, F j⟫_ℂ).re := by
    have htrC := congrArg Complex.re (trace_dualPair_inner_symm_eq_finrank hpair)
    simpa [Complex.re_sum] using htrC.symm
  have hle : ∀ j : Fin N, (⟪G j, F j⟫_ℂ).re ≤ (finrank ℂ H : ℝ) / (N : ℝ) := fun j ↦ by
    have hre : (⟪G j, F j⟫_ℂ).re ≤ ‖⟪G j, F j⟫_ℂ‖ := Complex.re_le_norm _
    have hcs : ‖⟪G j, F j⟫_ℂ‖ ≤ ‖F j‖ * ‖G j‖ := by
      rw [mul_comm]
      exact norm_inner_le_norm (G j) (F j)
    linarith [hnorm j]
  have hsum_eq : ∑ j : Fin N, (⟪G j, F j⟫_ℂ).re = ∑ _j : Fin N, (finrank ℂ H : ℝ) / (N : ℝ) := by
    rw [← htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hre_eq : (⟪G i, F i⟫_ℂ).re = (finrank ℂ H : ℝ) / (N : ℝ) :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq i (Finset.mem_univ i)
  have hnorm_le : ‖⟪G i, F i⟫_ℂ‖ ≤ (finrank ℂ H : ℝ) / (N : ℝ) := by
    have hcs : ‖⟪G i, F i⟫_ℂ‖ ≤ ‖F i‖ * ‖G i‖ := by
      rw [mul_comm]
      exact norm_inner_le_norm (G i) (F i)
    linarith [hnorm i]
  have him_sq : (⟪G i, F i⟫_ℂ).im ^ 2 = 0 := by
    have hnsq : ((finrank ℂ H : ℝ) / (N : ℝ)) ^ 2 + (⟪G i, F i⟫_ℂ).im ^ 2 =
        ‖⟪G i, F i⟫_ℂ‖ ^ 2 := by
      have hns := Complex.normSq_eq_norm_sq ⟪G i, F i⟫_ℂ
      rw [Complex.normSq_apply, ← sq, ← sq, hre_eq] at hns
      exact hns
    have hsq_le : ‖⟪G i, F i⟫_ℂ‖ ^ 2 ≤ ((finrank ℂ H : ℝ) / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith [sq_nonneg (⟪G i, F i⟫_ℂ).im]
  have him : (⟪G i, F i⟫_ℂ).im = 0 := sq_eq_zero_iff.mp him_sq
  exact Complex.ext (by simp [hre_eq]) (by simp [him])

/-- Every `1`-erasure numerically optimal dual pair is `1`-uniform. -/
theorem isOneUniform_of_mem_numOptimalOne {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : (F, G) ∈ NumOptimalDualPairs H N 1) :
    IsOneUniform F G :=
  (isOneUniform_iff_eq_div hN).mpr
    ⟨isDualPair_of_mem_numOptimalDualPairs h, fun i ↦ inner_eq_div_of_mem_numOptimalOne hN h i⟩

/-- Existence of a `1`-erasure numerically optimal dual pair whenever `0 < N` and
`finrank ℂ H ≤ N`. -/
theorem nonempty_numOptimalOne {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    (NumOptimalDualPairs H N 1).Nonempty := by
  obtain ⟨F, hF⟩ := exists_equalNormParsevalFrame (H := H) hle
  refine ⟨(F, F), (mem_numOptimalOne_iff hN).mpr ⟨isDualPair_self_of_isParseval hF.isParseval,
    fun i ↦ ?_⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  simpa [sq, Fintype.card_fin] using hF.norm_sq_eq_finrank_div_card i

end OneErasure

section Example5point2

/-- Concrete `3`-vector frame `{(1, 0), (0, 1), (1, 1)}` in `ℂ²`. -/
def example5point2Frame : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- Canonical dual `{(2/3, -1/3), (-1/3, 2/3), (1/3, 1/3)}` of `example5point2Frame`. -/
def example5point2Dual : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![2 / 3, -1 / 3]
  | 1 => WithLp.toLp 2 ![-1 / 3, 2 / 3]
  | 2 => WithLp.toLp 2 ![1 / 3, 1 / 3]

/-- The family `example5point2Frame` is a finite frame for `EuclideanSpace ℂ (Fin 2)`. -/
theorem isFrame_example5point2Frame : FiniteFrame.IsFrame ℂ example5point2Frame := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
  intro x _
  have hdecomp : x = x 0 • example5point2Frame 0 + x 1 • example5point2Frame 1 := by
    ext j
    fin_cases j <;> simp [example5point2Frame]
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The canonical dual of `example5point2Frame` equals `example5point2Dual`. -/
theorem canonicalDual_example5point2Frame :
    FiniteFrame.canonicalDual ℂ example5point2Frame = example5point2Dual := by
  have hsp : IsStrictlyPositive (FiniteFrame.frameOp ℂ example5point2Frame) :=
    FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp isFrame_example5point2Frame
  have hinj : Function.Injective (FiniteFrame.frameOp ℂ example5point2Frame) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hsp.isUnit).1
  have h_ex : ∀ i : Fin 3,
      FiniteFrame.frameOp ℂ example5point2Frame (example5point2Dual i) =
        example5point2Frame i := by
    intro i
    ext j
    rw [FiniteFrame.frameOp_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [example5point2Frame, example5point2Dual, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] <;>
      ring
  have h_cd : ∀ i : Fin 3,
      FiniteFrame.frameOp ℂ example5point2Frame
          (FiniteFrame.canonicalDual ℂ example5point2Frame i) =
        example5point2Frame i := by
    intro i
    rw [FiniteFrame.canonicalDual_apply]
    change (FiniteFrame.frameOp ℂ example5point2Frame ∘L
      (FiniteFrame.frameOp ℂ example5point2Frame).invSqrt ∘L
      (FiniteFrame.frameOp ℂ example5point2Frame).invSqrt) (example5point2Frame i) =
      example5point2Frame i
    rw [ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hsp, one_apply_eq_self]
  funext i
  exact hinj ((h_cd i).trans (h_ex i).symm)

/-- `(example5point2Frame, example5point2Dual)` is a dual pair in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isDualPair_example5point2 :
    IsDualPair example5point2Frame example5point2Dual := by
  simpa [canonicalDual_example5point2Frame] using
    isDualPair_canonicalDual isFrame_example5point2Frame

/-- `(example5point2Frame, example5point2Dual)` is a `1`-uniform dual pair. -/
theorem isOneUniform_example5point2 :
    IsOneUniform example5point2Frame example5point2Dual := by
  refine ⟨isDualPair_example5point2, (2 / 3 : ℂ), fun i ↦ ?_⟩
  have hrev : ⟪example5point2Frame i, example5point2Dual i⟫_ℂ = (((2 / 3 : ℝ) : ℂ)) := by
    fin_cases i <;>
      simp [example5point2Frame, example5point2Dual, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
    norm_num
  rw [← inner_conj_symm, hrev, Complex.conj_ofReal]
  norm_num

/-- Direct strict inequality `(2 / 3 : ℝ) < numMaxError example5point2Frame example5point2Dual 1`.
-/
theorem two_thirds_lt_numMaxError_one_example5point2 :
    (2 : ℝ) / 3 < numMaxError example5point2Frame example5point2Dual 1 := by
  have hle := numRadius_singleton_le_numMaxError_one example5point2Frame example5point2Dual 0
  have hf0 : ‖example5point2Frame 0‖ = 1 := by
    have hsq : ‖example5point2Frame 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [example5point2Frame]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hg0 : (2 : ℝ) / 3 < ‖example5point2Dual 0‖ := by
    have hsq : ‖example5point2Dual 0‖ ^ 2 = 5 / 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [example5point2Dual]
      norm_num
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by linarith)
  have hinn : ‖⟪example5point2Dual 0, example5point2Frame 0⟫_ℂ‖ = 2 / 3 := by
    rw [isOneUniform_example5point2.inner_eq_div (by norm_num : 0 < 3) 0]
    simp
  rw [hf0, one_mul, hinn] at hle
  linarith

/-- `(example5point2Frame, example5point2Dual)` is not `1`-erasure numerically optimal. -/
theorem not_mem_numOptimalOne_example5point2 :
    (example5point2Frame, example5point2Dual) ∉
      NumOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 := by
  intro hmem
  have hnorm := ((mem_numOptimalOne_iff (by norm_num : 0 < 3)).mp hmem).2 0
  have hfr : (finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) / (3 : ℝ) = 2 / 3 := by
    simp
  have hf0 : ‖example5point2Frame 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [example5point2Frame]
  have hg0 : ‖example5point2Dual 0‖ ^ 2 = 5 / 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [example5point2Dual]
    norm_num
  have hsq : (‖example5point2Frame 0‖ * ‖example5point2Dual 0‖) ^ 2 =
      ((finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) / (3 : ℝ)) ^ 2 :=
    congrArg (· ^ 2) hnorm
  rw [mul_pow, hf0, hg0, hfr] at hsq
  norm_num at hsq

/-- Separation witness showing that `1`-uniformity does not imply `1`-erasure numerical-radius
optimality. -/
theorem exists_isOneUniform_not_mem_numOptimalOne :
    ∃ F G : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsOneUniform F G ∧ (F, G) ∉ NumOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 :=
  ⟨example5point2Frame, example5point2Dual,
    isOneUniform_example5point2, not_mem_numOptimalOne_example5point2⟩

end Example5point2

section CanonicalDualUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteNumTwo : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- If `(F, canonicalDual ℂ F)` is `1`-erasure numerically optimal, then `canonicalParseval ℂ F`
is an equal-norm Parseval frame. -/
theorem isEqualNormParseval_canonicalParseval_of_mem_numOptimalOne {N : ℕ} (hN : 0 < N)
    {F : Fin N → H}
    (h : (F, FiniteFrame.canonicalDual ℂ F) ∈ NumOptimalDualPairs H N 1) :
    FiniteFrame.IsEqualNormParseval ℂ (FiniteFrame.canonicalParseval ℂ F) := by
  have hF : FiniteFrame.IsFrame ℂ F :=
    (isDualPair_of_mem_numOptimalDualPairs h).isFrame_left
  refine ⟨hF.isParseval_canonicalParseval, FiniteFrame.isEqualNorm_iff_norm_sq.mpr fun i j ↦ ?_⟩
  have hnorm : ∀ k : Fin N,
      ‖FiniteFrame.canonicalParseval ℂ F k‖ ^ 2 = (finrank ℂ H : ℝ) / (N : ℝ) := fun k ↦ by
    have h1 := norm_canonicalParseval_sq_eq_inner F k
    have h2 : ⟪F k, FiniteFrame.canonicalDual ℂ F k⟫_ℂ =
        (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, inner_eq_div_of_mem_numOptimalOne hN h k, Complex.conj_ofReal]
    rw [h2, ← Complex.ofReal_pow] at h1
    exact Complex.ofReal_inj.mp h1
  rw [hnorm i, hnorm j]

/-- If `(F, canonicalDual ℂ F)` is `1`-erasure numerically optimal, then `canonicalDual ℂ F` is
the unique `1`-erasure numerically optimal dual frame of `F`. -/
theorem eq_canonicalDual_of_mem_numOptimalOne {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (hc : (F, FiniteFrame.canonicalDual ℂ F) ∈ NumOptimalDualPairs H N 1)
    (hG : (F, G) ∈ NumOptimalDualPairs H N 1) :
    G = FiniteFrame.canonicalDual ℂ F := by
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd0
    funext i
    exact Subsingleton.elim _ _
  · obtain ⟨_, hnorm_c⟩ := (mem_numOptimalOne_iff hN).mp hc
    obtain ⟨hG_dual, hnorm_G⟩ := (mem_numOptimalOne_iff hN).mp hG
    have hdiv_pos : (0 : ℝ) < (finrank ℂ H : ℝ) / (N : ℝ) :=
      div_pos (Nat.cast_pos.mpr hdpos) (Nat.cast_pos.mpr hN)
    have hnorm_eq : ∀ i : Fin N, ‖G i‖ = ‖FiniteFrame.canonicalDual ℂ F i‖ := fun i ↦ by
      have hFi_ne : ‖F i‖ ≠ 0 := by
        intro h0
        have hi := hnorm_c i
        rw [h0, zero_mul] at hi
        linarith
      exact mul_left_cancel₀ hFi_ne ((hnorm_G i).trans (hnorm_c i).symm)
    let U : Fin N → H := fun i ↦ G i - FiniteFrame.canonicalDual ℂ F i
    have hU_sq : ∀ i : Fin N,
        ‖U i‖ ^ 2 + 2 * (⟪U i, FiniteFrame.canonicalDual ℂ F i⟫_ℂ).re = 0 := fun i ↦ by
      have hG_eq : G i = FiniteFrame.canonicalDual ℂ F i + U i := by
        simp [U]
      have hsq : ‖FiniteFrame.canonicalDual ℂ F i + U i‖ ^ 2 =
          ‖FiniteFrame.canonicalDual ℂ F i‖ ^ 2 := by
        rw [← hG_eq, hnorm_eq i]
      rw [norm_add_sq (𝕜 := ℂ) (FiniteFrame.canonicalDual ℂ F i) (U i), inner_re_symm,
        RCLike.re_to_complex] at hsq
      linarith
    have hT_zero :
        (∑ i : Fin N, InnerProductSpace.rankOne ℂ (FiniteFrame.canonicalDual ℂ F i) (U i)) = 0 := by
      ext f
      change (∑ i : Fin N, InnerProductSpace.rankOne ℂ (FiniteFrame.canonicalDual ℂ F i) (U i)) f =
        0
      rw [sum_apply]
      simp only [InnerProductSpace.rankOne_apply]
      simp_rw [FiniteFrame.canonicalDual_apply]
      have hcomp :
          ∑ i : Fin N, ⟪U i, f⟫_ℂ •
              ((FiniteFrame.frameOp ℂ F).invSqrt ∘L (FiniteFrame.frameOp ℂ F).invSqrt) (F i) =
            ((FiniteFrame.frameOp ℂ F).invSqrt ∘L (FiniteFrame.frameOp ℂ F).invSqrt)
              (∑ i : Fin N, ⟪U i, f⟫_ℂ • F i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      rw [hcomp, (sum_null_of_isDualPair hG_dual f).2, map_zero]
    have hsum_inner : ∑ i : Fin N, ⟪U i, FiniteFrame.canonicalDual ℂ F i⟫_ℂ = 0 := by
      have htr := congrArg (fun T : H →L[ℂ] H ↦ T.toLinearMap.trace ℂ H) hT_zero
      rw [ContinuousLinearMap.toLinearMap_sum, map_sum, ContinuousLinearMap.toLinearMap_zero,
        map_zero] at htr
      simpa [InnerProductSpace.trace_rankOne] using htr
    have hsum_re : ∑ i : Fin N, (⟪U i, FiniteFrame.canonicalDual ℂ F i⟫_ℂ).re = 0 := by
      have hre := congrArg Complex.re hsum_inner
      simpa [Complex.re_sum] using hre
    have hsum_U : ∑ i : Fin N, ‖U i‖ ^ 2 = 0 := by
      have hsum_all :
          ∑ i : Fin N, (‖U i‖ ^ 2 + 2 * (⟪U i, FiniteFrame.canonicalDual ℂ F i⟫_ℂ).re) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hU_sq i
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re, mul_zero, add_zero] at hsum_all
    have hU_zero : ∀ i : Fin N, U i = 0 := fun i ↦ by
      have hsq0 : ‖U i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖U j‖).mp hsum_U i
          (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    funext i
    exact sub_eq_zero.mp (hU_zero i)

end CanonicalDualUniqueness

section UnitaryInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitary operators preserve worst-case numerical radius `numMaxError` for every `m`. -/
theorem numMaxError_comp_unitary {N : ℕ} (U : unitary (H →L[ℂ] H)) (F G : Fin N → H) (m : ℕ) :
    numMaxError (fun i ↦ (U : H →L[ℂ] H) (F i)) (fun i ↦ (U : H →L[ℂ] H) (G i)) m =
      numMaxError F G m := by
  rw [numMaxError_def, numMaxError_def]
  have hterm : ∀ Λ : Finset (Fin N),
      numRadius (erasureErrorOp (fun i ↦ (U : H →L[ℂ] H) (F i))
          (fun i ↦ (U : H →L[ℂ] H) (G i)) Λ) =
        numRadius (erasureErrorOp F G Λ) := fun Λ ↦ by
    rw [erasureErrorOp_comp_unitary, numRadius_unitary_conj]
  simp_rw [hterm]

/-- Unitary invariance of `m`-erasure numerically optimal dual pairs:
`(U ∘ F, U ∘ G) ∈ NumOptimalDualPairs H N m ↔ (F, G) ∈ NumOptimalDualPairs H N m`. -/
theorem mem_numOptimalDualPairs_unitary_iff {N : ℕ} (U : unitary (H →L[ℂ] H))
    (F G : Fin N → H) (m : ℕ) :
    (fun i ↦ (U : H →L[ℂ] H) (F i), fun i ↦ (U : H →L[ℂ] H) (G i)) ∈
        NumOptimalDualPairs H N m ↔
      (F, G) ∈ NumOptimalDualPairs H N m := by
  induction m with
  | zero =>
      simp only [mem_numOptimalDualPairs_zero]
      exact isDualPair_comp_unitary_iff U F G
  | succ m ih =>
      simp only [mem_numOptimalDualPairs_succ, ih, numMaxError_comp_unitary]

/-- Unitary invariance specialized to `1`-erasure numerically optimal dual pairs. -/
theorem mem_numOptimalOne_unitary_iff {N : ℕ} (U : unitary (H →L[ℂ] H))
    (F G : Fin N → H) :
    (fun i ↦ (U : H →L[ℂ] H) (F i), fun i ↦ (U : H →L[ℂ] H) (G i)) ∈
        NumOptimalDualPairs H N 1 ↔
      (F, G) ∈ NumOptimalDualPairs H N 1 :=
  mem_numOptimalDualPairs_unitary_iff U F G 1

end UnitaryInvariance

end Papers.arxiv_2412_15709
