module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v1),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.SystemModel
public import PaperLib.LinearAlgebra.Matrix.UnitaryBilinearExtremum

/-!
# Group-Connected BD-RIS and Opposite-Polarized Group-Size-2 Optimality (`arXiv:2412.16097v1`)

This module formalizes group-connected and forest-connected beyond-diagonal RIS (BD-RIS)
architectures using Mathlib's `Finpartition (Finset.univ : Finset (Fin N))` and
`Matrix.IsBlockUnitary`, proves the exact variational received-power characterization and ordering
$P_R^{\mathrm{Single}} \le P_R^{\mathrm{Group}} \le P_R^{\mathrm{Fully}}$, and establishes
Proposition 1 of Nerini and Clerckx, *Dual-Polarized Beyond Diagonal RIS*
(`arXiv:2412.16097v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_16097.forestCircuitComplexity`,
  `Papers.arxiv_2412_16097.groupCircuitComplexity`,
  `Papers.arxiv_2412_16097.one_le_card_of_mem_parts`,
  `Papers.arxiv_2412_16097.card_parts_le`, and `Papers.arxiv_2412_16097.sum_over_parts`:
  circuit complexity (number of tunable impedances) and partition cardinality/summation API for
  forest-connected and group-connected BD-RIS architectures.
- `Papers.arxiv_2412_16097.groupReceivedPower`,
  `Papers.arxiv_2412_16097.IsBlockUnitaryRIS`,
  `Papers.arxiv_2412_16097.norm_sq_cascadedChannel_le_groupReceivedPower`, and
  `Papers.arxiv_2412_16097.exists_isBlockUnitaryRIS_norm_sq_cascadedChannel_eq`: tight upper
  bound and attainability of $P_R^{\mathrm{Group}}$ over block-diagonal unitary scattering matrices.
- `Papers.arxiv_2412_16097.singleReceivedPower_le_groupReceivedPower` and
  `Papers.arxiv_2412_16097.groupReceivedPower_le_fullyReceivedPower`: ordering
  $P_R^{\mathrm{Single}} \le P_R^{\mathrm{Group}} \le P_R^{\mathrm{Fully}}$.
- `Papers.arxiv_2412_16097.IsOppositePolarizedGroup`,
  `Papers.arxiv_2412_16097.IsOppositePolarizedGroup2`,
  `Papers.arxiv_2412_16097.groupCircuitComplexity_of_isOppositePolarizedGroup2`, and
  `Papers.arxiv_2412_16097.groupReceivedPower_eq_fullyReceivedPower_of_isOppositePolarizedGroup2`:
  Proposition 1 showing that pairing opposite-polarized elements into groups of
  size $2$ achieves $P_R^{\mathrm{Group}} = P_R^{\mathrm{Fully}}$ under LoS channels with circuit
  complexity $3 N / 2$.
- `Papers.arxiv_2412_16097.canonicalOppositeGroup2Finpartition` and
  `Papers.arxiv_2412_16097.exists_nondegenerate_group2_ris_witness`: canonical construction for
  even $N$ and unconditional non-degenerate witness for $N = 4, \chi = 1 / 4$.

## Source correspondence

- Section IV (`\label{eq:PR-group}`, Proposition 1 `\label{pro:1}`):
  group-connected BD-RIS received power, circuit complexity, and opposite-polarized group-size-2
  optimality.
-/

public section

namespace Papers.arxiv_2412_16097

open scoped ComplexConjugate Matrix

/-! ## Section 1: Circuit Complexity and Partition Cardinality API -/

/-- Circuit complexity (number of tunable impedances) of a forest-connected BD-RIS with $N$
elements and $G$ connected components: $C_{\mathrm{Forest}}(N, G) = 2 N - G$. -/
def forestCircuitComplexity (N G : ℕ) : ℕ := 2 * N - G

/-- Unfolding lemma for `forestCircuitComplexity`. -/
theorem forestCircuitComplexity_def (N G : ℕ) :
    forestCircuitComplexity N G = 2 * N - G := by
  unfold forestCircuitComplexity; rfl

/-- Circuit complexity (number of tunable impedances) of a group-connected BD-RIS partitioned by
`P`: $C_{\mathrm{Group}}(P) = N + \sum_{S \in P} \frac{|S|(|S| - 1)}{2}$. -/
def groupCircuitComplexity {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) : ℕ :=
  N + ∑ S ∈ P.parts, S.card * (S.card - 1) / 2

/-- Unfolding lemma for `groupCircuitComplexity`. -/
theorem groupCircuitComplexity_def {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    groupCircuitComplexity P = N + ∑ S ∈ P.parts, S.card * (S.card - 1) / 2 := by
  unfold groupCircuitComplexity; rfl

/-- Every part of a partition of `Finset.univ : Finset (Fin N)` has cardinality at least `1`. -/
theorem one_le_card_of_mem_parts {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    {S : Finset (Fin N)} (hS : S ∈ P.parts) : 1 ≤ S.card :=
  Finset.Nonempty.card_pos (P.nonempty_of_mem_parts hS)

/-- The number of parts in a partition of `Finset.univ : Finset (Fin N)` is at most `N`. -/
theorem card_parts_le {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    P.parts.card ≤ N := by
  simpa [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card

/-- A sum over `Fin N` decomposes as an iterated sum over the parts of `P`. -/
theorem sum_over_parts {N : ℕ} {M : Type*} [AddCommMonoid M]
    (P : Finpartition (Finset.univ : Finset (Fin N))) (f : Fin N → M) :
    (∑ S ∈ P.parts, ∑ i ∈ S, f i) = ∑ i : Fin N, f i := by
  simpa only [id_eq, P.biUnion_parts] using (Finset.sum_biUnion (t := id) P.disjoint).symm

/-- Sum of `S.card - 1` over the parts of `P` added to `N` equals `forestCircuitComplexity N
P.parts.card`. -/
theorem sum_card_sub_one_add_eq {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    N + ∑ S ∈ P.parts, (S.card - 1) = forestCircuitComplexity N P.parts.card := by
  have hsum_card : (∑ S ∈ P.parts, S.card) = N := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.sum_card_parts
  have hadd : (∑ S ∈ P.parts, (S.card - 1)) + P.parts.card = N := by
    have h1 : (∑ S ∈ P.parts, (S.card - 1)) + P.parts.card =
        ∑ S ∈ P.parts, ((S.card - 1) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ S ∈ P.parts, ((S.card - 1) + 1)) = ∑ S ∈ P.parts, S.card := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle := one_le_card_of_mem_parts P hS
      omega
    rw [h1, h2, hsum_card]
  have hle : P.parts.card ≤ N := card_parts_le P
  rw [forestCircuitComplexity_def]
  omega

/-- When every group in `P` has size at most `2`, the group-connected circuit complexity equals the
forest-connected circuit complexity with `G = P.parts.card`. -/
theorem groupCircuitComplexity_eq_forestCircuitComplexity_of_le_two {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (h : ∀ S ∈ P.parts, S.card ≤ 2) :
    groupCircuitComplexity P = forestCircuitComplexity N P.parts.card := by
  rw [groupCircuitComplexity_def, ← sum_card_sub_one_add_eq P]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have h1 := one_le_card_of_mem_parts P hS
  have h2 := h S hS
  interval_cases hc : S.card <;> norm_num

/-! ## Section 2: Group Norms, Group Received Power, and Block-Unitary Tightness -/

/-- Euclidean norm $\|\mathbf{h}_S\|_2 = \sqrt{\sum_{i \in S} |h_i|^2}$ of a channel vector
restricted to group `S`. -/
noncomputable def groupNorm {N : ℕ} (h : Fin N → ℂ) (S : Finset (Fin N)) : ℝ :=
  Real.sqrt (∑ i ∈ S, ‖h i‖ ^ 2)

/-- Unfolding lemma for `groupNorm`. -/
theorem groupNorm_def {N : ℕ} (h : Fin N → ℂ) (S : Finset (Fin N)) :
    groupNorm h S = Real.sqrt (∑ i ∈ S, ‖h i‖ ^ 2) := by
  unfold groupNorm; rfl

/-- `groupNorm` is always nonnegative. -/
theorem groupNorm_nonneg {N : ℕ} (h : Fin N → ℂ) (S : Finset (Fin N)) : 0 ≤ groupNorm h S := by
  rw [groupNorm_def]
  exact Real.sqrt_nonneg _

/-- Squared Euclidean norm of a channel vector restricted to group `S`. -/
theorem sq_groupNorm {N : ℕ} (h : Fin N → ℂ) (S : Finset (Fin N)) :
    groupNorm h S ^ 2 = ∑ i ∈ S, ‖h i‖ ^ 2 := by
  rw [groupNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Maximum normalized received power $P_R^{\mathrm{Group}} = \left(\sum_{S \in P}
\|\mathbf{h}_{R,S}\|_2 \|\mathbf{h}_{T,S}\|_2\right)^2$ of a group-connected BD-RIS. -/
noncomputable def groupReceivedPower {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hR hT : Fin N → ℂ) : ℝ :=
  (∑ S ∈ P.parts, groupNorm hR S * groupNorm hT S) ^ 2

/-- Unfolding lemma for `groupReceivedPower`. -/
theorem groupReceivedPower_def {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (hR hT : Fin N → ℂ) :
    groupReceivedPower P hR hT = (∑ S ∈ P.parts, groupNorm hR S * groupNorm hT S) ^ 2 := by
  unfold groupReceivedPower; rfl

/-- `groupReceivedPower` is always nonnegative. -/
theorem groupReceivedPower_nonneg {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (hR hT : Fin N → ℂ) : 0 ≤ groupReceivedPower P hR hT := by
  rw [groupReceivedPower_def]
  exact sq_nonneg _

/-- A group-connected BD-RIS scattering matrix with respect to partition `P` is block-diagonal
unitary (`Matrix.IsBlockUnitary P Θ`). -/
def IsBlockUnitaryRIS {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Matrix.IsBlockUnitary P Θ

/-- Unfolding lemma for `IsBlockUnitaryRIS`. -/
theorem isBlockUnitaryRIS_def {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsBlockUnitaryRIS P Θ = Matrix.IsBlockUnitary P Θ := by
  unfold IsBlockUnitaryRIS; rfl

/-- Characterization of `IsBlockUnitaryRIS`. -/
@[simp]
theorem isBlockUnitaryRIS_iff {N : ℕ} {P : Finpartition (Finset.univ : Finset (Fin N))}
    {Θ : Matrix (Fin N) (Fin N) ℂ} :
    IsBlockUnitaryRIS P Θ ↔ Matrix.IsBlockUnitary P Θ := by
  unfold IsBlockUnitaryRIS; exact Iff.rfl

/-- Every block-unitary group-connected RIS scattering matrix is lossless. -/
theorem IsBlockUnitaryRIS.isLosslessRIS {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsBlockUnitaryRIS P Θ) : IsLosslessRIS Θ :=
  isLosslessRIS_iff.mpr ((Matrix.isBlockUnitary_iff.mp (isBlockUnitaryRIS_iff.mp hΘ)).1)

/-- Every single-connected RIS scattering matrix is block-unitary for any partition `P`. -/
theorem IsSingleConnectedRIS.isBlockUnitaryRIS {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsSingleConnectedRIS Θ) : IsBlockUnitaryRIS P Θ := by
  rcases isSingleConnectedRIS_iff.mp hΘ with ⟨hdiag, hU⟩
  refine isBlockUnitaryRIS_iff.mpr (Matrix.isBlockUnitary_iff.mpr ⟨hU, fun i j hno ↦ ?_⟩)
  have hij : i ≠ j := by
    intro heq
    subst heq
    have hi : i ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨S, hS, hiS⟩
    exact hno ⟨S, hS, hiS, hiS⟩
  exact hdiag hij

/-- Any group-connected BD-RIS scattering matrix achieves normalized received power at most
`groupReceivedPower P hR hT`. -/
theorem norm_sq_cascadedChannel_le_groupReceivedPower {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hR hT : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : IsBlockUnitaryRIS P Θ) :
    ‖cascadedChannel hR Θ hT‖ ^ 2 ≤ groupReceivedPower P hR hT := by
  rw [cascadedChannel_def, groupReceivedPower_def]
  simpa only [groupNorm_def] using
    Matrix.norm_sq_dotProduct_mulVec_le_of_isBlockUnitary P hR hT (isBlockUnitaryRIS_iff.mp hΘ)

/-- There exists a group-connected BD-RIS scattering matrix attaining
`groupReceivedPower P hR hT`. -/
theorem exists_isBlockUnitaryRIS_norm_sq_cascadedChannel_eq {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hR hT : Fin N → ℂ) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      IsBlockUnitaryRIS P Θ ∧ ‖cascadedChannel hR Θ hT‖ ^ 2 = groupReceivedPower P hR hT := by
  rcases Matrix.exists_isBlockUnitary_norm_sq_dotProduct_mulVec_eq P hR hT with ⟨Θ, hΘ, hpow⟩
  refine ⟨Θ, isBlockUnitaryRIS_iff.mpr hΘ, ?_⟩
  rw [cascadedChannel_def, groupReceivedPower_def]
  simpa only [groupNorm_def] using hpow

/-- Single-connected RIS received power never exceeds group-connected BD-RIS received power:
$P_R^{\mathrm{Single}} \le P_R^{\mathrm{Group}}$. -/
theorem singleReceivedPower_le_groupReceivedPower {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hR hT : Fin N → ℂ) :
    singleReceivedPower hR hT ≤ groupReceivedPower P hR hT := by
  rcases exists_isSingleConnectedRIS_norm_sq_cascadedChannel_eq hR hT with ⟨Θ, hΘ, hpow⟩
  rw [← hpow]
  exact norm_sq_cascadedChannel_le_groupReceivedPower P hR hT (hΘ.isBlockUnitaryRIS P)

/-- Group-connected BD-RIS received power never exceeds fully-connected BD-RIS received power:
$P_R^{\mathrm{Group}} \le P_R^{\mathrm{Fully}}$. -/
theorem groupReceivedPower_le_fullyReceivedPower {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hR hT : Fin N → ℂ) :
    groupReceivedPower P hR hT ≤ fullyReceivedPower hR hT := by
  rcases exists_isBlockUnitaryRIS_norm_sq_cascadedChannel_eq P hR hT with ⟨Θ, hΘ, hpow⟩
  rw [← hpow]
  exact norm_sq_cascadedChannel_le_fullyReceivedPower hR hT hΘ.isLosslessRIS

/-! ## Section 3: Proposition 1 — Opposite-Polarized Group-Size-2 BD-RIS Optimality -/

/-- A subset `S` of RIS elements is an opposite-polarized pair if it has cardinality `2` and
contains one vertically polarized element and one horizontally polarized element. -/
def IsOppositePolarizedGroup (N : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = 2 ∧ ∃ i ∈ S, ∃ j ∈ S,
    risElementPolarization N i = .vertical ∧ risElementPolarization N j = .horizontal

/-- Unfolding lemma for `IsOppositePolarizedGroup`. -/
theorem isOppositePolarizedGroup_def (N : ℕ) (S : Finset (Fin N)) :
    IsOppositePolarizedGroup N S = (S.card = 2 ∧ ∃ i ∈ S, ∃ j ∈ S,
      risElementPolarization N i = .vertical ∧ risElementPolarization N j = .horizontal) := by
  unfold IsOppositePolarizedGroup; rfl

/-- Decidability of `IsOppositePolarizedGroup N S`. -/
instance instDecidableIsOppositePolarizedGroup (N : ℕ) (S : Finset (Fin N)) :
    Decidable (IsOppositePolarizedGroup N S) :=
  decidable_of_iff
    (S.card = 2 ∧ ∃ i ∈ S, ∃ j ∈ S,
      risElementPolarization N i = .vertical ∧ risElementPolarization N j = .horizontal)
    (by rw [isOppositePolarizedGroup_def])

/-- Characterization of `IsOppositePolarizedGroup` via filtered polarization counts. -/
theorem isOppositePolarizedGroup_iff_card_filter (N : ℕ) (S : Finset (Fin N)) :
    IsOppositePolarizedGroup N S ↔
      (S.filter fun i ↦ risElementPolarization N i = .vertical).card = 1 ∧
        (S.filter fun i ↦ risElementPolarization N i = .horizontal).card = 1 := by
  rw [isOppositePolarizedGroup_def]
  have heq : (S.filter fun i ↦ risElementPolarization N i = .horizontal) =
      S.filter fun i ↦ ¬ risElementPolarization N i = .vertical := by
    refine Finset.filter_congr fun i _ ↦ ?_
    cases risElementPolarization N i <;> simp
  have hsplit : (S.filter fun i ↦ risElementPolarization N i = .vertical).card +
      (S.filter fun i ↦ risElementPolarization N i = .horizontal).card = S.card := by
    rw [heq]
    exact Finset.card_filter_add_card_filter_not
      (p := fun i ↦ risElementPolarization N i = .vertical)
  constructor
  · rintro ⟨hcard, i, hi, j, hj, hiV, hjH⟩
    have hV_pos : 1 ≤ (S.filter fun k ↦ risElementPolarization N k = .vertical).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hiV⟩⟩
    have hH_pos : 1 ≤ (S.filter fun k ↦ risElementPolarization N k = .horizontal).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjH⟩⟩
    omega
  · rintro ⟨hV, hH⟩
    have hcard : S.card = 2 := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
      0 < (S.filter fun k ↦ risElementPolarization N k = .vertical).card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
      0 < (S.filter fun k ↦ risElementPolarization N k = .horizontal).card)
    rw [Finset.mem_filter] at hi hj
    exact ⟨hcard, i, hi.1, j, hj.1, hi.2, hj.2⟩

/-- A partition `P` forms an opposite-polarized group-size-2 BD-RIS architecture if every part
is an opposite-polarized pair. -/
def IsOppositePolarizedGroup2 {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) : Prop :=
  ∀ S ∈ P.parts, IsOppositePolarizedGroup N S

/-- Unfolding lemma for `IsOppositePolarizedGroup2`. -/
theorem isOppositePolarizedGroup2_def {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    IsOppositePolarizedGroup2 P = (∀ S ∈ P.parts, IsOppositePolarizedGroup N S) := by
  unfold IsOppositePolarizedGroup2; rfl

/-- For an opposite-polarized group-size-2 partition, `2 * P.parts.card = N`. -/
theorem two_mul_card_parts_of_isOppositePolarizedGroup2 {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOppositePolarizedGroup2 P) :
    2 * P.parts.card = N := by
  have hsum : (∑ S ∈ P.parts, S.card) = N := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.sum_card_parts
  have hparts : (∑ S ∈ P.parts, S.card) = ∑ _S ∈ P.parts, 2 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact ((isOppositePolarizedGroup_def N S).mp ((isOppositePolarizedGroup2_def P).mp hP S hS)).1
  rw [hparts, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- Any RIS admitting an opposite-polarized group-size-2 partition has an even number of elements.
-/
theorem even_of_isOppositePolarizedGroup2 {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOppositePolarizedGroup2 P) :
    Even N := by
  have h := two_mul_card_parts_of_isOppositePolarizedGroup2 hP
  exact ⟨P.parts.card, by omega⟩

/-- The circuit complexity of any opposite-polarized group-size-2 BD-RIS is `3 * N / 2`. -/
theorem groupCircuitComplexity_of_isOppositePolarizedGroup2 {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOppositePolarizedGroup2 P) :
    groupCircuitComplexity P = 3 * N / 2 := by
  have hle2 : ∀ S ∈ P.parts, S.card ≤ 2 := fun S hS ↦
    (((isOppositePolarizedGroup_def N S).mp
      ((isOppositePolarizedGroup2_def P).mp hP S hS)).1).le
  rw [groupCircuitComplexity_eq_forestCircuitComplexity_of_le_two P hle2,
    forestCircuitComplexity_def]
  have htwo := two_mul_card_parts_of_isOppositePolarizedGroup2 hP
  omega

/-- On any opposite-polarized pair `S` and any LoS channel `hTilde`, the group norm of the
dual-polarized channel equals $\sqrt{1 + \chi}$. -/
theorem groupNorm_polarizedChannel_of_isOppositePolarizedGroup {N : ℕ} {S : Finset (Fin N)}
    (hS : IsOppositePolarizedGroup N S) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {hTilde : Fin N → ℂ} (hh : IsLoSChannel hTilde) :
    groupNorm (polarizedChannel N pol χ hTilde) S = Real.sqrt (1 + χ) := by
  rcases (isOppositePolarizedGroup_def N S).mp hS with ⟨hcard, i, hi, j, hj, hiV, hjH⟩
  have hij : i ≠ j := fun h ↦ by
    rw [h, hjH] at hiV
    cases hiV
  have hSeq : S = {i, j} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rcases Finset.mem_singleton.mp hx with rfl
        exact hj
    · rw [Finset.card_pair hij, hcard]
  rw [groupNorm_def, hSeq, Finset.sum_pair hij,
    norm_sq_polarizedChannel pol hχ hTilde i, norm_sq_polarizedChannel pol hχ hTilde j,
    hh.norm_sq_eq_one i, hh.norm_sq_eq_one j, mul_one, mul_one, hiV, hjH]
  cases pol <;> simp [add_comm]

/-- Under an opposite-polarized group-size-2 partition and LoS channels, the group-connected
received power is $\frac{(1 + \chi)^2}{4} N^2$. -/
theorem groupReceivedPower_of_isOppositePolarizedGroup2 {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOppositePolarizedGroup2 P)
    (polR polT : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [groupReceivedPower_def]
  have hsum :
      (∑ S ∈ P.parts,
        groupNorm (polarizedChannel N polR χ hR) S *
          groupNorm (polarizedChannel N polT χ hT) S) =
        (P.parts.card : ℝ) * (1 + χ) := by
    have hterm : ∀ S ∈ P.parts,
        groupNorm (polarizedChannel N polR χ hR) S *
          groupNorm (polarizedChannel N polT χ hT) S = 1 + χ := by
      intro S hS
      have hS' := (isOppositePolarizedGroup2_def P).mp hP S hS
      rw [groupNorm_polarizedChannel_of_isOppositePolarizedGroup hS' polR hχ hhR,
        groupNorm_polarizedChannel_of_isOppositePolarizedGroup hS' polT hχ hhT,
        ← Real.sqrt_mul (by linarith), Real.sqrt_mul_self (by linarith)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have htwo : ((P.parts.card : ℝ) * 2) = (N : ℝ) := by
    exact_mod_cast (by have h := two_mul_card_parts_of_isOppositePolarizedGroup2 hP; omega :
      P.parts.card * 2 = N)
  rw [← htwo]
  ring

/-- **Proposition 1**: Under opposite Tx and Rx polarizations and LoS channels,
any opposite-polarized group-size-2 BD-RIS achieves the full-connected BD-RIS received power:
$P_R^{\mathrm{Group}} = P_R^{\mathrm{Fully}}$. -/
theorem groupReceivedPower_eq_fullyReceivedPower_of_isOppositePolarizedGroup2 {N : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOppositePolarizedGroup2 P)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) := by
  subst hpol
  rw [groupReceivedPower_of_isOppositePolarizedGroup2 hP polT.opposite polT hχ hhR hhT,
    fullyReceivedPower_polarizedChannel_opposite_of_isLoSChannel
      (even_of_isOppositePolarizedGroup2 hP) polT hχ hhR hhT]

private def canonicalOppositePair (N : ℕ) (k : Fin (N / 2)) : Finset (Fin N) :=
  {⟨k.1, by omega⟩, ⟨k.1 + N / 2, by omega⟩}

private theorem canonicalOppositePair_inj {N : ℕ} {k₁ k₂ : Fin (N / 2)}
    (h : canonicalOppositePair N k₁ = canonicalOppositePair N k₂) : k₁ = k₂ := by
  have hk1 : (⟨k₁.1, by omega⟩ : Fin N) ∈ canonicalOppositePair N k₂ := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  simp only [canonicalOppositePair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk1
  rcases hk1 with hk1 | hk1
  · exact Fin.ext hk1
  · exfalso; omega

private theorem canonicalOppositePair_disjoint {N : ℕ} {k₁ k₂ : Fin (N / 2)} (hne : k₁ ≠ k₂) :
    Disjoint (canonicalOppositePair N k₁) (canonicalOppositePair N k₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [canonicalOppositePair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2 <;>
    have hval := congrArg Fin.val hx2 <;> dsimp only at hval
  · exact hne (Fin.ext hval)
  · omega
  · omega
  · exact hne (Fin.ext (by omega))

/-- Canonical partition of `Fin N` (for even `N`) pairing each vertical element `k` with the
horizontal element `k + N / 2`. -/
def canonicalOppositeGroup2Finpartition (N : ℕ) (hN : Even N) :
    Finpartition (Finset.univ : Finset (Fin N)) where
  parts := Finset.univ.image (canonicalOppositePair N)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_coe.mp hS₁ |> Finset.mem_image.mp with ⟨k₁, _, rfl⟩
    rcases Finset.mem_coe.mp hS₂ |> Finset.mem_image.mp with ⟨k₂, _, rfl⟩
    exact canonicalOppositePair_disjoint fun h ↦ hne (congrArg (canonicalOppositePair N) h)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    by_cases hx : (x : ℕ) < N / 2
    · refine ⟨canonicalOppositePair N ⟨x.1, hx⟩, ⟨⟨x.1, hx⟩, rfl⟩, ?_⟩
      exact Finset.mem_insert_self _ _
    · have hxge : N / 2 ≤ x.1 := not_lt.mp hx
      have hEven : x.1 - N / 2 < N / 2 := by
        rcases hN with ⟨m, rfl⟩
        have hlt := x.isLt
        omega
      refine ⟨canonicalOppositePair N ⟨x.1 - N / 2, hEven⟩, ⟨⟨x.1 - N / 2, hEven⟩, rfl⟩, ?_⟩
      refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
      dsimp only
      omega
  bot_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    have hmem : (⟨k.1, by omega⟩ : Fin N) ∈ canonicalOppositePair N k :=
      Finset.mem_insert_self _ _
    rw [hk] at hmem
    exact Finset.notMem_empty _ hmem

/-- Every part of `canonicalOppositeGroup2Finpartition N hN` is an opposite-polarized pair. -/
theorem isOppositePolarizedGroup2_canonicalOppositeGroup2Finpartition (N : ℕ) (hN : Even N) :
    IsOppositePolarizedGroup2 (canonicalOppositeGroup2Finpartition N hN) := by
  rw [isOppositePolarizedGroup2_def]
  intro S hS
  change S ∈ Finset.univ.image (canonicalOppositePair N) at hS
  rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
  rw [isOppositePolarizedGroup_def]
  have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + N / 2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  refine ⟨Finset.card_pair hne, ⟨k.1, by omega⟩, Finset.mem_insert_self _ _,
    ⟨k.1 + N / 2, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl), ?_, ?_⟩
  · exact risElementPolarization_of_lt k.isLt
  · exact risElementPolarization_of_ge (by dsimp only; omega)

/-- The circuit complexity of `canonicalOppositeGroup2Finpartition N hN` is `3 * N / 2`. -/
theorem groupCircuitComplexity_canonicalOppositeGroup2Finpartition (N : ℕ) (hN : Even N) :
    groupCircuitComplexity (canonicalOppositeGroup2Finpartition N hN) = 3 * N / 2 :=
  groupCircuitComplexity_of_isOppositePolarizedGroup2
    (isOppositePolarizedGroup2_canonicalOppositeGroup2Finpartition N hN)

/-- Unconditional non-degenerate witness for $N = 4$ and $\chi = 1 / 4$: there exists an
opposite-polarized group-size-2 partition `P` of circuit complexity `6`, non-constant LoS channels
`hR, hT`, opposite polarizations, and a block-diagonal unitary scattering matrix `Θ` attaining
$P_R^{\mathrm{Group}} = 25 / 4 = P_R^{\mathrm{Fully}}$. -/
theorem exists_nondegenerate_group2_ris_witness :
    ∃ (P : Finpartition (Finset.univ : Finset (Fin 4))) (hR hT : Fin 4 → ℂ)
      (polR polT : Polarization) (Θ : Matrix (Fin 4) (Fin 4) ℂ),
      IsOppositePolarizedGroup2 P ∧
        groupCircuitComplexity P = 6 ∧
        IsLoSChannel hR ∧ IsLoSChannel hT ∧
        (∃ i j : Fin 4, hR i ≠ hR j) ∧ (∃ i j : Fin 4, hT i ≠ hT j) ∧
        polR = polT.opposite ∧
        IsBlockUnitaryRIS P Θ ∧
        ‖cascadedChannel (polarizedChannel 4 polR (1 / 4) hR) Θ
            (polarizedChannel 4 polT (1 / 4) hT)‖ ^ 2 = 25 / 4 ∧
        (25 / 4 : ℝ) =
          fullyReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
            (polarizedChannel 4 polT (1 / 4) hT) := by
  have hEven : Even (4 : ℕ) := ⟨2, rfl⟩
  let P := canonicalOppositeGroup2Finpartition 4 hEven
  let hR : Fin 4 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else -1
  let hT : Fin 4 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else Complex.I
  have hP : IsOppositePolarizedGroup2 P :=
    isOppositePolarizedGroup2_canonicalOppositeGroup2Finpartition 4 hEven
  have hC : groupCircuitComplexity P = 6 := by
    rw [groupCircuitComplexity_canonicalOppositeGroup2Finpartition 4 hEven]
  have hhR : IsLoSChannel hR := by
    rw [isLoSChannel_def]
    intro n
    dsimp [hR]
    split_ifs <;> simp
  have hhT : IsLoSChannel hT := by
    rw [isLoSChannel_def]
    intro n
    dsimp [hT]
    split_ifs <;> simp
  have hR_nonconst : ∃ i j : Fin 4, hR i ≠ hR j :=
    ⟨0, 1, by simp [hR]; norm_num⟩
  have hT_nonconst : ∃ i j : Fin 4, hT i ≠ hT j :=
    ⟨0, 1, by simp [hT, Complex.ext_iff]⟩
  have hpol : Polarization.horizontal = Polarization.vertical.opposite :=
    Polarization.opposite_vertical.symm
  have hχ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rcases exists_isBlockUnitaryRIS_norm_sq_cascadedChannel_eq P
      (polarizedChannel 4 .horizontal (1 / 4) hR)
      (polarizedChannel 4 .vertical (1 / 4) hT) with
    ⟨Θ, hΘ, hpow⟩
  have hG :
      groupReceivedPower P (polarizedChannel 4 .horizontal (1 / 4) hR)
        (polarizedChannel 4 .vertical (1 / 4) hT) = 25 / 4 := by
    rw [groupReceivedPower_of_isOppositePolarizedGroup2 hP .horizontal .vertical hχ hhR hhT]
    norm_num
  have hF :
      (25 / 4 : ℝ) =
        fullyReceivedPower (polarizedChannel 4 .horizontal (1 / 4) hR)
          (polarizedChannel 4 .vertical (1 / 4) hT) := by
    rw [← hG, groupReceivedPower_eq_fullyReceivedPower_of_isOppositePolarizedGroup2 hP hpol hχ hhR
      hhT]
  exact ⟨P, hR, hT, .horizontal, .vertical, Θ, hP, hC, hhR, hhT, hR_nonconst, hT_nonconst, hpol,
    hΘ, hpow.trans hG, hF⟩

end Papers.arxiv_2412_16097
