module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuh-Hwa Franklin Liu and Su-Chuan Shih,
   "Algorithms for Multi-Criteria Decision-Making and Efficiency Analysis Problems",
   arXiv:2406.06090 (v1), https://arxiv.org/abs/2406.06090v1.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2406_06090.FourPhaseProcedure
public import Papers.arxiv_2406_06090.SuperBenchmarks

/-!
# Worked Numerical Examples, Prose-Completion Properties, and Super-Efficiency Witnesses

Prose-completion properties across Virtual Gap Analysis (VGA) and radial DEA, exact formalization
of the Section 5 worked numerical examples (Tables 1, 2, and 3), and standing-assumption
(`n ≥ 2(m + s)`) super-efficiency discrepancy witnesses for Liu and Shih (2024),
`arXiv:2406.06090v1`.

## Main declarations

- **Prose-completion properties**: `tapInputShare_mul_tapObj`, `one_sub_tapInputShare_mul_tapObj`,
  `tscAnchorPoint_l1_eq_abs`, `tscAnchorPoint_quadrant`, `isPTEfficient_of_mem_refPeerSet`,
  `pi_eq_zero_of_not_isPTEfficient`, `tsc_peer_avInput_eq_avOutput_of_mem_refPeerSet`,
  `DecisionMatrix.reindexDMU`, `pt_reindexDMU_optimal_of_support`,
  `pt_reindexDMU_optimal_of_isPTEfficient`, `tsc_reindexDMU_optimal_of_support`,
  `IsCRSRadialFeasible`, `ptEfficiency_le_crsRadial`.
- **Worked numerical example (`table1DecisionMatrix`)**: `isPTEfficient_table1_iff`,
  `dmuK_pt_optimal`, `dmuK_tsc_interval_optimal`, `dmuB_superEfficiency_optimal`,
  `dmuD_superEfficiency_optimal`, `dmuB_dmuD_superEfficiency_ranking`.
- **Standing-assumption (`n ≥ 2(m + s)`) super-efficiency witnesses**:
  `exists_standing_literal_superPrimal_unbounded`, `exists_standing_superPrimal_neg_peer_gap`,
  `exists_standing_super_benchmark_ne_peerSum`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
- `\label{sec:2.2}` (line 191): `isPTEfficient_of_mem_refPeerSet`,
  `pi_eq_zero_of_not_isPTEfficient`.
- `\label{sec:2.3}`, `\label{Eq:27}`, `\label{Eq:38}` (line 275): `tapInputShare_mul_tapObj`,
  `one_sub_tapInputShare_mul_tapObj`, `tsc_peer_avInput_eq_avOutput_of_mem_refPeerSet`.
- `\label{sec:5}`, `\label{sec:5.1}`–`\label{sec:5.2}`, `\label{table:1}`, `\label{table:2}`,
  `\label{table:3}` (lines 728–967): `tscAnchorPoint_l1_eq_abs`, `tscAnchorPoint_quadrant`,
  `DecisionMatrix.reindexDMU`, `pt_reindexDMU_optimal_of_support`,
  `pt_reindexDMU_optimal_of_isPTEfficient`, `tsc_reindexDMU_optimal_of_support`,
  `isPTEfficient_table1_iff`, `dmuK_pt_optimal`, `dmuK_tsc_interval_optimal`,
  `dmuB_superEfficiency_optimal`, `dmuD_superEfficiency_optimal`,
  `dmuB_dmuD_superEfficiency_ranking`.
- Appendix B (lines 1124–1129): `IsCRSRadialFeasible`,
  `ptEfficiency_le_crsRadial`.

## Formulation notes

1. **Standing-assumption (`n ≥ 2(m + s)`) super-efficiency discrepancies (`\label{sec:2.1}`,
   `\label{Eq:60}`–`\label{Eq:61}`, `\label{Eq:65}`, `\label{Eq:68}`,
   `\label{Eq:77}`–`\label{Eq:78}`, `\label{Eq:81}`, `\label{Eq:85}`)**: because
   `table1DecisionMatrix` has `n = 6 < 2(2 + 2) = 8`, Section 5 below constructs a strictly
   positive `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` satisfying `n = 6 = 2(m + s)` and
   `IsPTEfficient D 0` on which the literal `τ ≤` primal bounds are unbounded above and exclude
   the Step-II optimal `sPT` primal (`exists_standing_literal_superPrimal_unbounded`), optimal
   repaired `sPT` and `sTSc` primals exhibit strictly negative peer virtual gaps
   (`exists_standing_superPrimal_neg_peer_gap`), and optimal `sPT` and `sTSc` duals exhibit strict
   input slack `peerSumInput < sptBenchmarkInput` (`exists_standing_super_benchmark_ne_peerSum`).
2. **Table 3 column `sTS2-II` row shift for `dmuB` (`\label{table:3}`)**: in column `sTS2-II` of
   `dmuB`, the printed entries in rows R4–R10 are shifted upward by one row (`2.4868` is printed on
   the `Ξ_o` row above `E_o`); the exact `sTS2` super-efficiency score of `dmuB` at
   `κ = 567 / 1327` is `33279145334632 / 13382291107711 ≈ 2.4868`, proved in
   `dmuB_superEfficiency_optimal` and `dmuB_dmuD_superEfficiency_ranking`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. General Prose-Completion Properties -/

section ProseCompletion

section TapShareIdentities
variable {I R : Type*} [Fintype I] [Fintype R]

/-- Multiplying the input adjustment share `tapInputShare Q P` by `tapObj τ Q P` recovers the
input portion `∑ i, Q i * τ` whenever `Q` and `P` are coordinatewise nonnegative. -/
theorem tapInputShare_mul_tapObj (τ : ℝ) {Q : I → ℝ} {P : R → ℝ}
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r) :
    tapInputShare Q P * tapObj τ Q P = ∑ i, Q i * τ := by
  rw [tapInputShare_def, tapObj_eq_mul_sum, ← Finset.sum_mul]
  split_ifs with h0
  · have hQsum0 : (∑ i, Q i) = 0 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hQ i,
        Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hP r]
    rw [h0, hQsum0]; ring
  · calc (∑ i, Q i) / ((∑ i, Q i) + ∑ r, P r) * (τ * ((∑ i, Q i) + ∑ r, P r))
        = (∑ i, Q i) / ((∑ i, Q i) + ∑ r, P r) * ((∑ i, Q i) + ∑ r, P r) * τ := by ring
      _ = (∑ i, Q i) * τ := by rw [div_mul_cancel₀ _ h0]

/-- Multiplying the complementary output adjustment share `1 - tapInputShare Q P` by
`tapObj τ Q P` recovers the output portion `∑ r, P r * τ` whenever `Q` and `P` are coordinatewise
nonnegative. -/
theorem one_sub_tapInputShare_mul_tapObj (τ : ℝ) {Q : I → ℝ} {P : R → ℝ}
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r) :
    (1 - tapInputShare Q P) * tapObj τ Q P = ∑ r, P r * τ := by
  have h1 := tapInputShare_mul_tapObj τ hQ hP
  have h2 := tapObj_def τ (Q := Q) (P := P)
  linarith

end TapShareIdentities

section AnchorPointGeometry

/-- For any partition share `γ ∈ [0, 1]`, the rectilinear (`L¹`) norm of `tscAnchorPoint γ ω`
equals `|ω|`. -/
theorem tscAnchorPoint_l1_eq_abs {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ω : ℝ) :
    |(tscAnchorPoint γ ω).1| + |(tscAnchorPoint γ ω).2| = |ω| := by
  rw [tscAnchorPoint_def]
  simp only [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hγ1), abs_of_nonneg hγ0]
  ring

/-- For any strict interior share `γ ∈ (0, 1)`, `tscAnchorPoint γ ω` lies strictly in the fourth
quadrant `(+, -)` when `0 < ω` and strictly in the second quadrant `(-, +)` when `ω < 0`. -/
theorem tscAnchorPoint_quadrant {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ω : ℝ) :
    (0 < ω → 0 < (tscAnchorPoint γ ω).1 ∧ (tscAnchorPoint γ ω).2 < 0) ∧
      (ω < 0 → (tscAnchorPoint γ ω).1 < 0 ∧ 0 < (tscAnchorPoint γ ω).2) := by
  rw [tscAnchorPoint_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  exact ⟨fun hω ↦ ⟨mul_pos h1γ hω, by nlinarith⟩,
    fun hω ↦ ⟨mul_neg_of_pos_of_neg h1γ hω, by nlinarith⟩⟩

end AnchorPointGeometry

section PeerEfficiencyAndEquator
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Every active reference peer `j ∈ refPeerSet π` in an optimal PT primal–dual pair at goal price
`0 < τ` is itself PT-efficient (`IsPTEfficient D j`). -/
theorem isPTEfficient_of_mem_refPeerSet [Nonempty I] {D : DecisionMatrix I R J} {o j : J}
    {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (hj : j ∈ refPeerSet π) :
    IsPTEfficient D j := by
  obtain ⟨hv, hu⟩ := pt_price_pos hτ hP.feasible
  have hgap0 : ptVirtualGap D v u j = 0 := ptVirtualGap_eq_zero_of_mem_refPeerSet hP hD hj
  let c : ℝ := 1 + (∑ i, 1 / (D.input i j * v i)) + ∑ r, 1 / (D.output r j * u r)
  have hxi : ∀ i, 0 < D.input i j * v i := fun i ↦ mul_pos (D.input_pos i j) (hv i)
  have hyr : ∀ r, 0 < D.output r j * u r := fun r ↦ mul_pos (D.output_pos r j) (hu r)
  have hsi := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (one_div_pos.mpr (hxi i)).le
  have hsr := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ (one_div_pos.mpr (hyr r)).le
  have hc : 0 < c := by dsimp only [c]; linarith
  rw [isPTEfficient_iff_exists_zero_virtualGap]
  refine ⟨c • v, c • u, isPTPrimalFeasible_iff.mpr ⟨fun k ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩, ?_⟩
  · rw [ptVirtualGap_smul]; exact mul_nonneg hc.le (hP.feasible.gap_nonneg k)
  · have hle : 1 / (D.input i j * v i) ≤ c := by
      have h1 := Finset.single_le_sum (fun i' _ ↦ (one_div_pos.mpr (hxi i')).le) (Finset.mem_univ i)
      dsimp only [c]; linarith
    have hm := mul_le_mul_of_nonneg_right hle (hxi i).le
    rw [one_div_mul_cancel (hxi i).ne'] at hm
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm c (D.input i j) (v i)] using hm
  · have hle : 1 / (D.output r j * u r) ≤ c := by
      have h1 := Finset.single_le_sum (fun r' _ ↦ (one_div_pos.mpr (hyr r')).le) (Finset.mem_univ r)
      dsimp only [c]; linarith
    have hm := mul_le_mul_of_nonneg_right hle (hyr r).le
    rw [one_div_mul_cancel (hyr r).ne'] at hm
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm c (D.output r j) (u r)] using hm
  · rw [ptVirtualGap_smul, hgap0, mul_zero]

/-- Any DMU `j` that is not PT-efficient receives zero intensity `π j = 0` in every optimal PT
primal–dual evaluation at goal price `0 < τ`. -/
theorem pi_eq_zero_of_not_isPTEfficient [Nonempty I] {D : DecisionMatrix I R J} {o j : J}
    {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (hj : ¬ IsPTEfficient D j) :
    π j = 0 := by
  by_contra hne
  have hpos : 0 < π j := lt_of_le_of_ne (hD.feasible.pi_nonneg j) (Ne.symm hne)
  exact hj (isPTEfficient_of_mem_refPeerSet hτ hP hD (mem_refPeerSet_iff.mpr hpos))

/-- Every active reference peer `j ∈ refPeerSet π` of an optimal TSc primal–dual pair has zero TSc
virtual gap `tscVirtualGap D v u w j = 0` and lies on the Efficiency Equator
`avInput D v γ w j = avOutput D u γ w j` for every partition share `γ`. -/
theorem tsc_peer_avInput_eq_avOutput_of_mem_refPeerSet {D : DecisionMatrix I R J} {o j : J}
    {κ τ γ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P)
    (hj : j ∈ refPeerSet π) :
    tscVirtualGap D v u w j = 0 ∧ avInput D v γ w j = avOutput D u γ w j := by
  have hcs := ((tsc_complementary_slackness_iff hD.feasible hP.feasible).mp
    (tsc_strong_duality_eq hP hD)).1 j
  have hgap : tscVirtualGap D v u w j = 0 :=
    (mul_eq_zero.mp hcs).resolve_right (mem_refPeerSet_iff.mp hj).ne'
  exact ⟨hgap, by linarith [avInput_sub_avOutput_eq_tscVirtualGap D v u γ w j]⟩

end PeerEfficiencyAndEquator

end ProseCompletion

/-! ### 2. Eliminating Inactive / Inefficient DMUs via Column Reindexing -/

namespace DecisionMatrix
section ReindexAPI
variable {I R J J' : Type*}

/-- Reindex or restrict the DMU columns of `D` along an embedding `e : J' ↪ J`. -/
def reindexDMU (D : DecisionMatrix I R J) (e : J' ↪ J) : DecisionMatrix I R J' where
  input := D.input.submatrix id e
  output := D.output.submatrix id e
  input_pos i j' := D.input_pos i (e j')
  output_pos r j' := D.output_pos r (e j')

theorem reindexDMU_def (D : DecisionMatrix I R J) (e : J' ↪ J) :
    D.reindexDMU e = ⟨D.input.submatrix id e, D.output.submatrix id e,
      fun i j' ↦ D.input_pos i (e j'), fun r j' ↦ D.output_pos r (e j')⟩ := rfl

theorem reindexDMU_input (D : DecisionMatrix I R J) (e : J' ↪ J) :
    (D.reindexDMU e).input = D.input.submatrix id e := rfl

theorem reindexDMU_output (D : DecisionMatrix I R J) (e : J' ↪ J) :
    (D.reindexDMU e).output = D.output.submatrix id e := rfl

@[simp, grind =] theorem reindexDMU_input_apply (D : DecisionMatrix I R J) (e : J' ↪ J)
    (i : I) (j' : J') : (D.reindexDMU e).input i j' = D.input i (e j') := rfl

@[simp, grind =] theorem reindexDMU_output_apply (D : DecisionMatrix I R J) (e : J' ↪ J)
    (r : R) (j' : J') : (D.reindexDMU e).output r j' = D.output r (e j') := rfl

end ReindexAPI
end DecisionMatrix

section ReindexInvariance

section
variable {I R J J' : Type*} [Fintype I] [Fintype R]

private lemma pv_reindexDMU_eq (D : DecisionMatrix I R J) (e : J' ↪ J) (v : I → ℝ) (u : R → ℝ)
    (j' : J') :
    pvInput (D.reindexDMU e) v j' = pvInput D v (e j') ∧
      pvOutput (D.reindexDMU e) u j' = pvOutput D u (e j') :=
  ⟨by simp [pvInput_def], by simp [pvOutput_def]⟩
end

section
variable {I R J J' : Type*} [Fintype J] [Fintype J']

private lemma sum_comp_embedding_of_support (e : J' ↪ J) {π : J → ℝ}
    (hsupp : ∀ j, π j ≠ 0 → j ∈ Set.range e) (g : J → ℝ) :
    (∑ j' : J', g (e j') * π (e j')) = ∑ j : J, g j * π j := by
  classical
  rw [← Finset.sum_map Finset.univ e (fun j ↦ g j * π j)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hpi0 : π j = 0 := by
    by_contra hne
    obtain ⟨j', rfl⟩ := hsupp j hne
    exact hj (Finset.mem_map_of_mem e (Finset.mem_univ j'))
  rw [hpi0, mul_zero]

private lemma isPTDualFeasible_reindexDMU_of_support {D : DecisionMatrix I R J} (e : J' ↪ J)
    {o' : J'} {o : J} (ho : e o' = o) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsPTDualFeasible D o π Q P) (hsupp : ∀ j, π j ≠ 0 → j ∈ Set.range e) :
    IsPTDualFeasible (D.reindexDMU e) o' (π ∘ e) Q P := by
  refine isPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_,
    fun j' ↦ hD.pi_nonneg (e j'), hD.q_nonneg, hD.p_nonneg⟩
  · simp only [DecisionMatrix.reindexDMU_input_apply, Function.comp_apply, ho]
    rw [sum_comp_embedding_of_support e hsupp (fun j ↦ D.input i j)]
    exact hD.input_eq i
  · simp only [DecisionMatrix.reindexDMU_output_apply, Function.comp_apply, ho]
    rw [sum_comp_embedding_of_support e hsupp (fun j ↦ D.output r j)]
    exact hD.output_eq r
end

variable {I R J J' : Type*} [Fintype I] [Fintype R] [Fintype J] [Fintype J']

/-- Restricting `D` along `e : J' ↪ J` preserves PT primal and dual optimality, virtual gap,
efficiency score, and first SIC scalar whenever `e o' = o` and all active peers with `π j ≠ 0` lie
in `Set.range e`. -/
theorem pt_reindexDMU_optimal_of_support {D : DecisionMatrix I R J} (e : J' ↪ J) {o' : J'}
    {o : J} (ho : e o' = o) {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (hsupp : ∀ j, π j ≠ 0 → j ∈ Set.range e) :
    IsPTPrimalOptimal (D.reindexDMU e) o' τ v u ∧
      IsPTDualOptimal (D.reindexDMU e) o' τ (π ∘ e) Q P ∧
      ptVirtualGap (D.reindexDMU e) v u o' = ptVirtualGap D v u o ∧
      ptEfficiency (D.reindexDMU e) v u o' = ptEfficiency D v u o ∧
      firstSICScalar (π ∘ e) = firstSICScalar π := by
  have hgap_eq : ∀ j', ptVirtualGap (D.reindexDMU e) v u j' = ptVirtualGap D v u (e j') :=
    fun j' ↦ by
      obtain ⟨hin, hout⟩ := pv_reindexDMU_eq D e v u j'
      rw [ptVirtualGap_def, ptVirtualGap_def, hin, hout]
  have hPFeas : IsPTPrimalFeasible (D.reindexDMU e) o' τ v u := isPTPrimalFeasible_iff.mpr
    ⟨fun j' ↦ by rw [hgap_eq]; exact hP.feasible.gap_nonneg (e j'),
     fun i ↦ by rw [DecisionMatrix.reindexDMU_input_apply, ho]; exact hP.feasible.input_ge i,
     fun r ↦ by rw [DecisionMatrix.reindexDMU_output_apply, ho]; exact hP.feasible.output_ge r⟩
  have hDFeas := isPTDualFeasible_reindexDMU_of_support e ho hD.feasible hsupp
  have hgap_o : ptVirtualGap (D.reindexDMU e) v u o' = ptVirtualGap D v u o := by
    rw [hgap_eq, ho]
  have hEq : tapObj τ Q P = ptVirtualGap (D.reindexDMU e) v u o' := by
    rw [hgap_o, pt_strong_duality_eq hP hD]
  obtain ⟨hin_o, hout_o⟩ := pv_reindexDMU_eq D e v u o'
  refine ⟨pt_primalOptimal_of_eq hPFeas hDFeas hEq, pt_dualOptimal_of_eq hDFeas hPFeas hEq,
    hgap_o, by rw [ptEfficiency_def, ptEfficiency_def, hin_o, hout_o, ho], ?_⟩
  rw [firstSICScalar_def, firstSICScalar_def]
  simpa only [one_mul, Function.comp_apply] using
    sum_comp_embedding_of_support e hsupp (fun _ ↦ 1)

/-- Eliminating PT-inefficient DMUs (retaining DMU `o` and all PT-efficient DMUs in `Set.range e`)
preserves PT primal and dual optimality, optimal virtual gap, PT efficiency, and first SIC scalar
at any goal price `0 < τ`. -/
theorem pt_reindexDMU_optimal_of_isPTEfficient [Nonempty I] {D : DecisionMatrix I R J}
    (e : J' ↪ J) {o' : J'} {o : J} (ho : e o' = o) {τ : ℝ} (hτ : 0 < τ)
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (heff : ∀ j, IsPTEfficient D j → j ∈ Set.range e) :
    IsPTPrimalOptimal (D.reindexDMU e) o' τ v u ∧
      IsPTDualOptimal (D.reindexDMU e) o' τ (π ∘ e) Q P ∧
      ptVirtualGap (D.reindexDMU e) v u o' = ptVirtualGap D v u o ∧
      ptEfficiency (D.reindexDMU e) v u o' = ptEfficiency D v u o ∧
      firstSICScalar (π ∘ e) = firstSICScalar π :=
  pt_reindexDMU_optimal_of_support e ho hP hD fun j hne ↦
    heff j (by by_contra hnot; exact hne (pi_eq_zero_of_not_isPTEfficient hτ hP hD hnot))

/-- Restricting `D` along `e : J' ↪ J` preserves TSc primal and dual optimality, optimal TSc
objective, and TSc efficiency whenever `e o' = o` and all active peers with `π j ≠ 0` lie in
`Set.range e`. -/
theorem tsc_reindexDMU_optimal_of_support {D : DecisionMatrix I R J} (e : J' ↪ J) {o' : J'}
    {o : J} (ho : e o' = o) {κ τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P)
    (hsupp : ∀ j, π j ≠ 0 → j ∈ Set.range e) :
    IsTScPrimalOptimal (D.reindexDMU e) o' κ τ v u w ∧
      IsTScDualOptimal (D.reindexDMU e) o' κ τ (π ∘ e) Q P ∧
      tscObj (D.reindexDMU e) o' κ v u w = tscObj D o κ v u w ∧
      ∀ γ ω, tscEfficiency (D.reindexDMU e) v u γ ω o' = tscEfficiency D v u γ ω o := by
  have hPFeas : IsTScPrimalFeasible (D.reindexDMU e) o' τ v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j' ↦ by
      obtain ⟨hin, hout⟩ := pv_reindexDMU_eq D e v u j'
      rw [tscVirtualGap_def, hin, hout, ← tscVirtualGap_def]
      exact hP.feasible.gap_nonneg (e j'),
     fun i ↦ by rw [DecisionMatrix.reindexDMU_input_apply, ho]; exact hP.feasible.input_ge i,
     fun r ↦ by rw [DecisionMatrix.reindexDMU_output_apply, ho]; exact hP.feasible.output_ge r⟩
  have hsum : (∑ j' : J', (π ∘ e) j') = κ := by
    have hs := sum_comp_embedding_of_support e hsupp (fun _ ↦ 1)
    simp only [one_mul] at hs
    exact hs.trans hD.feasible.sum_pi_eq
  have hDFeas : IsTScDualFeasible (D.reindexDMU e) o' κ (π ∘ e) Q P := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_reindexDMU_of_support e ho hD.feasible.ptFeasible hsupp, hsum⟩
  obtain ⟨hin_o, hout_o⟩ := pv_reindexDMU_eq D e v u o'
  have hObj : tscObj (D.reindexDMU e) o' κ v u w = tscObj D o κ v u w := by
    rw [tscObj_def, tscObj_def, hin_o, hout_o, ho]
  have hEq : tscObj (D.reindexDMU e) o' κ v u w = tapObj τ Q P :=
    hObj.trans (tsc_strong_duality_eq hP hD)
  refine ⟨tsc_primalOptimal_of_eq hPFeas hDFeas hEq, tsc_dualOptimal_of_eq hPFeas hDFeas hEq,
    hObj, fun γ ω ↦ ?_⟩
  rw [tscEfficiency_def, tscEfficiency_def, avOutput_def, avOutput_def, avInput_def, avInput_def,
    hin_o, hout_o, ho]

end ReindexInvariance

/-! ### 3. PT Efficiency as a Lower Bound for Radial CRS/CCR DEA Efficiency -/

section RadialCRSLowerBound

/-- Envelopment feasibility `(θ, lam)` for the input-oriented radial CRS (CCR) DEA program at DMU
`o`: `∑ j, D.input i j * lam j ≤ θ * D.input i o`, `D.output r o ≤ ∑ j, D.output r j * lam j`, and
`0 ≤ lam j`. -/
def IsCRSRadialFeasible {I R J : Type*} [Fintype J] (D : DecisionMatrix I R J) (o : J)
    (θ : ℝ) (lam : J → ℝ) : Prop :=
  (∀ i, ∑ j, D.input i j * lam j ≤ θ * D.input i o) ∧
    (∀ r, D.output r o ≤ ∑ j, D.output r j * lam j) ∧
    ∀ j, 0 ≤ lam j

section RadialAPI
variable {I R J : Type*} [Fintype J] {D : DecisionMatrix I R J} {o : J} {θ : ℝ} {lam : J → ℝ}

theorem isCRSRadialFeasible_def :
    IsCRSRadialFeasible D o θ lam =
      ((∀ i, ∑ j, D.input i j * lam j ≤ θ * D.input i o) ∧
        (∀ r, D.output r o ≤ ∑ j, D.output r j * lam j) ∧
        ∀ j, 0 ≤ lam j) := rfl

@[simp, grind =] theorem isCRSRadialFeasible_iff :
    IsCRSRadialFeasible D o θ lam ↔
      (∀ i, ∑ j, D.input i j * lam j ≤ θ * D.input i o) ∧
        (∀ r, D.output r o ≤ ∑ j, D.output r j * lam j) ∧
        ∀ j, 0 ≤ lam j := .rfl

end RadialAPI

/-- Every PT primal feasible multiplier pair `(v, u)` at goal price `0 < τ` yields a pure technical
efficiency score `ptEfficiency D v u o` bounded above by every radial CRS/CCR feasible contraction
factor `θ`. -/
theorem ptEfficiency_le_crsRadial {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [Nonempty I]
    {D : DecisionMatrix I R J} {o : J} {τ θ : ℝ} {v : I → ℝ} {u : R → ℝ} {lam : J → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalFeasible D o τ v u) (hR : IsCRSRadialFeasible D o θ lam) :
    ptEfficiency D v u o ≤ θ := by
  obtain ⟨hin, hout, hlam⟩ := isCRSRadialFeasible_iff.mp hR
  obtain ⟨hv, hu⟩ := pt_price_pos hτ hP
  have hpvIn_pos : 0 < pvInput D v o := pvInput_pos_of_ptPrimalFeasible hτ hP
  have h1 : pvOutput D u o ≤ ∑ j, pvOutput D u j * lam j := by
    calc pvOutput D u o ≤ ∑ r, u r * ∑ j, D.output r j * lam j := by
          rw [pvOutput_def]
          exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hout r) (hu r).le
      _ = ∑ j, pvOutput D u j * lam j := by
          simp_rw [pvOutput_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have h2 : (∑ j, pvOutput D u j * lam j) ≤ ∑ j, pvInput D v j * lam j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by have hg := hP.gap_nonneg j; rw [ptVirtualGap_def] at hg; linarith) (hlam j)
  have h3 : (∑ j, pvInput D v j * lam j) ≤ θ * pvInput D v o := by
    calc (∑ j, pvInput D v j * lam j) = ∑ i, v i * ∑ j, D.input i j * lam j := by
          simp_rw [pvInput_def, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ ≤ ∑ i, v i * (θ * D.input i o) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hin i) (hv i).le
      _ = θ * pvInput D v o := by
          rw [pvInput_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ptEfficiency_def, div_le_iff₀ hpvIn_pos]
  linarith

end RadialCRSLowerBound

/-! ### 4. Worked Numerical Example on `table1DecisionMatrix` (`\label{sec:5}`, Tables 2 & 3) -/

section WorkedExampleTable1

private lemma not_isPTEfficient_of_dual_pos {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsPTDualFeasible D o π Q P) (hpos : 0 < tapObj 1 Q P) :
    ¬ IsPTEfficient D o := fun hEff ↦ hpos.ne' (hEff π Q P hD)

private lemma quad_root_neg_eq_zero {a b c s : ℝ} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    a * ((-b - s) / (2 * a)) ^ 2 + b * ((-b - s) / (2 * a)) + c = 0 := by
  set x := (-b - s) / (2 * a)
  have hx : 2 * a * x = -b - s := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha)
  have h4 : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by
    calc 4 * a * (a * x ^ 2 + b * x + c)
        = (2 * a * x) ^ 2 + 2 * b * (2 * a * x) + 4 * a * c := by ring
      _ = (-b - s) ^ 2 + 2 * b * (-b - s) + 4 * a * c := by rw [hx]
      _ = s ^ 2 - (b ^ 2 - 4 * a * c) := by ring
      _ = 0 := by rw [hs, sub_self]
  exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) ha)

private lemma sum_erase_mul_eq_sum {J : Type*} [Fintype J] [DecidableEq J] {o : J}
    {π : J → ℝ} (ho : π o = 0) (f : J → ℝ) :
    (∑ j ∈ Finset.univ.erase o, f j * π j) = ∑ j, f j * π j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), ho, mul_zero, zero_add]

private lemma tapInputShare_fin2 {Q P : Fin 2 → ℝ} (h : (Q 0 + Q 1) + (P 0 + P 1) ≠ 0) :
    tapInputShare Q P = (Q 0 + Q 1) / ((Q 0 + Q 1) + (P 0 + P 1)) := by
  rw [tapInputShare_def]
  simp only [Fin.sum_univ_two, h, ↓reduceIte]

private lemma table1_ptDualFeasible_BD {o : Fin 6} (πB πD : ℝ) (Q P : Fin 2 → ℝ)
    (hπB : 0 ≤ πB) (hπD : 0 ≤ πD) (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r)
    (hin0 : 1 * πB + 19 / 10 * πD + Q 0 * table1Input 0 o = table1Input 0 o)
    (hin1 : 29 * πB + 281 * πD + Q 1 * table1Input 1 o = table1Input 1 o)
    (hout0 : -(567 * πB + 2446 * πD) + P 0 * table1Output 0 o = -table1Output 0 o)
    (hout1 : -(89 * πB + 97 * πD) + P 1 * table1Output 1 o = -table1Output 1 o) :
    IsPTDualFeasible table1DecisionMatrix o ![0, 0, πB, πD, 0, 0] Q P := by
  refine isPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_,
    fun j ↦ by fin_cases j <;> simp [hπB, hπD], hQ, hP⟩
  · fin_cases i
    · simpa [Fin.sum_univ_six, table1DecisionMatrix_input] using hin0
    · simpa [Fin.sum_univ_six, table1DecisionMatrix_input] using hin1
  · fin_cases r
    · simpa [Fin.sum_univ_six, table1DecisionMatrix_output] using hout0
    · simpa [Fin.sum_univ_six, table1DecisionMatrix_output] using hout1

/-- Complete PT-efficiency classification of all six DMUs in `table1DecisionMatrix`: precisely
`dmuB` and `dmuD` are PT-efficient. -/
theorem isPTEfficient_table1_iff (j : Fin 6) :
    IsPTEfficient table1DecisionMatrix j ↔ j = dmuB ∨ j = dmuD := by
  constructor
  · intro hj
    fin_cases j
    · exfalso; refine not_isPTEfficient_of_dual_pos (table1_ptDualFeasible_BD (o := 0)
        (19452 / 13687) (1288 / 13687) ![0, 1058579 / 1984615] ![0, 1185501 / 670663]
        (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ hj
      simp [tapObj_def, Fin.sum_univ_two]; norm_num
    · exfalso; refine not_isPTEfficient_of_dual_pos (table1_ptDualFeasible_BD (o := 1)
        (31045 / 13687) (229 / 13687) ![0, 338893 / 821220] ![0, 1457579 / 1327639]
        (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ hj
      simp [tapObj_def, Fin.sum_univ_two]; norm_num
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; refine not_isPTEfficient_of_dual_pos (table1_ptDualFeasible_BD (o := 4)
        (9942 / 13687) (7734 / 13687) ![0, 480089 / 1710875] ![0, 284959 / 260053]
        (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ hj
      simp [tapObj_def, Fin.sum_univ_two]; norm_num
    · exfalso; refine not_isPTEfficient_of_dual_pos (table1_ptDualFeasible_BD (o := 5)
        (5 / 2) 0 ![0, 11 / 40] ![167 / 400, 61 / 28]
        (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ hj
      simp [tapObj_def, Fin.sum_univ_two]; norm_num
  · rintro (rfl | rfl)
    · rw [isPTEfficient_iff_exists_zero_virtualGap]
      refine ⟨![1, 1 / 29], ![1 / 567, 1 / 89], isPTPrimalFeasible_iff.mpr ⟨fun k ↦ ?_,
        fun i ↦ by fin_cases i <;> simp [dmuB_def],
        fun r ↦ by fin_cases r <;> simp [dmuB_def]⟩, ?_⟩
      · fin_cases k <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
          table1DecisionMatrix_input, table1DecisionMatrix_output] <;> norm_num
      · simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuB_def]
    · rw [isPTEfficient_iff_exists_zero_virtualGap]
      refine ⟨![2, 1 / 281], ![19 / 12230, 1 / 97], isPTPrimalFeasible_iff.mpr ⟨fun k ↦ ?_,
        fun i ↦ by fin_cases i <;> simp [dmuD_def]; norm_num,
        fun r ↦ by fin_cases r <;> simp [dmuD_def]; norm_num⟩, ?_⟩
      · fin_cases k <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
          table1DecisionMatrix_input, table1DecisionMatrix_output] <;> norm_num
      · simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuD_def]; norm_num

/-- Exact Step-I (`τ = 1`) and Step-II PT primal and dual optimality for `dmuK` on
`table1DecisionMatrix`, with Step-I virtual gap `223768016 / 97246135`, first SIC scalar
`20740 / 13687`, PT efficiency `320230631 / 543998647`, Step-II pure virtual input `1`, and
Step-II virtual gap `223768016 / 543998647`. -/
theorem dmuK_pt_optimal :
    let v : Fin 2 → ℝ := ![55844064 / 19449227, 1 / 145]
    let u : Fin 2 → ℝ := ![30748 / 13892305, 1 / 49]
    let π : Fin 6 → ℝ := ![0, 0, 19452 / 13687, 1288 / 13687, 0, 0]
    let Q : Fin 2 → ℝ := ![0, 1058579 / 1984615]
    let P : Fin 2 → ℝ := ![0, 1185501 / 670663]
    let vII := ptStepIIV table1DecisionMatrix v dmuK
    let uII := ptStepIIU table1DecisionMatrix v u dmuK
    IsPTPrimalOptimal table1DecisionMatrix dmuK 1 v u ∧
      IsPTDualOptimal table1DecisionMatrix dmuK 1 π Q P ∧
      ptVirtualGap table1DecisionMatrix v u dmuK = 223768016 / 97246135 ∧
      firstSICScalar π = 20740 / 13687 ∧
      ptEfficiency table1DecisionMatrix v u dmuK = 320230631 / 543998647 ∧
      IsPTPrimalOptimal table1DecisionMatrix dmuK
        (ptStepIIGoalPrice table1DecisionMatrix v dmuK) vII uII ∧
      pvInput table1DecisionMatrix vII dmuK = 1 ∧
      ptVirtualGap table1DecisionMatrix vII uII dmuK = 223768016 / 543998647 := by
  intro v u π Q P vII uII
  have hP : IsPTPrimalFeasible table1DecisionMatrix dmuK 1 v u := isPTPrimalFeasible_iff.mpr
    ⟨fun j ↦ by
      fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, v, u] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuK_def, v]; norm_num,
     fun r ↦ by fin_cases r <;> simp [dmuK_def, u]; norm_num⟩
  have hD : IsPTDualFeasible table1DecisionMatrix dmuK π Q P := by
    rw [dmuK_def]
    exact table1_ptDualFeasible_BD (19452 / 13687) (1288 / 13687) Q P
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> simp [Q]; norm_num)
      (fun r ↦ by fin_cases r <;> simp [P]; norm_num)
      (by simp [Q]; norm_num) (by simp [Q]; norm_num)
      (by simp [P]; norm_num) (by simp [P]; norm_num)
  have hGap : ptVirtualGap table1DecisionMatrix v u dmuK = 223768016 / 97246135 := by
    simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuK_def, v, u]; norm_num
  have hTap : tapObj 1 Q P = 223768016 / 97246135 := by
    simp [tapObj_def, Fin.sum_univ_two, Q, P]; norm_num
  have hPopt := pt_primalOptimal_of_eq hP hD (hTap.trans hGap.symm)
  have hDopt := pt_dualOptimal_of_eq hD hP (hTap.trans hGap.symm)
  obtain ⟨-, hOptII, hpvII, -, -, -, -⟩ := pt_stepII_primalOptimal hPopt
  refine ⟨hPopt, hDopt, hGap, ?_, ?_, hOptII, hpvII, ?_⟩
  · simp [firstSICScalar_def, Fin.sum_univ_six, π]; norm_num
  · simp [ptEfficiency_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuK_def, v, u]; norm_num
  · dsimp only [vII, uII]
    rw [ptVirtualGap_ptStepII, ptGoalScale_def, hGap]
    simp [pvInput_def, Fin.sum_univ_two, dmuK_def, v]; norm_num

/-- Parametric Step-I TSc optimality for `dmuK` on `table1DecisionMatrix` across the entire
feasible interval `κ ∈ [83783 / 162695, 20740 / 13687]`, strict efficiency and RTvS ordering across
`κ₁`, `718 / 1000`, and `κ₂`, and existence of `κ₃ ∈ [718 / 1000, 719 / 1000]` matching the optimal
PT efficiency `320230631 / 543998647`. -/
theorem dmuK_tsc_interval_optimal :
    let v : Fin 2 → ℝ := ![5 / 8, 1 / 145]
    let u : Fin 2 → ℝ := ![242953 / 213604720, 1 / 49]
    let w : ℝ := 349506377 / 213604720
    let π : ℝ → Fin 6 → ℝ := fun κ ↦
      ![0, 0, (2446 * κ - 1036) / 1879, (1036 - 567 * κ) / 1879, 0, 0]
    let Q : ℝ → Fin 2 → ℝ := fun κ ↦
      ![(20740 - 13687 * κ) / 30064, (11383 + 88393 * κ) / 272455]
    let P : ℝ → Fin 2 → ℝ := fun κ ↦
      ![0, (162695 * κ - 83783) / 92071]
    let γ : ℝ → ℝ := fun κ ↦ tapInputShare (Q κ) (P κ)
    let eff : ℝ → ℝ := fun κ ↦ tscEfficiency table1DecisionMatrix v u (γ κ) (κ * w) dmuK
    let rtvs : ℝ → ℝ := fun κ ↦ tscRTvS table1DecisionMatrix dmuK v u (Q κ) (P κ) (γ κ) (κ * w)
    let κ₂ : ℝ := 83783 / 162695
    let κ₁ : ℝ := 20740 / 13687
    (∀ κ ∈ Set.Icc κ₂ κ₁,
      IsTScPrimalOptimal table1DecisionMatrix dmuK κ 1 v u w ∧
        IsTScDualOptimal table1DecisionMatrix dmuK κ 1 (π κ) (Q κ) (P κ) ∧
        0 < avInput table1DecisionMatrix v (γ κ) (κ * w) dmuK) ∧
      eff κ₁ < eff (718 / 1000) ∧ eff (718 / 1000) < eff κ₂ ∧
      rtvs κ₂ < rtvs (718 / 1000) ∧ rtvs (718 / 1000) < rtvs κ₁ ∧
      ∃ κ₃ ∈ Set.Icc (718 / 1000) (719 / 1000), eff κ₃ = 320230631 / 543998647 := by
  intro v u w π Q P γ eff rtvs κ₂ κ₁
  have hPFeas : IsTScPrimalFeasible table1DecisionMatrix dmuK 1 v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by
      fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, v, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuK_def, v],
     fun r ↦ by fin_cases r <;> simp [dmuK_def, u]; norm_num⟩
  have hpvIn : pvInput table1DecisionMatrix v dmuK = 2 := by
    simp [pvInput_def, Fin.sum_univ_two, dmuK_def, v]; norm_num
  have hpvOut : pvOutput table1DecisionMatrix u dmuK = 16618001 / 7628740 := by
    simp [pvOutput_def, Fin.sum_univ_two, dmuK_def, u]; norm_num
  have hMain : ∀ κ ∈ Set.Icc κ₂ κ₁,
      IsTScPrimalOptimal table1DecisionMatrix dmuK κ 1 v u w ∧
        IsTScDualOptimal table1DecisionMatrix dmuK κ 1 (π κ) (Q κ) (P κ) ∧
        0 < tapObj 1 (Q κ) (P κ) ∧
        0 < avInput table1DecisionMatrix v (γ κ) (κ * w) dmuK ∧
        0 < avOutput table1DecisionMatrix u (γ κ) (κ * w) dmuK ∧
        eff κ = (tapObj 1 (Q κ) (P κ) * (16618001 / 7628740) - (Q κ 0 + Q κ 1) * (κ * w)) /
          (tapObj 1 (Q κ) (P κ) * 2 + P κ 1 * (κ * w)) := by
    rintro κ ⟨hlo, hhi⟩
    dsimp only [κ₂, κ₁] at hlo hhi
    have hQnn : ∀ i, 0 ≤ Q κ i := fun i ↦ by fin_cases i <;> simp [Q] <;> linarith
    have hPnn : ∀ r, 0 ≤ P κ r := fun r ↦ by fin_cases r; exacts [le_rfl, by simp [P]; linarith]
    have hPTD : IsPTDualFeasible table1DecisionMatrix dmuK (π κ) (Q κ) (P κ) := by
      rw [dmuK_def]
      exact table1_ptDualFeasible_BD ((2446 * κ - 1036) / 1879) ((1036 - 567 * κ) / 1879)
        (Q κ) (P κ) (by linarith) (by linarith) hQnn hPnn
        (by simp [Q]; ring) (by simp [Q]; ring) (by simp [P]; ring) (by simp [P]; ring)
    have hTSD : IsTScDualFeasible table1DecisionMatrix dmuK κ (π κ) (Q κ) (P κ) :=
      isTScDualFeasible_iff.mpr ⟨hPTD, by simp [Fin.sum_univ_six, π]; ring⟩
    have hEq : tscObj table1DecisionMatrix dmuK κ v u w = tapObj 1 (Q κ) (P κ) := by
      rw [tscObj_def, hpvIn, hpvOut, tapObj_one]
      simp [Fin.sum_univ_two, Q, P, w]; ring
    have hTapPos : 0 < tapObj 1 (Q κ) (P κ) := by
      rw [← hEq, tscObj_def, hpvIn, hpvOut]; dsimp only [w]; linarith
    have hP0 : P κ 0 = 0 := rfl
    have hγQ := tapInputShare_mul_tapObj 1 hQnn hPnn
    have hγP := one_sub_tapInputShare_mul_tapObj 1 hQnn hPnn
    simp only [Fin.sum_univ_two, mul_one, hP0, zero_add] at hγQ hγP
    have hMulIn : tapObj 1 (Q κ) (P κ) * avInput table1DecisionMatrix v (γ κ) (κ * w) dmuK =
        tapObj 1 (Q κ) (P κ) * 2 + P κ 1 * (κ * w) := by
      rw [avInput_def, hpvIn]; dsimp only [γ]; linear_combination (κ * w) * hγP
    have hMulOut : tapObj 1 (Q κ) (P κ) * avOutput table1DecisionMatrix u (γ κ) (κ * w) dmuK =
        tapObj 1 (Q κ) (P κ) * (16618001 / 7628740) - (Q κ 0 + Q κ 1) * (κ * w) := by
      rw [avOutput_def, hpvOut]; dsimp only [γ]; linear_combination -(κ * w) * hγQ
    have hAvInPos : 0 < avInput table1DecisionMatrix v (γ κ) (κ * w) dmuK := by
      have hRhs : 0 < tapObj 1 (Q κ) (P κ) * 2 + P κ 1 * (κ * w) := by
        have hkw : 0 ≤ κ * w := by dsimp only [w]; nlinarith
        nlinarith [hPnn 1]
      exact pos_of_mul_pos_right (hMulIn.symm ▸ hRhs) hTapPos.le
    have hAvOutPos : 0 < avOutput table1DecisionMatrix u (γ κ) (κ * w) dmuK := by
      have hOutRhs : 0 < tapObj 1 (Q κ) (P κ) * (16618001 / 7628740) -
          (Q κ 0 + Q κ 1) * (κ * w) := by
        rw [tapObj_one]
        simp only [Fin.sum_univ_two, Q, P, w, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (κ - 1)]
      exact pos_of_mul_pos_right (hMulOut.symm ▸ hOutRhs) hTapPos.le
    have hEffEq : eff κ = (tapObj 1 (Q κ) (P κ) * (16618001 / 7628740) -
        (Q κ 0 + Q κ 1) * (κ * w)) / (tapObj 1 (Q κ) (P κ) * 2 + P κ 1 * (κ * w)) := by
      dsimp only [eff]
      rw [tscEfficiency_def, ← mul_div_mul_left _ _ hTapPos.ne', hMulOut, hMulIn]
    exact ⟨tsc_primalOptimal_of_eq hPFeas hTSD hEq, tsc_dualOptimal_of_eq hPFeas hTSD hEq,
      hTapPos, hAvInPos, hAvOutPos, hEffEq⟩
  have hEval : ∀ κ ∈ Set.Icc κ₂ κ₁,
      eff κ = ((16618001 / 7628740) * (-38094588 + 349506377 * κ) -
          (156281972 - 27946023 * κ) * (κ * (349506377 / 213604720))) /
        (2 * (-38094588 + 349506377 * κ) +
          (-194376560 + 377452400 * κ) * (κ * (349506377 / 213604720))) := by
    intro κ hκ
    rw [(hMain κ hκ).2.2.2.2.2, tapObj_one]
    simp only [Fin.sum_univ_two, Q, P, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hDen : (213604720 : ℝ) ≠ 0 := by norm_num
    rw [← mul_div_mul_left _ _ hDen]
    congr 1 <;> ring
  have hk2_mem : κ₂ ∈ Set.Icc κ₂ κ₁ := ⟨le_rfl, by dsimp only [κ₂, κ₁]; norm_num⟩
  have hk718_mem : (718 / 1000 : ℝ) ∈ Set.Icc κ₂ κ₁ := by
    simp only [Set.mem_Icc, κ₂, κ₁]; norm_num
  have hk1_mem : κ₁ ∈ Set.Icc κ₂ κ₁ := ⟨by dsimp only [κ₂, κ₁]; norm_num, le_rfl⟩
  have heff_k1_lt : eff κ₁ < eff (718 / 1000) := by
    rw [hEval κ₁ hk1_mem, hEval (718 / 1000) hk718_mem]; dsimp only [κ₁]; norm_num
  have heff_718_lt : eff (718 / 1000) < eff κ₂ := by
    rw [hEval (718 / 1000) hk718_mem, hEval κ₂ hk2_mem]; dsimp only [κ₂]; norm_num
  have hrtvs_eq : ∀ κ ∈ Set.Icc κ₂ κ₁, rtvs κ = (eff κ)⁻¹ := by
    intro κ hκ
    obtain ⟨hPo, hDo, -, _, hOutPos, -⟩ := hMain κ hκ
    exact tscRTvS_eq_inv_tscEfficiency zero_lt_one
      (tapInputShare_nonneg hDo.feasible.ptFeasible.q_nonneg hDo.feasible.ptFeasible.p_nonneg)
      (tapInputShare_le_one hDo.feasible.ptFeasible.q_nonneg hDo.feasible.ptFeasible.p_nonneg)
      hPo hDo hOutPos.ne'
  have hrtvs_k2_lt : rtvs κ₂ < rtvs (718 / 1000) := by
    rw [hrtvs_eq κ₂ hk2_mem, hrtvs_eq (718 / 1000) hk718_mem]
    have hpos718 : 0 < eff (718 / 1000) := by rw [hEval (718 / 1000) hk718_mem]; norm_num
    exact inv_strictAnti₀ hpos718 heff_718_lt
  have hrtvs_718_lt : rtvs (718 / 1000) < rtvs κ₁ := by
    rw [hrtvs_eq (718 / 1000) hk718_mem, hrtvs_eq κ₁ hk1_mem]
    have hpos1 : 0 < eff κ₁ := by rw [hEval κ₁ hk1_mem]; dsimp only [κ₁]; norm_num
    exact inv_strictAnti₀ hpos1 heff_k1_lt
  refine ⟨fun κ hκ ↦ ⟨(hMain κ hκ).1, (hMain κ hκ).2.1, (hMain κ hκ).2.2.2.1⟩,
    heff_k1_lt, heff_718_lt, hrtvs_k2_lt, hrtvs_718_lt, ?_⟩
  let b2 : ℝ := -15095603074776217
  let b1 : ℝ := 13363908611030136
  let b0 : ℝ := -1811179910734992
  let disc : ℝ := b1 ^ 2 - 4 * b2 * b0
  let κ₃ : ℝ := (-b1 - Real.sqrt disc) / (2 * b2)
  have hdisc_nn : 0 ≤ disc := by dsimp only [disc, b1, b2, b0]; norm_num
  have hsqrt_lo : 2078344351087127903 / 250 ≤ Real.sqrt disc := by
    refine Real.le_sqrt_of_sq_le ?_
    dsimp only [disc, b1, b2, b0]; norm_num
  have hsqrt_hi : Real.sqrt disc ≤ 4171784305249032023 / 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp only [disc, b1, b2, b0]; norm_num
  have hk3_718 : (718 / 1000 : ℝ) ≤ κ₃ := by
    dsimp only [κ₃]
    rw [le_div_iff_of_neg (by dsimp only [b2]; norm_num)]
    dsimp only [b1, b2]; linarith
  have hk3_719 : κ₃ ≤ 719 / 1000 := by
    dsimp only [κ₃]
    rw [div_le_iff_of_neg (by dsimp only [b2]; norm_num)]
    dsimp only [b1, b2]; linarith
  have hk3_mem : κ₃ ∈ Set.Icc κ₂ κ₁ :=
    ⟨(by dsimp only [κ₂]; norm_num : κ₂ ≤ 718 / 1000).trans hk3_718,
      hk3_719.trans (by dsimp only [κ₁]; norm_num)⟩
  have hquad0 : b2 * κ₃ ^ 2 + b1 * κ₃ + b0 = 0 :=
    quad_root_neg_eq_zero (by dsimp only [b2]; norm_num) (Real.sq_sqrt hdisc_nn)
  refine ⟨κ₃, ⟨hk3_718, hk3_719⟩, ?_⟩
  obtain ⟨-, -, hTapPos3, -, -, hEff3⟩ := hMain κ₃ hk3_mem
  rw [hEff3]
  have hDenPos : 0 < tapObj 1 (Q κ₃) (P κ₃) * 2 + P κ₃ 1 * (κ₃ * w) := by
    have hP3nn : 0 ≤ P κ₃ 1 := by simp [P]; linarith [hk3_718]
    have hkw3 : 0 ≤ κ₃ * w := by dsimp only [w]; linarith [hk3_718]
    nlinarith
  rw [div_eq_iff hDenPos.ne']
  have hPoly : 543998647 * (tapObj 1 (Q κ₃) (P κ₃) * (16618001 / 7628740) -
        (Q κ₃ 0 + Q κ₃ 1) * (κ₃ * w)) -
      320230631 * (tapObj 1 (Q κ₃) (P κ₃) * 2 + P κ₃ 1 * (κ₃ * w)) =
      (2446544639 / 213604720 ^ 2) * (b2 * κ₃ ^ 2 + b1 * κ₃ + b0) := by
    rw [tapObj_one]
    simp only [Fin.sum_univ_two, Q, P, w, b2, b1, b0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad0, mul_zero] at hPoly
  linarith

/-- Exact Step-I `sPT` optimality and parametric `sTSc` optimality across
`κ ∈ [29 / 120, 567 / 1327]` for `dmuB` on `table1DecisionMatrix`, together with exact
super-efficiency scores at `sPT`, `sTS1`, midpoint `sTSz`, and `sTS2`. -/
theorem dmuB_superEfficiency_optimal :
    let vSPT : Fin 2 → ℝ := ![0, 86551 / 3027780]
    let u : Fin 2 → ℝ := ![1 / 567, 1 / 89]
    let vSTSc : Fin 2 → ℝ := ![0, 1 / 29]
    let w : ℝ := 1035602 / 1463427
    let π : ℝ → Fin 6 → ℝ := fun κ ↦ ![0, κ, 0, 0, 0, 0]
    let Q : ℝ → Fin 2 → ℝ := fun κ ↦ ![0, (120 * κ - 29) / 29]
    let P : ℝ → Fin 2 → ℝ := fun κ ↦ ![(567 - 1327 * κ) / 567, (89 - 97 * κ) / 89]
    let γ : ℝ → ℝ := fun κ ↦ tapInputShare (Q κ) (P κ)
    let eff : ℝ → ℝ := fun κ ↦ stscEfficiency table1DecisionMatrix vSTSc u (γ κ) (κ * w) dmuB
    let κ₁ : ℝ := 29 / 120
    let κ₂ : ℝ := 567 / 1327
    let κz : ℝ := (κ₁ + κ₂) / 2
    IsSPTPrimalOptimal table1DecisionMatrix dmuB 1 vSPT u ∧
      IsSPTDualOptimal table1DecisionMatrix dmuB 1 (π κ₁) (Q κ₁) (P κ₁) ∧
      ptEfficiency table1DecisionMatrix vSPT u dmuB = 6055560 / 2509979 ∧
      (∀ κ ∈ Set.Icc κ₁ κ₂,
        IsSTScPrimalOptimal table1DecisionMatrix dmuB κ 1 vSTSc u w ∧
          IsSTScDualOptimal table1DecisionMatrix dmuB κ 1 (π κ) (Q κ) (P κ)) ∧
      eff κ₁ = 6055560 / 2509979 ∧
      eff κz = 139255321419327563000460 / 56199636960586774052051 ∧
      eff κ₂ = 33279145334632 / 13382291107711 := by
  intro vSPT u vSTSc w π Q P γ eff κ₁ κ₂ κz
  have hSPTPrimal : IsSPTPrimalFeasible table1DecisionMatrix dmuB 1 vSPT u :=
    isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      rw [dmuB_def] at hj
      fin_cases j <;> simp_all [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, vSPT, u] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuB_def, vSPT]; norm_num,
     fun r ↦ by fin_cases r <;> simp [dmuB_def, u],
     fun i ↦ by fin_cases i <;> simp [vSPT]; norm_num⟩
  have hSTScPrimal : IsSTScPrimalFeasible table1DecisionMatrix dmuB 1 vSTSc u w :=
    isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      rw [dmuB_def] at hj
      fin_cases j <;> simp_all [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, vSTSc, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuB_def, vSTSc],
     fun r ↦ by fin_cases r <;> simp [dmuB_def, u],
     fun i ↦ by fin_cases i <;> simp [vSTSc]⟩
  have hDual : ∀ κ ∈ Set.Icc κ₁ κ₂,
      IsSTScDualFeasible table1DecisionMatrix dmuB κ (π κ) (Q κ) (P κ) := by
    rintro κ ⟨hlo, hhi⟩
    dsimp only [κ₁, κ₂] at hlo hhi
    have hπo : π κ dmuB = 0 := rfl
    refine isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_,
      hπo, fun j ↦ by fin_cases j <;> simp [π]; linarith,
      fun i ↦ by fin_cases i; exacts [le_rfl, by simp [Q]; linarith],
      fun r ↦ by fin_cases r <;> simp [P] <;> linarith⟩, ?_⟩
    · rw [sum_erase_mul_eq_sum hπo]
      fin_cases i <;> simp [Fin.sum_univ_six, dmuB_def, π, Q]; linarith
    · rw [sum_erase_mul_eq_sum hπo]
      fin_cases r <;> simp [Fin.sum_univ_six, dmuB_def, π, P]
    · simpa [Fin.sum_univ_six, π] using sum_erase_mul_eq_sum hπo (fun _ ↦ 1)
  have hD1 : IsSPTDualFeasible table1DecisionMatrix dmuB (π κ₁) (Q κ₁) (P κ₁) :=
    (hDual κ₁ ⟨le_rfl, by dsimp only [κ₁, κ₂]; norm_num⟩).sptFeasible
  have hSPTVal : sptVirtualGap table1DecisionMatrix vSPT u dmuB = tapObj 1 (Q κ₁) (P κ₁) := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
      dmuB_def, vSPT, u, Q, P, κ₁]; norm_num
  have hSTScOpt : ∀ κ ∈ Set.Icc κ₁ κ₂,
      IsSTScPrimalOptimal table1DecisionMatrix dmuB κ 1 vSTSc u w ∧
        IsSTScDualOptimal table1DecisionMatrix dmuB κ 1 (π κ) (Q κ) (P κ) := fun κ hκ ↦ by
    have hEq : stscObj table1DecisionMatrix dmuB κ vSTSc u w = tapObj 1 (Q κ) (P κ) := by
      simp [stscObj_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
        dmuB_def, vSTSc, u, w, Q, P]; ring
    exact ⟨stsc_primalOptimal_of_eq (hDual κ hκ) hSTScPrimal hEq,
      stsc_dualOptimal_of_eq (hDual κ hκ) hSTScPrimal hEq.symm⟩
  refine ⟨spt_primalOptimal_of_eq hD1 hSPTPrimal hSPTVal,
    spt_dualOptimal_of_eq hD1 hSPTPrimal hSPTVal.symm, ?_, hSTScOpt, ?_, ?_, ?_⟩
  · simp [ptEfficiency_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuB_def, vSPT, u]
    norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κ₁]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuB_def, vSTSc, u, Q, P, w, κ₁]; norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κz, κ₁, κ₂]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuB_def, vSTSc, u, Q, P, w, κz, κ₁, κ₂]
    norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κ₂]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuB_def, vSTSc, u, Q, P, w, κ₂]; norm_num

/-- Exact Step-I `sPT` optimality and parametric `sTSc` optimality across
`κ ∈ [173 / 129, 30429 / 20597]` for `dmuD` on `table1DecisionMatrix`, together with exact
super-efficiency scores at `sPT`, `sTS1`, midpoint `sTSz`, and `sTS2`. -/
theorem dmuD_superEfficiency_optimal :
    let vSPT : Fin 2 → ℝ := ![212245 / 420712, 0]
    let uSPT : Fin 2 → ℝ := ![1 / 2446, 1289 / 420712]
    let vSTSc : Fin 2 → ℝ := ![10 / 19, 0]
    let uSTSc : Fin 2 → ℝ := ![1 / 2446, 3745 / 1487168]
    let w : ℝ := 104679 / 1487168
    let π : ℝ → Fin 6 → ℝ := fun κ ↦
      ![0, 0, (97 - 57 * κ) / 32, 0, (89 * κ - 97) / 32, 0]
    let Q : ℝ → Fin 2 → ℝ := fun κ ↦ ![(129 * κ - 173) / 76, 0]
    let P : ℝ → Fin 2 → ℝ := fun κ ↦ ![(197291 - 127347 * κ) / 78272, 0]
    let γ : ℝ → ℝ := fun κ ↦ tapInputShare (Q κ) (P κ)
    let eff : ℝ → ℝ := fun κ ↦
      stscEfficiency table1DecisionMatrix vSTSc uSTSc (γ κ) (κ * w) dmuD
    let κ₁ : ℝ := 173 / 129
    let κ₂ : ℝ := 30429 / 20597
    let κz : ℝ := (κ₁ + κ₂) / 2
    IsSPTPrimalOptimal table1DecisionMatrix dmuD 1 vSPT uSPT ∧
      IsSPTDualOptimal table1DecisionMatrix dmuD 1 (π κ₁) (Q κ₁) (P κ₁) ∧
      ptEfficiency table1DecisionMatrix vSPT uSPT dmuD = 1091490 / 806531 ∧
      (∀ κ ∈ Set.Icc κ₁ κ₂,
        IsSTScPrimalOptimal table1DecisionMatrix dmuD κ 1 vSTSc uSTSc w ∧
          IsSTScDualOptimal table1DecisionMatrix dmuD κ 1 (π κ) (Q κ) (P κ)) ∧
      eff κ₁ = 79568619 / 57911735 ∧
      eff κz = 205868308828724111703 / 150527354596818209125 ∧
      eff κ₂ = 1915800625982478999 / 1407789845870770615 := by
  intro vSPT uSPT vSTSc uSTSc w π Q P γ eff κ₁ κ₂ κz
  have hSPTPrimal : IsSPTPrimalFeasible table1DecisionMatrix dmuD 1 vSPT uSPT :=
    isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      rw [dmuD_def] at hj
      fin_cases j <;> simp_all [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, vSPT, uSPT] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuD_def, vSPT]; norm_num,
     fun r ↦ by fin_cases r <;> simp [dmuD_def, uSPT]; norm_num,
     fun i ↦ by fin_cases i <;> simp [vSPT]; norm_num⟩
  have hSTScPrimal : IsSTScPrimalFeasible table1DecisionMatrix dmuD 1 vSTSc uSTSc w :=
    isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      rw [dmuD_def] at hj
      fin_cases j <;> simp_all [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        table1DecisionMatrix_input, table1DecisionMatrix_output, vSTSc, uSTSc, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [dmuD_def, vSTSc],
     fun r ↦ by fin_cases r <;> simp [dmuD_def, uSTSc]; norm_num,
     fun i ↦ by fin_cases i <;> simp [vSTSc]; norm_num⟩
  have hDual : ∀ κ ∈ Set.Icc κ₁ κ₂,
      IsSTScDualFeasible table1DecisionMatrix dmuD κ (π κ) (Q κ) (P κ) := by
    rintro κ ⟨hlo, hhi⟩
    dsimp only [κ₁, κ₂] at hlo hhi
    have hπo : π κ dmuD = 0 := rfl
    refine isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_,
      hπo, fun j ↦ by fin_cases j <;> simp [π] <;> linarith,
      fun i ↦ by fin_cases i; exacts [by simp [Q]; linarith, le_rfl],
      fun r ↦ by fin_cases r; exacts [by simp [P]; linarith, le_rfl]⟩, ?_⟩
    · rw [sum_erase_mul_eq_sum hπo]
      fin_cases i <;> simp [Fin.sum_univ_six, dmuD_def, π, Q] <;> linarith
    · rw [sum_erase_mul_eq_sum hπo]
      fin_cases r <;> simp [Fin.sum_univ_six, dmuD_def, π, P] <;> ring
    · have hs := sum_erase_mul_eq_sum hπo (fun _ ↦ 1)
      simp only [one_mul] at hs
      rw [hs]
      simp only [Fin.sum_univ_six, π, Matrix.cons_val]
      ring
  have hD1 : IsSPTDualFeasible table1DecisionMatrix dmuD (π κ₁) (Q κ₁) (P κ₁) :=
    (hDual κ₁ ⟨le_rfl, by dsimp only [κ₁, κ₂]; norm_num⟩).sptFeasible
  have hSPTVal : sptVirtualGap table1DecisionMatrix vSPT uSPT dmuD = tapObj 1 (Q κ₁) (P κ₁) := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
      dmuD_def, vSPT, uSPT, Q, P, κ₁]; norm_num
  have hSTScOpt : ∀ κ ∈ Set.Icc κ₁ κ₂,
      IsSTScPrimalOptimal table1DecisionMatrix dmuD κ 1 vSTSc uSTSc w ∧
        IsSTScDualOptimal table1DecisionMatrix dmuD κ 1 (π κ) (Q κ) (P κ) := fun κ hκ ↦ by
    have hEq : stscObj table1DecisionMatrix dmuD κ vSTSc uSTSc w = tapObj 1 (Q κ) (P κ) := by
      simp [stscObj_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
        dmuD_def, vSTSc, uSTSc, w, Q, P]; ring
    exact ⟨stsc_primalOptimal_of_eq (hDual κ hκ) hSTScPrimal hEq,
      stsc_dualOptimal_of_eq (hDual κ hκ) hSTScPrimal hEq.symm⟩
  refine ⟨spt_primalOptimal_of_eq hD1 hSPTPrimal hSPTVal,
    spt_dualOptimal_of_eq hD1 hSPTPrimal hSPTVal.symm, ?_, hSTScOpt, ?_, ?_, ?_⟩
  · simp [ptEfficiency_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuD_def, vSPT, uSPT]
    norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κ₁]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuD_def, vSTSc, uSTSc, Q, P, w, κ₁]
    norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κz, κ₁, κ₂]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuD_def, vSTSc, uSTSc, Q, P, w, κz, κ₁, κ₂]
    norm_num
  · dsimp only [eff, γ]
    rw [stscEfficiency_def, superAvOutput_def, superAvInput_def,
      tapInputShare_fin2 (by simp [Q, P, κ₂]; norm_num)]
    simp [pvOutput_def, pvInput_def, Fin.sum_univ_two, dmuD_def, vSTSc, uSTSc, Q, P, w, κ₂]
    norm_num

/-- Strict super-efficiency ranking `1 < E_D < E_B` between the two PT-efficient DMUs `dmuD` and
`dmuB` of `table1DecisionMatrix` across all four super-efficiency models (`sPT`, `sTS1`, midpoint
`sTSz`, and `sTS2`), certified by primal and dual optimal solutions over their entire feasible SIC
intervals `[29 / 120, 567 / 1327]` and `[173 / 129, 30429 / 20597]`. -/
theorem dmuB_dmuD_superEfficiency_ranking :
    ∃ (vBSPT vBSTSc vDSPT vDSTSc : Fin 2 → ℝ) (uB uDSPT uDSTSc : Fin 2 → ℝ) (wB wD : ℝ)
      (πB πD : ℝ → Fin 6 → ℝ) (QB PB QD PD : ℝ → Fin 2 → ℝ),
      let κB₁ : ℝ := 29 / 120
      let κB₂ : ℝ := 567 / 1327
      let κBz : ℝ := (κB₁ + κB₂) / 2
      let κD₁ : ℝ := 173 / 129
      let κD₂ : ℝ := 30429 / 20597
      let κDz : ℝ := (κD₁ + κD₂) / 2
      let effB : ℝ → ℝ := fun κ ↦ stscEfficiency table1DecisionMatrix vBSTSc uB
        (tapInputShare (QB κ) (PB κ)) (κ * wB) dmuB
      let effD : ℝ → ℝ := fun κ ↦ stscEfficiency table1DecisionMatrix vDSTSc uDSTSc
        (tapInputShare (QD κ) (PD κ)) (κ * wD) dmuD
      IsSPTPrimalOptimal table1DecisionMatrix dmuB 1 vBSPT uB ∧
        IsSPTDualOptimal table1DecisionMatrix dmuB 1 (πB κB₁) (QB κB₁) (PB κB₁) ∧
        IsSPTPrimalOptimal table1DecisionMatrix dmuD 1 vDSPT uDSPT ∧
        IsSPTDualOptimal table1DecisionMatrix dmuD 1 (πD κD₁) (QD κD₁) (PD κD₁) ∧
        (∀ κ ∈ Set.Icc κB₁ κB₂,
          IsSTScPrimalOptimal table1DecisionMatrix dmuB κ 1 vBSTSc uB wB ∧
            IsSTScDualOptimal table1DecisionMatrix dmuB κ 1 (πB κ) (QB κ) (PB κ)) ∧
        (∀ κ ∈ Set.Icc κD₁ κD₂,
          IsSTScPrimalOptimal table1DecisionMatrix dmuD κ 1 vDSTSc uDSTSc wD ∧
            IsSTScDualOptimal table1DecisionMatrix dmuD κ 1 (πD κ) (QD κ) (PD κ)) ∧
        (1 < ptEfficiency table1DecisionMatrix vDSPT uDSPT dmuD ∧
          ptEfficiency table1DecisionMatrix vDSPT uDSPT dmuD <
            ptEfficiency table1DecisionMatrix vBSPT uB dmuB) ∧
        (1 < effD κD₁ ∧ effD κD₁ < effB κB₁) ∧
        (1 < effD κDz ∧ effD κDz < effB κBz) ∧
        (1 < effD κD₂ ∧ effD κD₂ < effB κB₂) := by
  obtain ⟨hBSPT_P, hBSPT_D, hBeff0, hBSTSc, hBeff1, hBeffz, hBeff2⟩ :=
    dmuB_superEfficiency_optimal
  obtain ⟨hDSPT_P, hDSPT_D, hDeff0, hDSTSc, hDeff1, hDeffz, hDeff2⟩ :=
    dmuD_superEfficiency_optimal
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBSPT_P, hBSPT_D, hDSPT_P, hDSPT_D, hBSTSc, hDSTSc, ?_, ?_, ?_, ?_⟩
  · rw [hDeff0, hBeff0]; norm_num
  · rw [hDeff1, hBeff1]; norm_num
  · rw [hDeffz, hBeffz]; norm_num
  · rw [hDeff2, hBeff2]; norm_num

end WorkedExampleTable1

/-! ### 5. Standing-Assumption (`n ≥ 2(m + s)`) Super-Efficiency Errata Witnesses -/

section StandingSuperEfficiencyWitnesses

private noncomputable def standingSuperInput : Matrix (Fin 2) (Fin 6) ℝ :=
  fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
    | 1, 0 => 2 | 1, _ => 4

private noncomputable def standingSuperOutput : Matrix (Fin 1) (Fin 6) ℝ :=
  fun _ j ↦ match j with | 0 => 4 | 1 => 2 | _ => 1

private noncomputable def standingSuperMatrix : DecisionMatrix (Fin 2) (Fin 1) (Fin 6) where
  input := standingSuperInput
  output := standingSuperOutput
  input_pos i j := by fin_cases i <;> fin_cases j <;> simp [standingSuperInput]
  output_pos r j := by fin_cases r; fin_cases j <;> simp [standingSuperOutput]

private lemma standingSuperMatrix_isPTEfficient : IsPTEfficient standingSuperMatrix 0 := by
  rw [isPTEfficient_iff_exists_zero_virtualGap]
  refine ⟨![2, 1], ![1], isPTPrimalFeasible_iff.mpr ⟨fun j ↦ ?_,
    fun i ↦ by fin_cases i <;> simp [standingSuperMatrix, standingSuperInput],
    fun r ↦ by fin_cases r; simp [standingSuperMatrix, standingSuperOutput]⟩, ?_⟩
  · fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
      standingSuperMatrix, standingSuperInput, standingSuperOutput] <;> norm_num
  · simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
      standingSuperMatrix, standingSuperInput, standingSuperOutput]; norm_num

private lemma standingSuperMatrix_spt_optimal :
    IsSPTPrimalOptimal standingSuperMatrix 0 1 ![0, 1 / 8] ![1 / 4] ∧
      IsSPTDualOptimal standingSuperMatrix 0 1 ![0, 1 / 2, 0, 0, 0, 0] ![0, 0] ![3 / 4] ∧
      sptVirtualGap standingSuperMatrix ![0, 1 / 8] ![1 / 4] 2 < 0 := by
  have hP : IsSPTPrimalFeasible standingSuperMatrix 0 1 ![0, 1 / 8] ![1 / 4] :=
    isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      fin_cases j <;> simp_all [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        standingSuperMatrix, standingSuperInput, standingSuperOutput] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [standingSuperMatrix, standingSuperInput]; norm_num,
     fun r ↦ by fin_cases r; simp [standingSuperMatrix, standingSuperOutput],
     fun i ↦ by fin_cases i <;> simp⟩
  have hπ0 : (![0, 1 / 2, 0, 0, 0, 0] : Fin 6 → ℝ) 0 = 0 := rfl
  have hD : IsSPTDualFeasible standingSuperMatrix 0 ![0, 1 / 2, 0, 0, 0, 0] ![0, 0] ![3 / 4] :=
    isSPTDualFeasible_iff.mpr ⟨fun i ↦ by
      rw [sum_erase_mul_eq_sum hπ0]
      fin_cases i <;> simp [Fin.sum_univ_six, standingSuperMatrix, standingSuperInput] <;> norm_num,
     fun r ↦ by
      rw [sum_erase_mul_eq_sum hπ0]
      fin_cases r; simp [Fin.sum_univ_six, standingSuperMatrix, standingSuperOutput]; norm_num,
     hπ0, fun j ↦ by fin_cases j <;> simp,
     fun i ↦ by fin_cases i <;> simp,
     fun r ↦ by fin_cases r; simp; norm_num⟩
  have hEq : sptVirtualGap standingSuperMatrix ![0, 1 / 8] ![1 / 4] 0 =
      tapObj 1 (![0, 0] : Fin 2 → ℝ) (![3 / 4] : Fin 1 → ℝ) := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
      standingSuperMatrix, standingSuperInput, standingSuperOutput]; norm_num
  refine ⟨spt_primalOptimal_of_eq hD hP hEq, spt_dualOptimal_of_eq hD hP hEq.symm, ?_⟩
  simp [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
    standingSuperMatrix, standingSuperInput, standingSuperOutput]; norm_num

private lemma standingSuperMatrix_stsc_optimal :
    IsSTScPrimalOptimal standingSuperMatrix 0 (3 / 4) 1 ![0, 1 / 2] ![1 / 4] (3 / 2) ∧
      IsSTScDualOptimal standingSuperMatrix 0 (3 / 4) 1
        ![0, 3 / 4, 0, 0, 0, 0] ![0, 1 / 2] ![5 / 8] ∧
      stscVirtualGap standingSuperMatrix ![0, 1 / 2] ![1 / 4] (3 / 2) 2 < 0 := by
  have hP : IsSTScPrimalFeasible standingSuperMatrix 0 1 ![0, 1 / 2] ![1 / 4] (3 / 2) :=
    isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      fin_cases j <;> simp_all [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        standingSuperMatrix, standingSuperInput, standingSuperOutput] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [standingSuperMatrix, standingSuperInput],
     fun r ↦ by fin_cases r; simp [standingSuperMatrix, standingSuperOutput],
     fun i ↦ by fin_cases i <;> simp⟩
  have hπ0 : (![0, 3 / 4, 0, 0, 0, 0] : Fin 6 → ℝ) 0 = 0 := rfl
  have hD : IsSTScDualFeasible standingSuperMatrix 0 (3 / 4)
      ![0, 3 / 4, 0, 0, 0, 0] ![0, 1 / 2] ![5 / 8] :=
    isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr ⟨fun i ↦ by
      rw [sum_erase_mul_eq_sum hπ0]
      fin_cases i <;> simp [Fin.sum_univ_six, standingSuperMatrix, standingSuperInput] <;> norm_num,
     fun r ↦ by
      rw [sum_erase_mul_eq_sum hπ0]
      fin_cases r; simp [Fin.sum_univ_six, standingSuperMatrix, standingSuperOutput]; norm_num,
     hπ0, fun j ↦ by fin_cases j <;> simp; norm_num,
     fun i ↦ by fin_cases i <;> simp,
     fun r ↦ by fin_cases r; simp; norm_num⟩,
     by simp [Fin.sum_univ_six]⟩
  have hEq : stscObj standingSuperMatrix 0 (3 / 4) ![0, 1 / 2] ![1 / 4] (3 / 2) =
      tapObj 1 (![0, 1 / 2] : Fin 2 → ℝ) (![5 / 8] : Fin 1 → ℝ) := by
    simp [stscObj_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two,
      standingSuperMatrix, standingSuperInput, standingSuperOutput]; norm_num
  refine ⟨stsc_primalOptimal_of_eq hD hP hEq, stsc_dualOptimal_of_eq hD hP hEq.symm, ?_⟩
  simp [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
    standingSuperMatrix, standingSuperInput, standingSuperOutput]; norm_num

/-- On a `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` satisfying the standing dimension inequality
`n = 6 = 2(m + s)` and `IsPTEfficient D 0`, the Step-II normalized `sPT` primal optimal solution
violates `IsLiteralSPTPrimalFeasible`, while both `IsLiteralSPTPrimalFeasible D 0 1` and
`IsLiteralSTScPrimalFeasible D 0 1` are unbounded above. -/
theorem exists_standing_literal_superPrimal_unbounded :
    ∃ D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6),
      IsPTEfficient D 0 ∧
      (∃ v u, IsSPTPrimalOptimal D 0 1 v u ∧
        let t := sptGoalScale D u 0
        0 < t ∧ IsSPTPrimalOptimal D 0 t (t • v) (t • u) ∧
        pvOutput D (t • u) 0 = 1 ∧
        ¬ IsLiteralSPTPrimalFeasible D 0 t (t • v) (t • u)) ∧
      (∀ M : ℝ, ∃ v u, IsLiteralSPTPrimalFeasible D 0 1 v u ∧ M < sptVirtualGap D v u 0) ∧
      ∀ κ M : ℝ, ∃ v u w, IsLiteralSTScPrimalFeasible D 0 1 v u w ∧ M < stscObj D 0 κ v u w := by
  obtain ⟨hSPT_P, -, -⟩ := standingSuperMatrix_spt_optimal
  have hpvU : pvOutput standingSuperMatrix ![1 / 4] 0 = 1 := by
    simp [pvOutput_def, standingSuperMatrix, standingSuperOutput]
  have hpvU_pos : 0 < pvOutput standingSuperMatrix ![1 / 4] 0 := hpvU.symm ▸ zero_lt_one
  obtain ⟨hOptII, hpvII⟩ := spt_stepII_primalOptimal hSPT_P hpvU_pos
  have ht1 : sptGoalScale standingSuperMatrix ![1 / 4] 0 = 1 := by
    rw [sptGoalScale_def, hpvU, div_one]
  let vLit : Fin 2 → ℝ := ![1, 1 / 2]
  let uLit : Fin 1 → ℝ := ![1]
  have hLitGap : ∀ j ∈ Finset.univ.erase (0 : Fin 6),
      sptVirtualGap standingSuperMatrix vLit uLit j ≤ 0 := fun j hj ↦ by
    fin_cases j
    · exact absurd hj (by decide)
    all_goals
      simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        standingSuperMatrix, standingSuperInput, standingSuperOutput, vLit, uLit]
      norm_num
  have hLitIn : ∀ i, 1 ≤ standingSuperMatrix.input i 0 * vLit i := fun i ↦ by
    fin_cases i <;> simp [standingSuperMatrix, standingSuperInput, vLit]
  have hLitOut : ∀ r, 1 ≤ standingSuperMatrix.output r 0 * uLit r := fun r ↦ by
    fin_cases r; simp [standingSuperMatrix, standingSuperOutput, uLit]
  have hLitVnn : ∀ i, 0 ≤ vLit i := fun i ↦ by fin_cases i <;> simp [vLit]
  have hLitPos : 0 < sptVirtualGap standingSuperMatrix vLit uLit 0 := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
      standingSuperMatrix, standingSuperInput, standingSuperOutput, vLit, uLit]; norm_num
  have hNotLit : ¬ IsLiteralSPTPrimalFeasible standingSuperMatrix 0
      (sptGoalScale standingSuperMatrix ![1 / 4] 0)
      (sptGoalScale standingSuperMatrix ![1 / 4] 0 • (![0, 1 / 8] : Fin 2 → ℝ))
      (sptGoalScale standingSuperMatrix ![1 / 4] 0 • (![1 / 4] : Fin 1 → ℝ)) := fun hLit ↦ by
    have h0 := (isLiteralSPTPrimalFeasible_iff.mp hLit).2.1 0
    rw [ht1, one_smul] at h0
    simp [standingSuperMatrix, standingSuperInput] at h0
    linarith
  exact ⟨standingSuperMatrix, standingSuperMatrix_isPTEfficient,
    ⟨![0, 1 / 8], ![1 / 4], hSPT_P, ht1.symm ▸ zero_lt_one, hOptII, hpvII, hNotLit⟩,
    literal_sptPrimal_unbounded_of_pos_gap zero_le_one
      (isLiteralSPTPrimalFeasible_iff.mpr ⟨hLitGap, hLitIn, hLitOut, hLitVnn⟩) hLitPos,
    fun κ M ↦ literal_stscPrimal_unbounded_of_pos_obj zero_le_one
      (isLiteralSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
        rw [stscVirtualGap_def, ← sptVirtualGap_def, add_zero]; exact hLitGap j hj,
        hLitIn, hLitOut, hLitVnn⟩)
      (by simpa [stscObj_def, sptVirtualGap_def] using hLitPos) M⟩

/-- On a `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` satisfying `n = 6 = 2(m + s)` and
`IsPTEfficient D 0`, optimal repaired `sPT` and `sTSc` primal–dual pairs exist where a peer `j ≠ 0`
has strictly negative virtual gaps `sptVirtualGap D vSPT u j < 0` and
`stscVirtualGap D vSTSc u w j < 0`. -/
theorem exists_standing_superPrimal_neg_peer_gap :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (κ : ℝ)
      (vSPT vSTSc : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : ℝ)
      (πSPT πSTSc : Fin 6 → ℝ) (QSPT QSTSc : Fin 2 → ℝ) (PSPT PSTSc : Fin 1 → ℝ) (j : Fin 6),
      IsPTEfficient D 0 ∧ 0 < κ ∧ j ≠ 0 ∧
      IsSPTPrimalOptimal D 0 1 vSPT u ∧ IsSPTDualOptimal D 0 1 πSPT QSPT PSPT ∧
      IsSTScPrimalOptimal D 0 κ 1 vSTSc u w ∧ IsSTScDualOptimal D 0 κ 1 πSTSc QSTSc PSTSc ∧
      sptVirtualGap D vSPT u j < 0 ∧ stscVirtualGap D vSTSc u w j < 0 := by
  obtain ⟨hSPT_P, hSPT_D, hNegSPT⟩ := standingSuperMatrix_spt_optimal
  obtain ⟨hSTSc_P, hSTSc_D, hNegSTSc⟩ := standingSuperMatrix_stsc_optimal
  exact ⟨standingSuperMatrix, 3 / 4, ![0, 1 / 8], ![0, 1 / 2], ![1 / 4], 3 / 2,
    ![0, 1 / 2, 0, 0, 0, 0], ![0, 3 / 4, 0, 0, 0, 0], ![0, 0], ![0, 1 / 2], ![3 / 4], ![5 / 8],
    2, standingSuperMatrix_isPTEfficient, by norm_num, by decide,
    hSPT_P, hSPT_D, hSTSc_P, hSTSc_D, hNegSPT, hNegSTSc⟩

/-- On a `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` satisfying `n = 6 = 2(m + s)` and
`IsPTEfficient D 0`, optimal `sPT` and `sTSc` (`κ > 0`) dual solutions satisfy strict input slack
`peerSumInput D π 0 < sptBenchmarkInput D 0 Q 0`. -/
theorem exists_standing_super_benchmark_ne_peerSum :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (κ : ℝ)
      (πSPT πSTSc : Fin 6 → ℝ) (QSPT QSTSc : Fin 2 → ℝ) (PSPT PSTSc : Fin 1 → ℝ),
      IsPTEfficient D 0 ∧ 0 < κ ∧
      IsSPTDualOptimal D 0 1 πSPT QSPT PSPT ∧
      IsSTScDualOptimal D 0 κ 1 πSTSc QSTSc PSTSc ∧
      peerSumInput D πSPT 0 < sptBenchmarkInput D 0 QSPT 0 ∧
      peerSumInput D πSTSc 0 < sptBenchmarkInput D 0 QSTSc 0 := by
  obtain ⟨-, hSPT_D, -⟩ := standingSuperMatrix_spt_optimal
  obtain ⟨-, hSTSc_D, -⟩ := standingSuperMatrix_stsc_optimal
  refine ⟨standingSuperMatrix, 3 / 4, ![0, 1 / 2, 0, 0, 0, 0], ![0, 3 / 4, 0, 0, 0, 0],
    ![0, 0], ![0, 1 / 2], ![3 / 4], ![5 / 8],
    standingSuperMatrix_isPTEfficient, by norm_num, hSPT_D, hSTSc_D, ?_, ?_⟩
  · simp [peerSumInput_def, sptBenchmarkInput_def, Fin.sum_univ_six,
      standingSuperMatrix, standingSuperInput]; norm_num
  · simp [peerSumInput_def, sptBenchmarkInput_def, Fin.sum_univ_six,
      standingSuperMatrix, standingSuperInput]; norm_num

end StandingSuperEfficiencyWitnesses

end Papers.arxiv_2406_06090.VirtualGapAnalysis
