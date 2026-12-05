module

/-
Source paper attribution (adapted work):
  Title: Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices
  Authors: Yuka Hashimoto, Tomoharu Iwata
  Source: https://arxiv.org/abs/2410.02199 (arXiv:2410.02199v1)
  Copyright: Copyright (c) 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
  Disclaimer: Provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode)
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs. No
    endorsement by the original authors is implied. See Papers/arxiv-2410.02199/README.md.
-/

public import Papers.arxiv_2410_02199.Defs
public import Papers.arxiv_2410_02199.FlowOperators
public import Papers.arxiv_2410_02199.ToeplitzFactorization

/-!
# Universal Approximation, Time-Series Suffix Universality, and Convergence Rate

This module establishes the universal approximation theorems and Fourier truncation convergence
rates for the deep Koopman-layered model of Hashimoto–Iwata (`arXiv:2410.02199v1`), strictly inside
`namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».exact_representation_on_VN`, `thm_universality`: exact realization on
  `V_N` (`N ⊂ ℤ^d \ {0}`) and `L_0^2(𝕋^d)` universality (`thm:universality`).
- `Papers.«arxiv-2410.02199».cor_universality_sequence`, `cor_universality_time_series`,
  `cor_universality_time_series_literal_j0_eq_one`, `deepKoopmanModel_drop_one_of_length_one`,
  `cor_universality_time_series_witness`: simultaneous suffix universality for target sequences and
  composed flows under both `J_0 = 0` (`cor_universality_time_series`) and the literal `J_0 = 1`
  indexing (`cor_universality_time_series_literal_j0_eq_one`) (`cor:universality_time_series`).
- `Papers.«arxiv-2410.02199».rmk_constant_shift_universality`: universality on `L^2(𝕋^d)` via a
  constant shift `c • q_0` (Remark 8).
- `Papers.«arxiv-2410.02199».cubeFreqSet`, `norm_sub_projVN_le`, `rmk_convergence_rate`,
  `deepKoopmanModel_convergence_rate`, `deepKoopmanModel_convergence_rate_witness`,
  `rmk_convergence_rate_counterexample`, `rmk_convergence_rate_l2_counterexample`: frequency cubes,
  projection optimality, uniform and `O(α^{K+1})` convergence rates (`rmk:convergence_rate`,
  `ap:convergence_rate`), and the signed-exponent counterexamples on both `ℤ^1` tails and
  `L2Torus 1`.

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 4 (L430–457) & Appendix A (L797–825): `thm_universality` (`thm:universality`),
  `cor_universality_sequence`, `cor_universality_time_series`,
  `cor_universality_time_series_literal_j0_eq_one` (`cor:universality_time_series`),
  `deepKoopmanModel_drop_one_of_length_one`, `rmk_constant_shift_universality`, and
  `exact_representation_on_VN`.
- Section 4 (L453–457) & Appendix D (L923–930): `cubeFreqSet`, `norm_sub_projVN_le`,
  `rmk_convergence_rate` (`rmk:convergence_rate`, `ap:convergence_rate`),
  `deepKoopmanModel_convergence_rate`, `rmk_convergence_rate_counterexample`, and
  `rmk_convergence_rate_l2_counterexample`.

## Formalization notes

1. `thm:universality` (L432) and `cor:universality_time_series` (L444, L799) print `N ⊂ ℤ \ {0}`
   for `N ⊂ ℤ^d \ {0}` (cf. L468 and L815–816).
2. `cor:universality_time_series` (L444, L799) writes `J_0 = 1`; because `0 < J_1 < ⋯ < J_{J̃}` is
   existentially quantified, the literal `J_0 = 1` existential statement holds by prepending
   `0 ∈ T(N, ℂ)` and shifting indices (`cor_universality_time_series_literal_j0_eq_one`, forcing
   `J_1 ≥ 2` and leaving `L_1` unused as shown in `deepKoopmanModel_drop_one_of_length_one`), while
   `cor_universality_time_series` sets `J_0 = 0` so all layers starting from `L_1` are active as in
   Algorithm 1 (L409–410) and Appendix G (L1000–1016).
3. `ap:convergence_rate` (L925–929) writes the signed exponent `α^{n_1 + ⋯ + n_d}` (`0 < α < 1`),
   which diverges on negative frequencies (`rmk_convergence_rate_counterexample`) and fails to
   bound the `L^2(𝕋^1)` projection error on `L2ZeroTorus 1`
   (`rmk_convergence_rate_l2_counterexample`); repaired via the multi-index `ℓ¹` norm `∑_k |n_k|`
   in `rmk_convergence_rate`. See `## Formalization Notes` in `Papers/arxiv-2410.02199/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_02199

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Topology
open Complex Filter MeasureTheory Set Submodule

/-! ### 1. Exact Realization on `V_N` and Fundamental `L_0^2(𝕋^d)` Universality -/

section FundamentalUniversality

private lemma VN_mono {d : ℕ} {N₁ N₂ : Finset (Fin d → ℤ)} (hsub : N₁ ⊆ N₂) :
    VN d N₁ ≤ VN d N₂ :=
  Submodule.span_le.mpr fun _ ⟨n, h⟩ ↦ h ▸ fourierModeLp_mem_VN (hsub n.2)

private lemma analysisMap_ne_zero_of_subset {d : ℕ} {N₁ N₂ : Finset (Fin d → ℤ)}
    (hsub : N₁ ⊆ N₂) {v : L2Torus d} (hv : analysisMap d N₁ v ≠ 0) :
    analysisMap d N₂ v ≠ 0 := fun h0 ↦ hv <| by
  ext n; simpa [analysisMap_apply_coord] using congrFun (congrArg WithLp.ofLp h0) ⟨n.1, hsub n.2⟩

private lemma exists_zeroFree_finset_approx {d : ℕ} {f : L2Torus d}
    (hf : f ∈ L2ZeroTorus d) (hf_ne : f ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Fin d → ℤ), (∀ n ∈ N, n ≠ 0) ∧
      projVN d N f ≠ 0 ∧ ‖f - projVN d N f‖ ≤ ε := by
  obtain ⟨N, hN, hlt⟩ :=
    synthesisMap_analysisMap_tendsto_zeroFree hf (min ε ‖f‖) (lt_min hε (norm_pos_iff.mpr hf_ne))
  refine ⟨N, hN, fun h0 ↦ ?_, (hlt.trans_le (min_le_left _ _)).le⟩
  have hlt_norm : ‖f - projVN d N f‖ < ‖f‖ := hlt.trans_le (min_le_right _ _)
  rw [h0, sub_zero] at hlt_norm; exact lt_irrefl _ hlt_norm

private lemma deepKoopmanCoeffs_ne_zero {d : ℕ} {N : Finset (Fin d → ℤ)}
    (L : List (Matrix N N ℂ)) {v : L2Torus d} (hv : analysisMap d N v ≠ 0) :
    deepKoopmanCoeffs N L v ≠ 0 := by
  obtain ⟨u, hu⟩ := (lem_lie_algebra N _).mpr ⟨L, rfl⟩
  intro h0
  have hmul : (u : Matrix N N ℂ) *ᵥ (analysisMap d N v).ofLp = 0 := hu ▸ congrArg WithLp.ofLp h0
  let uinv : Matrix N N ℂ := ↑(u⁻¹ : (Matrix N N ℂ)ˣ)
  have hv0 : (analysisMap d N v).ofLp = 0 := by
    rw [← Matrix.one_mulVec (analysisMap d N v).ofLp,
      show (1 : Matrix N N ℂ) = uinv * (u : Matrix N N ℂ) from (Units.inv_mul u).symm,
      ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact hv (WithLp.ofLp_injective 2 hv0)

/-- Exact finite-dimensional realization on `V_N`: for any zero-free finite frequency set
`N ⊂ ℤ^d \ {0}`, any observable `v ∈ L^2(𝕋^d)` with `Q_N^* v ≠ 0`, and any nonzero target
`h ∈ V_N`, there exists a nonempty list `L` of generators in `KoopmanGenSet d N` such that
`deepKoopmanModel N L v = h`. -/
theorem exact_representation_on_VN {d : ℕ} {N : Finset (Fin d → ℤ)}
    (hN : ∀ n ∈ N, n ≠ 0) {v h : L2Torus d}
    (hv : analysisMap d N v ≠ 0) (hh_mem : h ∈ VN d N) (hh_ne : h ≠ 0) :
    ∃ L : List (Matrix N N ℂ),
      0 < L.length ∧ (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧ deepKoopmanModel N L v = h := by
  have h_eq := synthesisMap_analysisMap_eq_on_VN N hh_mem
  have hu_ne : (analysisMap d N h).ofLp ≠ 0 := fun h0 ↦
    hh_ne (by rw [← h_eq, show analysisMap d N h = 0 from WithLp.ofLp_injective 2 h0, map_zero])
  obtain ⟨A, hA_unit, hAv⟩ := lem_transitive N (analysisMap d N h).ofLp (analysisMap d N v).ofLp
    hu_ne (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
  obtain ⟨L₀, rfl⟩ := (lem_lie_algebra N A).mp hA_unit
  refine ⟨(0 : Matrix N N ℂ) :: L₀, by simp, fun M _ ↦ lem_toeplitz_diagonal N hN M, ?_⟩
  rw [deepKoopmanModel_def, deepKoopmanCoeffs_def]
  simp only [List.map_cons, NormedSpace.exp_zero, List.prod_cons, one_mul, hAv, WithLp.toLp_ofLp]
  exact h_eq

/-- Universal approximation on `L_0^2(𝕋^d)`: for any nonzero observable `v ∈ L_0^2(𝕋^d)`, any
nonzero target `f ∈ L_0^2(𝕋^d)`, and any tolerance `ε > 0`, there exist a finite zero-free
frequency subset `N ⊂ ℤ^d \ {0}` and a nonempty generator list `L` in `KoopmanGenSet d N` such
that `‖f - deepKoopmanModel N L v‖ ≤ ε`. -/
theorem thm_universality {d : ℕ} {v f : L2Torus d}
    (hv : v ∈ L2ZeroTorus d) (hv_ne : v ≠ 0)
    (hf : f ∈ L2ZeroTorus d) (hf_ne : f ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ)),
      (∀ n ∈ N, n ≠ 0) ∧ 0 < L.length ∧ (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
        ‖f - deepKoopmanModel N L v‖ ≤ ε := by
  classical
  obtain ⟨Nv, hNv0, hNv_proj, _⟩ := exists_zeroFree_finset_approx hv hv_ne zero_lt_one
  obtain ⟨Nf, hNf0, hNf_proj, hNf_err⟩ := exists_zeroFree_finset_approx hf hf_ne hε
  let N : Finset (Fin d → ℤ) := Nv ∪ Nf
  have hN0 : ∀ n ∈ N, n ≠ 0 := fun n hn ↦ (Finset.mem_union.mp hn).elim (hNv0 n) (hNf0 n)
  have hvN : analysisMap d N v ≠ 0 := analysisMap_ne_zero_of_subset Finset.subset_union_left
    fun h0 ↦ hNv_proj (by rw [projVN_apply, h0, map_zero])
  have hg_mem : projVN d Nf f ∈ VN d N :=
    VN_mono Finset.subset_union_right (synthesisMap_mem_VN Nf _)
  obtain ⟨L, hL_len, hL_gen, hL_eq⟩ := exact_representation_on_VN hN0 hvN hg_mem hNf_proj
  exact ⟨N, L, hN0, hL_len, hL_gen, hL_eq ▸ hNf_err⟩

end FundamentalUniversality

/-! ### 2. Simultaneous Time-Series Suffix Universality and Constant-Shift Extension -/

section TimeSeriesAndConstantShift

private lemma exact_representation_sequence_on_VN {d : ℕ} {N : Finset (Fin d → ℤ)}
    (hN : ∀ n ∈ N, n ≠ 0) {v : L2Torus d} (hv : analysisMap d N v ≠ 0) :
    ∀ (m : ℕ) (G : Fin m → L2Torus d),
      (∀ j, G j ∈ VN d N) → (∀ j, G j ≠ 0) →
      ∃ (J : Fin (m + 1) → ℕ) (L : List (Matrix N N ℂ)),
        J 0 = 0 ∧ StrictMono J ∧ J (Fin.last m) = L.length ∧
          (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
          ∀ j : Fin m, deepKoopmanModel N (L.drop (J j.castSucc)) v = G j
  | 0, _, _, _ =>
    ⟨fun _ ↦ 0, [], rfl, fun _ _ hab ↦ absurd hab (by omega), rfl, by simp, fun j ↦ j.elim0⟩
  | m + 1, G, hG_mem, hG_ne => by
    obtain ⟨J', L', _, hJ'_mono, hJ'_last, hL'_gen, hL'_eq⟩ :=
      exact_representation_sequence_on_VN hN hv m (fun i ↦ G i.succ)
        (fun i ↦ hG_mem i.succ) (fun i ↦ hG_ne i.succ)
    have hw : analysisMap d N (deepKoopmanModel N L' v) ≠ 0 := by
      rw [deepKoopmanModel_def, analysisMap_comp_synthesisMap]
      exact deepKoopmanCoeffs_ne_zero L' hv
    obtain ⟨B, hB_pos, hB_gen, hB_eq⟩ := exact_representation_on_VN hN hw (hG_mem 0) (hG_ne 0)
    let J : Fin (m + 2) → ℕ := Fin.cases 0 (fun t : Fin (m + 1) ↦ B.length + J' t)
    refine ⟨J, B ++ L', rfl, ?_, ?_,
      fun M hM ↦ (List.mem_append.mp hM).elim (hB_gen M) (hL'_gen M), fun j ↦ ?_⟩
    · intro a b; refine Fin.cases ?_ (fun s ↦ ?_) a <;> refine Fin.cases ?_ (fun t ↦ ?_) b
      · exact fun h ↦ absurd h (lt_irrefl _)
      · exact fun _ ↦ by change 0 < B.length + J' t; omega
      · exact fun h ↦ absurd h (Nat.not_lt_zero _)
      · intro hst; have hlt := hJ'_mono (Fin.succ_lt_succ_iff.mp hst)
        change B.length + J' s < B.length + J' t; omega
    · change B.length + J' (Fin.last m) = (B ++ L').length; rw [hJ'_last, List.length_append]
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · change deepKoopmanModel N ((B ++ L').drop 0) v = G 0
        rwa [List.drop_zero, deepKoopmanModel_append]
      · change deepKoopmanModel N ((B ++ L').drop (B.length + J' i.castSucc)) v = G i.succ
        rw [← List.drop_drop, List.drop_left]; exact hL'_eq i

/-- Simultaneous suffix universality for finite target sequences in `L_0^2(𝕋^d)`: given a nonzero
observable `v ∈ L_0^2(𝕋^d)`, nonzero targets `target : Fin Jtilde → L_0^2(𝕋^d)`, and `ε > 0`,
there exist a zero-free finite frequency set `N ⊂ ℤ^d \ {0}`, strictly increasing layer cutoffs
`0 = J_0 < J_1 < ⋯ < J_{Jtilde}`, and generators `L` in `KoopmanGenSet d N` of total length
`J_{Jtilde}` such that every suffix `L.drop (J j.castSucc)` approximates `target j` within `ε`. -/
theorem cor_universality_sequence {d Jtilde : ℕ} {v : L2Torus d}
    (hv : v ∈ L2ZeroTorus d) (hv_ne : v ≠ 0) (target : Fin Jtilde → L2Torus d)
    (ht_mem : ∀ j, target j ∈ L2ZeroTorus d) (ht_ne : ∀ j, target j ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Finset (Fin d → ℤ)) (J : Fin (Jtilde + 1) → ℕ) (L : List (Matrix N N ℂ)),
      (∀ n ∈ N, n ≠ 0) ∧ J 0 = 0 ∧ StrictMono J ∧ J (Fin.last Jtilde) = L.length ∧
        (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
        ∀ j : Fin Jtilde, ‖target j - deepKoopmanModel N (L.drop (J j.castSucc)) v‖ ≤ ε := by
  classical
  obtain ⟨Nv, hNv0, hNv_proj, _⟩ := exists_zeroFree_finset_approx hv hv_ne zero_lt_one
  have hex := fun j : Fin Jtilde ↦ exists_zeroFree_finset_approx (ht_mem j) (ht_ne j) hε
  let Nj : Fin Jtilde → Finset (Fin d → ℤ) := fun j ↦ Classical.choose (hex j)
  have hNj := fun j ↦ Classical.choose_spec (hex j)
  let N : Finset (Fin d → ℤ) := Nv ∪ Finset.univ.biUnion Nj
  have hN0 : ∀ n ∈ N, n ≠ 0 := fun n hn ↦ by
    rcases Finset.mem_union.mp hn with h | h
    · exact hNv0 n h
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h; exact (hNj j).1 n hj
  have hvN : analysisMap d N v ≠ 0 := analysisMap_ne_zero_of_subset Finset.subset_union_left
    fun h0 ↦ hNv_proj (by rw [projVN_apply, h0, map_zero])
  let G : Fin Jtilde → L2Torus d := fun j ↦ projVN d (Nj j) (target j)
  have hG_mem : ∀ j : Fin Jtilde, G j ∈ VN d N := fun j ↦
    VN_mono ((Finset.subset_biUnion_of_mem Nj (Finset.mem_univ j)).trans
      Finset.subset_union_right) (synthesisMap_mem_VN (Nj j) _)
  obtain ⟨J, L, hJ0, hJ_mono, hJ_last, hL_gen, hL_eq⟩ :=
    exact_representation_sequence_on_VN hN0 hvN Jtilde G hG_mem (fun j ↦ (hNj j).2.1)
  exact ⟨N, J, L, hN0, hJ0, hJ_mono, hJ_last, hL_gen, fun j ↦ (hL_eq j).symm ▸ (hNj j).2.2⟩

/-- Simultaneous suffix universality for nonautonomous flow compositions: for an observable
`v_fn : 𝕋^d → ℂ` defining a nonzero `v ∈ L_0^2(𝕋^d)` and a sequence of torus transformations
`g : Fin Jtilde → 𝕋^d → 𝕋^d` whose suffix compositions `v_fn ∘ g_{Jtilde - 1} ∘ ⋯ ∘ g_j` define
nonzero elements of `L_0^2(𝕋^d)`, a single generator list `L` in `KoopmanGenSet d N` with strictly
increasing cutoffs `0 = J_0 < J_1 < ⋯ < J_{Jtilde}` simultaneously approximates all suffix
observables within `ε`. -/
theorem cor_universality_time_series {d Jtilde : ℕ} {v_fn : Torus d → ℂ}
    (hv_lp : MemLp v_fn 2 (torusMeasure d))
    (hv : hv_lp.toLp v_fn ∈ L2ZeroTorus d) (hv_ne : hv_lp.toLp v_fn ≠ 0)
    (g : Fin Jtilde → Torus d → Torus d)
    (hg_lp : ∀ j : Fin Jtilde, MemLp (koopmanFlowModel
      (List.ofFn fun s : Fin (Jtilde - j.1) ↦ g ⟨j.1 + s.1, Nat.add_lt_of_lt_sub' s.2⟩) v_fn)
      2 (torusMeasure d))
    (hg_mem : ∀ j : Fin Jtilde, (hg_lp j).toLp _ ∈ L2ZeroTorus d)
    (hg_ne : ∀ j : Fin Jtilde, (hg_lp j).toLp _ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Finset (Fin d → ℤ)) (J : Fin (Jtilde + 1) → ℕ) (L : List (Matrix N N ℂ)),
      (∀ n ∈ N, n ≠ 0) ∧ J 0 = 0 ∧ StrictMono J ∧ J (Fin.last Jtilde) = L.length ∧
        (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧ ∀ j : Fin Jtilde,
          ‖(hg_lp j).toLp _ - deepKoopmanModel N (L.drop (J j.castSucc)) (hv_lp.toLp v_fn)‖ ≤ ε :=
  cor_universality_sequence hv hv_ne (fun j ↦ (hg_lp j).toLp _) hg_mem hg_ne hε

/-- Literal `J_0 = 1` existential version of Corollary 7 (`cor:universality_time_series`, L442–445,
L797–800): for `Jtilde ≥ 1`, prepending a dummy generator `0 ∈ KoopmanGenSet d N` at `L_1` and
shifting the existential block cutoffs to `J'_0 = 1 < J'_1 < ⋯ < J'_{Jtilde}` satisfies the printed
statement verbatim (with `J'_1 ≥ 2` and `L_1` unused). -/
theorem cor_universality_time_series_literal_j0_eq_one {d Jtilde : ℕ} (hJ : 0 < Jtilde)
    {v_fn : Torus d → ℂ} (hv_lp : MemLp v_fn 2 (torusMeasure d))
    (hv : hv_lp.toLp v_fn ∈ L2ZeroTorus d) (hv_ne : hv_lp.toLp v_fn ≠ 0)
    (g : Fin Jtilde → Torus d → Torus d)
    (hg_lp : ∀ j : Fin Jtilde, MemLp (koopmanFlowModel
      (List.ofFn fun s : Fin (Jtilde - j.1) ↦ g ⟨j.1 + s.1, Nat.add_lt_of_lt_sub' s.2⟩) v_fn)
      2 (torusMeasure d))
    (hg_mem : ∀ j : Fin Jtilde, (hg_lp j).toLp _ ∈ L2ZeroTorus d)
    (hg_ne : ∀ j : Fin Jtilde, (hg_lp j).toLp _ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Finset (Fin d → ℤ)) (J : Fin (Jtilde + 1) → ℕ) (L : List (Matrix N N ℂ)),
      (∀ n ∈ N, n ≠ 0) ∧ J 0 = 1 ∧ StrictMono J ∧ J (Fin.last Jtilde) = L.length ∧
        (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧ ∀ j : Fin Jtilde,
          ‖(hg_lp j).toLp _ -
            deepKoopmanModel N (L.drop (J j.castSucc)) (hv_lp.toLp v_fn)‖ ≤ ε := by
  obtain ⟨N, J₀, L₀, hN0, hJ₀0, hJ₀_mono, hJ₀_last, hL₀_gen, hL₀_err⟩ :=
    cor_universality_time_series hv_lp hv hv_ne g hg_lp hg_mem hg_ne hε
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  let J' : Fin (m + 2) → ℕ := Fin.cases 1 (fun t : Fin (m + 1) ↦ J₀ t.succ + 1)
  let L' : List (Matrix N N ℂ) := (0 : Matrix N N ℂ) :: L₀
  refine ⟨N, J', L', hN0, rfl, ?_, ?_, ?_, fun j ↦ ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun s ↦ ?_) a <;> refine Fin.cases ?_ (fun t ↦ ?_) b
    · exact fun h ↦ absurd h (lt_irrefl _)
    · intro _
      have hpos : 0 < J₀ t.succ := hJ₀0 ▸ hJ₀_mono (Fin.succ_pos t)
      change 1 < J₀ t.succ + 1
      omega
    · exact fun h ↦ absurd h (Nat.not_lt_zero _)
    · intro hst
      have hlt := hJ₀_mono (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hst))
      change J₀ s.succ + 1 < J₀ t.succ + 1
      omega
  · change J₀ (Fin.last (m + 1)) + 1 = L₀.length + 1
    rw [hJ₀_last]
  · intro M hM
    rcases List.mem_cons.mp hM with rfl | hM'
    · exact zero_mem_koopmanGenSet N
    · exact hL₀_gen M hM'
  · have hdrop : L'.drop (J' j.castSucc) = L₀.drop (J₀ j.castSucc) := by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · change ((0 : Matrix N N ℂ) :: L₀).drop 1 = L₀.drop (J₀ 0)
        rw [hJ₀0, List.drop_succ_cons, List.drop_zero]
      · change ((0 : Matrix N N ℂ) :: L₀).drop (J₀ (i.succ).castSucc + 1) =
          L₀.drop (J₀ (i.succ).castSucc)
        rw [List.drop_succ_cons]
    rw [hdrop]
    exact hL₀_err j

/-- Structural sharpness of the `J_0 = 1` vs `J_0 = 0` convention: under `J_0 = 1`, any single-layer
list `L` (`L.length = 1`, corresponding to `J = J̃ = 1` in Appendix G L1016) has `L.drop 1 = []`,
collapsing `deepKoopmanModel N (L.drop 1) v` to `projVN 1 N v`, which cannot approximate the
half-period shifted mode `-fourierModeLp ![1]` from `v = fourierModeLp ![1]` within `ε < 1`. -/
theorem deepKoopmanModel_drop_one_of_length_one :
    let k1 : Fin 1 → ℤ := ![1]
    let v : L2Torus 1 := fourierModeLp k1
    let g1 : Torus 1 → Torus 1 := fun x _ ↦ x 0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    let f : L2Torus 1 := -fourierModeLp k1
    v ∈ L2ZeroTorus 1 ∧ v ≠ 0 ∧ f ∈ L2ZeroTorus 1 ∧ f ≠ 0 ∧
      (∀ x : Torus 1, koopmanFlowModel [g1] (fourierMode k1) x = -fourierMode k1 x) ∧
      (∀ (N : Finset (Fin 1 → ℤ)) (L : List (Matrix N N ℂ)),
        L.length = 1 → 1 ≤ ‖f - deepKoopmanModel N (L.drop 1) v‖ ∧
          (k1 ∈ N → ‖f - deepKoopmanModel N (L.drop 1) v‖ = 2)) := by
  intro k1 v g1 f
  have hk1_ne : k1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k1] at this
  have hv_norm : ‖v‖ = 1 := (orthonormal_fourierModeLp (d := 1)).1 k1
  have hv_mem : v ∈ L2ZeroTorus 1 := fourierModeLp_mem_L2ZeroTorus hk1_ne
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  refine ⟨hv_mem, hv_ne, (L2ZeroTorus 1).neg_mem hv_mem, neg_ne_zero.mpr hv_ne, ?_, ?_⟩
  · intro x
    have hk1_single : k1 = Pi.single 0 1 := funext fun i ↦ by fin_cases i; rfl
    simp only [koopmanFlowModel_cons, koopmanFlowModel_nil, Function.comp_apply,
      fourierMode_apply, hk1_single, UnitAddTorus.mFourier_single, g1]
    refine QuotientAddGroup.induction_on (x 0) fun t : ℝ ↦ ?_
    change fourier 1 ((↑(t + 1 / 2) : AddCircle (1 : ℝ))) = -fourier 1 (↑t : AddCircle (1 : ℝ))
    rw [fourier_coe_apply, fourier_coe_apply, show (2 : ℂ) * ↑Real.pi * Complex.I * (1 : ℤ) *
        ↑(t + 1 / 2) / ↑(1 : ℝ) = (2 : ℂ) * ↑Real.pi * Complex.I * (1 : ℤ) * ↑t / ↑(1 : ℝ) +
        ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · intro N L hlen
    rw [List.drop_eq_nil_of_le (by omega), deepKoopmanModel_def, deepKoopmanCoeffs_nil,
      ← projVN_apply]
    by_cases hmem : k1 ∈ N
    · have hnorm2 : ‖f - projVN 1 N v‖ = 2 := by
        rw [projVN_apply, synthesisMap_analysisMap_eq_on_VN N (fourierModeLp_mem_VN hmem),
          show f - v = -(2 : ℂ) • v by dsimp [f]; module, norm_smul, norm_neg,
          Complex.norm_ofNat, hv_norm, mul_one]
      exact ⟨by linarith, fun _ ↦ hnorm2⟩
    · have hana0 : analysisMap 1 N v = 0 := by
        ext n; simp [analysisMap_apply_coord, v, inner_fourierModeLp,
          show n.1 ≠ k1 from fun h ↦ hmem (h ▸ n.2)]
      rw [projVN_apply, hana0, map_zero, sub_zero,
        show ‖f‖ = 1 by dsimp [f]; rw [norm_neg, hv_norm]]
      exact ⟨le_rfl, fun h ↦ absurd h hmem⟩

/-- Joint-hypothesis non-vacuity witness for `cor_universality_time_series` on `𝕋^1` with two
nonautonomous phase shifts (`Jtilde = 2`). -/
theorem cor_universality_time_series_witness :
    let k1 : Fin 1 → ℤ := ![1]
    let v_fn : Torus 1 → ℂ := fourierMode k1
    let g : Fin 2 → Torus 1 → Torus 1 := ![id, fun x _ ↦ x 0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))]
    ∃ (hv_lp : MemLp v_fn 2 (torusMeasure 1))
      (hg_lp : ∀ j : Fin 2, MemLp (koopmanFlowModel
        (List.ofFn fun s : Fin (2 - j.1) ↦ g ⟨j.1 + s.1, Nat.add_lt_of_lt_sub' s.2⟩) v_fn)
        2 (torusMeasure 1)),
      hv_lp.toLp v_fn ∈ L2ZeroTorus 1 ∧ hv_lp.toLp v_fn ≠ 0 ∧
      (∀ j : Fin 2, (hg_lp j).toLp _ ∈ L2ZeroTorus 1 ∧ (hg_lp j).toLp _ ≠ 0) ∧
      ∃ (N : Finset (Fin 1 → ℤ)) (J : Fin 3 → ℕ) (L : List (Matrix N N ℂ)),
        (∀ n ∈ N, n ≠ 0) ∧ J 0 = 0 ∧ StrictMono J ∧ J (Fin.last 2) = L.length ∧
          (∀ M ∈ L, M ∈ KoopmanGenSet 1 N) ∧ ∀ j : Fin 2,
            ‖(hg_lp j).toLp _ - deepKoopmanModel N (L.drop (J j.castSucc)) (hv_lp.toLp v_fn)‖ ≤
              (1 / 4 : ℝ) := by
  intro k1 v_fn g
  have hk1_ne : k1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k1] at this
  have hcoe_q : (fourierModeLp k1 : Torus 1 → ℂ) =ᵐ[torusMeasure 1] v_fn := by
    dsimp only [v_fn]
    rw [fourierModeLp_def, fourierMode_def]
    exact UnitAddTorus.coeFn_mFourierLp 2 k1
  have hv_lp : MemLp v_fn 2 (torusMeasure 1) := (Lp.memLp (fourierModeLp k1)).ae_eq hcoe_q
  have hv_eq : hv_lp.toLp v_fn = fourierModeLp k1 := by
    ext1
    exact hv_lp.coeFn_toLp.trans hcoe_q.symm
  have hv_mem : hv_lp.toLp v_fn ∈ L2ZeroTorus 1 := hv_eq ▸ fourierModeLp_mem_L2ZeroTorus hk1_ne
  have hv_ne : hv_lp.toLp v_fn ≠ 0 := fun h ↦ by
    have hn := (orthonormal_fourierModeLp (d := 1)).1 k1
    rw [← hv_eq, h, norm_zero] at hn
    norm_num at hn
  have hshift_eq : ∀ x : Torus 1,
      koopmanFlowModel [fun y : Torus 1 ↦ fun _ : Fin 1 ↦ y 0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))]
        v_fn x = -v_fn x :=
    deepKoopmanModel_drop_one_of_length_one.2.2.2.2.1
  have hg_fn_eq : ∀ j : Fin 2,
      koopmanFlowModel
        (List.ofFn fun s : Fin (2 - j.1) ↦ g ⟨j.1 + s.1, Nat.add_lt_of_lt_sub' s.2⟩) v_fn =
        fun x ↦ -v_fn x := fun j ↦ by
    fin_cases j
    · ext x
      change v_fn (g 1 (g 0 x)) = -v_fn x
      simpa [g] using hshift_eq x
    · ext x
      change v_fn (g 1 x) = -v_fn x
      simpa [g] using hshift_eq x
  have hg_lp : ∀ j : Fin 2, MemLp (koopmanFlowModel
      (List.ofFn fun s : Fin (2 - j.1) ↦ g ⟨j.1 + s.1, Nat.add_lt_of_lt_sub' s.2⟩) v_fn)
      2 (torusMeasure 1) := fun j ↦ by
    rw [hg_fn_eq j]
    exact hv_lp.neg
  have hg_toLp : ∀ j : Fin 2, (hg_lp j).toLp _ = -fourierModeLp k1 := fun j ↦ by
    ext1
    refine (hg_lp j).coeFn_toLp.trans ?_
    filter_upwards [hcoe_q, Lp.coeFn_neg (fourierModeLp k1)] with x hx1 hx2
    rw [hg_fn_eq j]
    dsimp only [Pi.neg_apply] at hx2 ⊢
    rw [hx2, hx1]
  have hg_mem : ∀ j : Fin 2, (hg_lp j).toLp _ ∈ L2ZeroTorus 1 := fun j ↦ by
    rw [hg_toLp j]
    exact (L2ZeroTorus 1).neg_mem (fourierModeLp_mem_L2ZeroTorus hk1_ne)
  have hg_ne : ∀ j : Fin 2, (hg_lp j).toLp _ ≠ 0 := fun j ↦ by
    rw [hg_toLp j, neg_ne_zero, ← hv_eq]
    exact hv_ne
  exact ⟨hv_lp, hg_lp, hv_mem, hv_ne, fun j ↦ ⟨hg_mem j, hg_ne j⟩,
    cor_universality_time_series hv_lp hv_mem hv_ne g hg_lp hg_mem hg_ne (by norm_num)⟩

/-- Constant-shift universality on the full Hilbert space `L^2(𝕋^d)`: for any nonzero observable
`v ∈ L_0^2(𝕋^d)`, any target `f ∈ L^2(𝕋^d)`, and any `ε > 0`, adding a scalar multiple `c • q_0`
of the constant mode approximates `f` within `ε`. -/
theorem rmk_constant_shift_universality {d : ℕ} {v : L2Torus d}
    (hv : v ∈ L2ZeroTorus d) (hv_ne : v ≠ 0) (f : L2Torus d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ)) (c : ℂ),
      (∀ n ∈ N, n ≠ 0) ∧ 0 < L.length ∧ (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
        ‖f - (deepKoopmanModel N L v + c • fourierModeLp 0)‖ ≤ ε := by
  let c₀ : ℂ := UnitAddTorus.mFourierBasis.repr f 0
  let f₀ : L2Torus d := f - c₀ • fourierModeLp 0
  have hf₀_mem : f₀ ∈ L2ZeroTorus d := by
    rw [mem_L2ZeroTorus_iff_zero_coeff_eq_zero]; dsimp [f₀, c₀]
    rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, fourierModeLp_eq_mFourierBasis, UnitAddTorus.mFourierBasis.repr_self,
      lp.single_apply, Pi.single_eq_same, mul_one, sub_self]
  have hshift : ∀ {N : Finset (Fin d → ℤ)} (L : List (Matrix N N ℂ)),
      f - (deepKoopmanModel N L v + c₀ • fourierModeLp 0) = f₀ - deepKoopmanModel N L v :=
    fun L ↦ by dsimp [f₀]; abel
  by_cases hf₀_ne : f₀ = 0
  · let δ : ℝ := ε / (2 * ‖v‖)
    have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two (norm_pos_iff.mpr hv_ne))
    let g : L2Torus d := (δ : ℂ) • v
    have hg_norm : ‖g‖ = ε / 2 := by
      rw [show g = (δ : ℂ) • v from rfl, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]; dsimp [δ]; field_simp
    obtain ⟨N, L, hN0, hL_len, hL_gen, herr⟩ := thm_universality hv hv_ne
      ((L2ZeroTorus d).smul_mem _ hv) (smul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hv_ne)
      (half_pos hε)
    refine ⟨N, L, c₀, hN0, hL_len, hL_gen, ?_⟩
    rw [hshift, hf₀_ne, zero_sub, norm_neg, show deepKoopmanModel N L v =
      g - (g - deepKoopmanModel N L v) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hg_norm.le herr).trans_eq (add_halves ε))
  · obtain ⟨N, L, hN0, hL_len, hL_gen, herr⟩ := thm_universality hv hv_ne hf₀_mem hf₀_ne hε
    exact ⟨N, L, c₀, hN0, hL_len, hL_gen, (hshift L).symm ▸ herr⟩

end TimeSeriesAndConstantShift

/-! ### 3. Multi-Index Truncation Cubes, Convergence Rate, and Signed-Exponent Counterexample -/

section ConvergenceRate

/-- Multi-index `ℓ^∞` frequency cube `[-K, K]^d ∩ ℤ^d` of side radius `K`. -/
@[expose] def cubeFreqSet (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Explicit product-interval representation of `cubeFreqSet`. -/
lemma cubeFreqSet_def (d K : ℕ) :
    cubeFreqSet d K = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ) := rfl

/-- Membership in `cubeFreqSet d K` is coordinatewise boundedness `|n_k| ≤ K`. -/
@[simp]
lemma mem_cubeFreqSet {d K : ℕ} {n : Fin d → ℤ} :
    n ∈ cubeFreqSet d K ↔ ∀ k : Fin d, (n k).natAbs ≤ K := by
  rw [cubeFreqSet_def, Fintype.mem_piFinset]
  exact forall_congr' fun k ↦ by rw [Finset.mem_Icc]; omega

private lemma repr_projVN_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (h : L2Torus d)
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierBasis.repr (projVN d N h) n =
      if n ∈ N then UnitAddTorus.mFourierBasis.repr h n else 0 := by
  classical
  rw [projVN_apply, synthesisMap_apply, map_sum, lp.coeFn_sum, Fintype.sum_apply]
  have hterm : ∀ m : N, (UnitAddTorus.mFourierBasis.repr
      (analysisMap d N h m • fourierModeLp m.1)) n =
        if n = m.1 then UnitAddTorus.mFourierBasis.repr h m.1 else 0 := fun m ↦ by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, analysisMap_eq_mFourierBasis_repr,
      fourierModeLp_eq_mFourierBasis, UnitAddTorus.mFourierBasis.repr_self, lp.single_apply,
      Pi.single_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hn : n ∈ N
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩
      (fun m _ hm ↦ by simp [Ne.symm (Subtype.ext_iff.ne.mp hm)]) (by simp)]; simp
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [show n ≠ m.1 from fun heq ↦ hn (heq ▸ m.2)]

private lemma norm_lp2_sq {d : ℕ} (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : Fin d → ℤ, ‖x n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma norm_sub_projVN_sq {d : ℕ} (N : Finset (Fin d → ℤ)) (h : L2Torus d) :
    ‖h - projVN d N h‖ ^ 2 =
      ∑' n : Fin d → ℤ, if n ∈ N then 0 else ‖UnitAddTorus.mFourierBasis.repr h n‖ ^ 2 := by
  classical
  rw [← UnitAddTorus.mFourierBasis.repr.norm_map (h - projVN d N h), norm_lp2_sq]
  refine tsum_congr fun n ↦ ?_
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_projVN_apply]; by_cases hn : n ∈ N <;> simp [hn]

/-- Orthogonal projection optimality on `V_N`: for any `h ∈ L^2(𝕋^d)` and any `g ∈ V_N`,
`‖h - projVN d N h‖ ≤ ‖h - g‖`. -/
theorem norm_sub_projVN_le {d : ℕ} (N : Finset (Fin d → ℤ)) (h : L2Torus d)
    {g : L2Torus d} (hg : g ∈ VN d N) : ‖h - projVN d N h‖ ≤ ‖h - g‖ := by
  classical
  have hg_proj : projVN d N g = g := synthesisMap_analysisMap_eq_on_VN N hg
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_projVN_sq, ← UnitAddTorus.mFourierBasis.repr.norm_map (h - g), norm_lp2_sq]
  have hsumm : Summable (fun n : Fin d → ℤ ↦
      ‖(UnitAddTorus.mFourierBasis.repr (h - g)) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (UnitAddTorus.mFourierBasis.repr (h - g))).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hle_term : ∀ n : Fin d → ℤ,
      (if n ∈ N then 0 else ‖UnitAddTorus.mFourierBasis.repr h n‖ ^ 2) ≤
        ‖(UnitAddTorus.mFourierBasis.repr (h - g)) n‖ ^ 2 := fun n ↦ by
    by_cases hn : n ∈ N
    · simp [hn]
    · simp [hn, map_sub, show UnitAddTorus.mFourierBasis.repr g n = 0 by
        rw [← hg_proj, repr_projVN_apply]; simp [hn]]
  exact (hsumm.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hle_term).tsum_le_tsum
    hle_term hsumm

private lemma hasSum_pow_natAbs_int_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    HasSum (fun z : ℤ ↦ if z.natAbs ≤ K then 0 else r ^ z.natAbs)
      (2 * r ^ (K + 1) / (1 - r)) := by
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  let fpos : ℕ → ℝ := fun m ↦ if m ≤ K then 0 else r ^ m
  have hfpos : HasSum fpos (r ^ (K + 1) * (1 - r)⁻¹) := by
    rw [← hasSum_nat_add_iff' (K + 1), Finset.sum_eq_zero fun i hi ↦ by
      simp only [fpos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), ↓reduceIte], sub_zero]
    exact (hgeom.mul_left (r ^ (K + 1))).congr_fun fun t ↦ by
      simp only [fpos, show ¬ (t + (K + 1) ≤ K) by omega, ↓reduceIte, pow_add, mul_comm]
  let fneg : ℕ → ℝ := fun m ↦ if m + 1 ≤ K then 0 else r ^ (m + 1)
  have hfneg : HasSum fneg (r ^ (K + 1) * (1 - r)⁻¹) := by
    rw [← hasSum_nat_add_iff' K, Finset.sum_eq_zero fun i hi ↦ by
      simp only [fneg, show i + 1 ≤ K from Finset.mem_range.mp hi, ↓reduceIte], sub_zero]
    refine (hgeom.mul_left (r ^ (K + 1))).congr_fun fun t ↦ ?_
    simp only [fneg, show ¬ (t + K + 1 ≤ K) by omega, ↓reduceIte]
    rw [show t + K + 1 = (K + 1) + t by omega, pow_add]
  have hz : HasSum (fun z : ℤ ↦ if z.natAbs ≤ K then 0 else r ^ z.natAbs)
      (r ^ (K + 1) * (1 - r)⁻¹ + r ^ (K + 1) * (1 - r)⁻¹) :=
    (hfpos.int_rec hfneg).congr_fun fun z ↦ by cases z <;> rfl
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  exact (by field_simp; ring :
    r ^ (K + 1) * (1 - r)⁻¹ + r ^ (K + 1) * (1 - r)⁻¹ = 2 * r ^ (K + 1) / (1 - r)) ▸ hz

private lemma hasSum_pow_natAbs_int {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun z : ℤ ↦ r ^ z.natAbs) ((1 + r) / (1 - r)) := by
  have h0 : HasSum (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  have hsum : HasSum (fun z : ℤ ↦ r ^ z.natAbs) (1 + 2 * r ^ (0 + 1) / (1 - r)) :=
    (h0.add (hasSum_pow_natAbs_int_tail hr0 hr1 0)).congr_fun fun z ↦ by
      by_cases hz : z = 0 <;> simp [hz, Int.natAbs_eq_zero]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  exact (by field_simp; ring : 1 + 2 * r ^ (0 + 1) / (1 - r) = (1 + r) / (1 - r)) ▸ hsum

private lemma summable_and_tsum_pi_prod :
    ∀ {d : ℕ} (g : Fin d → ℤ → ℝ) (A : Fin d → ℝ),
      (∀ k z, 0 ≤ g k z) → (∀ k, HasSum (g k) (A k)) →
      Summable (fun n : Fin d → ℤ ↦ ∏ k : Fin d, g k (n k)) ∧
        (∑' n : Fin d → ℤ, ∏ k : Fin d, g k (n k)) = ∏ k : Fin d, A k
  | 0, _, _, _, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype, show (Finset.univ : Finset (Fin 0 → ℤ)) = {0} from Finset.ext fun j ↦ by
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim j 0,
      Finset.sum_singleton]; simp
  | d + 1, g, A, hnn, hsum => by
    obtain ⟨ih_s, ih_eq⟩ := summable_and_tsum_pi_prod (fun k ↦ g k.succ) (fun k ↦ A k.succ)
      (fun k ↦ hnn k.succ) (fun k ↦ hsum k.succ)
    let f₂ : (Fin d → ℤ) → ℝ := fun n ↦ ∏ k : Fin d, g k.succ (n k)
    have hf₂_nn : ∀ n, 0 ≤ f₂ n := fun n ↦ Finset.prod_nonneg fun k _ ↦ hnn k.succ (n k)
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv fun _ ↦ ℤ
    have hcongr : ∀ p : ℤ × (Fin d → ℤ),
        (∏ k : Fin (d + 1), g k ((e p) k)) = g 0 p.1 * f₂ p.2 := fun p ↦ by
      dsimp [e, f₂]; rw [Fin.prod_univ_succ]; simp
    have hprod := (hsum 0).summable.mul_of_nonneg ih_s (hnn 0) hf₂_nn
    refine ⟨(e.symm.summable_iff.mpr (hprod.congr fun p ↦ (hcongr p).symm)).congr
      (fun n ↦ by simp), ?_⟩
    rw [← e.tsum_eq, tsum_congr hcongr, ← tsum_mul_tsum_of_summable_norm
      (by simpa [abs_of_nonneg (hnn 0 _)] using (hsum 0).summable)
      (by simpa [abs_of_nonneg (hf₂_nn _)] using ih_s), (hsum 0).tsum_eq, ih_eq, Fin.prod_univ_succ]

private lemma summable_and_tsum_pow_l1 (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : Fin d → ℤ ↦ r ^ (∑ k : Fin d, (n k).natAbs)) ∧
      (∑' n : Fin d → ℤ, r ^ (∑ k : Fin d, (n k).natAbs)) = ((1 + r) / (1 - r)) ^ d := by
  have hp := summable_and_tsum_pi_prod (fun _ : Fin d ↦ fun z : ℤ ↦ r ^ z.natAbs)
    (fun _ ↦ (1 + r) / (1 - r)) (fun _ _ ↦ pow_nonneg hr0 _) (fun _ ↦ hasSum_pow_natAbs_int hr0 hr1)
  have heq : (fun n : Fin d → ℤ ↦ ∏ k : Fin d, r ^ (n k).natAbs) =
      fun n ↦ r ^ (∑ k : Fin d, (n k).natAbs) := funext fun n ↦ Finset.prod_pow_eq_pow_sum _ _ _
  simpa only [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

private lemma tsum_pow_l1_coord_tail_le {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) (k₀ : Fin d) :
    (∑' n : Fin d → ℤ, if (n k₀).natAbs ≤ K then 0 else r ^ (∑ k : Fin d, (n k).natAbs)) ≤
      2 * ((1 + r) / (1 - r)) ^ d * r ^ (K + 1) := by
  let g (k : Fin d) (z : ℤ) : ℝ := if k = k₀ ∧ z.natAbs ≤ K then 0 else r ^ z.natAbs
  let A (k : Fin d) : ℝ := if k = k₀ then 2 * r ^ (K + 1) / (1 - r) else (1 + r) / (1 - r)
  have hp := summable_and_tsum_pi_prod g A (fun k z ↦ by dsimp [g]; split_ifs <;> positivity)
    fun k ↦ by
      dsimp [g, A]; by_cases hk : k = k₀ <;> simp only [hk, true_and, false_and, ↓reduceIte]
      exacts [hasSum_pow_natAbs_int_tail hr0 hr1 K, hasSum_pow_natAbs_int hr0 hr1]
  have heq : ∀ n : Fin d → ℤ, (if (n k₀).natAbs ≤ K then 0 else r ^ (∑ k : Fin d, (n k).natAbs)) =
      ∏ k : Fin d, g k (n k) := fun n ↦ by
    by_cases hnk : (n k₀).natAbs ≤ K
    · simp only [hnk, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [g, hnk])).symm
    · simp only [hnk, ↓reduceIte, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp [g]; by_cases hk : k = k₀ <;> simp [hk, hnk]
  rw [tsum_congr heq, hp.2, ← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ k₀)]
  have herase : ∏ k ∈ Finset.univ.erase k₀, A k = ((1 + r) / (1 - r)) ^ (d - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ (1 + r) / (1 - r))
      (fun k hk ↦ by simp [A, Finset.ne_of_mem_erase hk]),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin]
  have hpow : ((1 + r) / (1 - r)) ^ d = ((1 + r) / (1 - r)) * ((1 + r) / (1 - r)) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Fin.pos k₀), pow_succ']
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 2 / (1 - r) ≤ 2 * ((1 + r) / (1 - r)) := div_le_of_le_mul₀ hpos.le (by positivity)
    (by rw [mul_assoc, div_mul_cancel₀ _ hpos.ne']; linarith)
  rw [herase, hpow]; simp only [A, ↓reduceIte]
  calc 2 * r ^ (K + 1) / (1 - r) * ((1 + r) / (1 - r)) ^ (d - 1)
      = (2 / (1 - r)) * (((1 + r) / (1 - r)) ^ (d - 1) * r ^ (K + 1)) := by ring
    _ ≤ (2 * ((1 + r) / (1 - r))) * (((1 + r) / (1 - r)) ^ (d - 1) * r ^ (K + 1)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (pow_nonneg hr0 _))
    _ = 2 * (((1 + r) / (1 - r)) * ((1 + r) / (1 - r)) ^ (d - 1)) * r ^ (K + 1) := by ring

private lemma norm_sub_projVN_le_of_tsum_le {d : ℕ} {α C B : ℝ} (hC : 0 ≤ C) {h : L2Torus d}
    (hh : ∀ n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ C * α ^ (∑ k : Fin d, (n k).natAbs))
    (N : Finset (Fin d → ℤ))
    (hsumm : Summable (fun n : Fin d → ℤ ↦
      if n ∈ N then 0 else (α ^ 2) ^ (∑ k : Fin d, (n k).natAbs)))
    (htsum : (∑' n : Fin d → ℤ,
      if n ∈ N then 0 else (α ^ 2) ^ (∑ k : Fin d, (n k).natAbs)) ≤ B) :
    ‖h - projVN d N h‖ ≤ C * √B := by
  classical
  have hterm : ∀ n : Fin d → ℤ,
      (if n ∈ N then 0 else ‖UnitAddTorus.mFourierBasis.repr h n‖ ^ 2) ≤
        C ^ 2 * (if n ∈ N then 0 else (α ^ 2) ^ (∑ k : Fin d, (n k).natAbs)) := fun n ↦ by
    split_ifs
    · simp
    · simpa only [mul_pow, ← pow_mul, mul_comm 2] using pow_le_pow_left₀ (norm_nonneg _) (hh n) 2
  have hsub := (hsumm.mul_left (C ^ 2)).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hterm
  have hsq : ‖h - projVN d N h‖ ^ 2 ≤ C ^ 2 * B := by
    rw [norm_sub_projVN_sq]
    exact ((hsub.tsum_le_tsum hterm (hsumm.mul_left (C ^ 2))).trans_eq tsum_mul_left).trans
      (mul_le_mul_of_nonneg_left htsum (sq_nonneg C))
  rw [← Real.sqrt_sq (norm_nonneg (h - projVN d N h)), ← Real.sqrt_sq hC,
    ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform and quantitative geometric `L^2(𝕋^d)` convergence rates for Fourier projection onto
`V_N` under multi-index `ℓ¹` coefficient decay `‖⟨q_n, h⟩‖ ≤ C α^{‖n‖₁}` (`0 ≤ α < 1`):
1. Uniformly over every finite `N ⊂ ℤ^d`, `‖h - projVN d N h‖ ≤ C ((1 + α^2)/(1 - α^2))^{d/2}`.
2. On the `ℓ^∞` cube `cubeFreqSet d K = [-K, K]^d ∩ ℤ^d`, the truncation error decays
   geometrically as `O(α^{K+1})`:
   `‖h - projVN d (cubeFreqSet d K) h‖ ≤ C √(2d) ((1 + α^2)/(1 - α^2))^{d/2} α^{K+1}`. -/
theorem rmk_convergence_rate {d : ℕ} {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hC : 0 ≤ C) {h : L2Torus d}
    (hh : ∀ n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ C * α ^ (∑ k : Fin d, (n k).natAbs)) :
    (∀ N : Finset (Fin d → ℤ),
      ‖h - projVN d N h‖ ≤ C * ((1 + α ^ 2) / (1 - α ^ 2)) ^ ((d : ℝ) / 2)) ∧
    (∀ K : ℕ, ‖h - projVN d (cubeFreqSet d K) h‖ ≤
      C * √(2 * (d : ℝ)) * ((1 + α ^ 2) / (1 - α ^ 2)) ^ ((d : ℝ) / 2) * α ^ (K + 1)) := by
  classical
  let r : ℝ := α ^ 2
  have hr0 : 0 ≤ r := sq_nonneg α
  have hr1 : r < 1 := by dsimp [r]; nlinarith
  let S : ℝ := (1 + α ^ 2) / (1 - α ^ 2)
  have hS_pos : 0 < S := div_pos (by positivity) (sub_pos.mpr hr1)
  have hsqrt_Sd : √(S ^ d) = S ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; congr 1; ring
  have hfull := summable_and_tsum_pow_l1 d hr0 hr1
  refine ⟨fun N ↦ ?_, fun K ↦ ?_⟩
  · have hind : ∀ n : Fin d → ℤ, (if n ∈ N then 0 else r ^ (∑ k : Fin d, (n k).natAbs)) ≤
        r ^ (∑ k : Fin d, (n k).natAbs) := fun n ↦ by split_ifs; exacts [pow_nonneg hr0 _, le_rfl]
    have hsub := hfull.1.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hind
    have hle := norm_sub_projVN_le_of_tsum_le hC hh N hsub
      ((hsub.tsum_le_tsum hind hfull.1).trans_eq hfull.2)
    rwa [hsqrt_Sd] at hle
  · let g_tail (k : Fin d) (n : Fin d → ℤ) : ℝ :=
      if (n k).natAbs ≤ K then 0 else r ^ (∑ j : Fin d, (n j).natAbs)
    have hg_summ : ∀ k : Fin d, Summable (g_tail k) := fun k ↦
      hfull.1.of_nonneg_of_le (fun n ↦ by dsimp [g_tail]; split_ifs <;> positivity)
        (fun n ↦ by dsimp [g_tail]; split_ifs; exacts [pow_nonneg hr0 _, le_rfl])
    have hcube_ind : ∀ n : Fin d → ℤ,
        (if n ∈ cubeFreqSet d K then 0 else r ^ (∑ j : Fin d, (n j).natAbs)) ≤
          ∑ k : Fin d, g_tail k n := fun n ↦ by
      by_cases hn : n ∈ cubeFreqSet d K
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_nonneg fun k _ ↦ by dsimp [g_tail]; split_ifs <;> positivity
      · simp only [hn, ↓reduceIte]
        obtain ⟨k₀, hk₀⟩ := not_forall.mp (mt mem_cubeFreqSet.mpr hn)
        rw [← (by simp [g_tail, hk₀] : g_tail k₀ n = r ^ (∑ j : Fin d, (n j).natAbs))]
        exact Finset.single_le_sum (f := fun k : Fin d ↦ g_tail k n)
          (fun k _ ↦ by dsimp [g_tail]; split_ifs <;> positivity) (Finset.mem_univ k₀)
    have hcube_summ : Summable (fun n : Fin d → ℤ ↦
        if n ∈ cubeFreqSet d K then 0 else r ^ (∑ j : Fin d, (n j).natAbs)) :=
      hfull.1.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs; exacts [pow_nonneg hr0 _, le_rfl])
    have htail_tsum : (∑' n : Fin d → ℤ,
        if n ∈ cubeFreqSet d K then 0 else r ^ (∑ j : Fin d, (n j).natAbs)) ≤
        (2 * (d : ℝ)) * S ^ d * (α ^ (K + 1)) ^ 2 :=
      ((hcube_summ.tsum_le_tsum hcube_ind (summable_sum fun k _ ↦ hg_summ k)).trans_eq
        (Summable.tsum_finsetSum fun k _ ↦ hg_summ k)).trans <|
        (Finset.sum_le_sum fun k _ ↦ tsum_pow_l1_coord_tail_le hr0 hr1 K k).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [r]; rw [← pow_mul, ← pow_mul, mul_comm 2 (K + 1)]; ring
    refine (norm_sub_projVN_le_of_tsum_le hC hh (cubeFreqSet d K) hcube_summ htail_tsum).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqrt_Sd,
      Real.sqrt_sq (pow_nonneg hα0 _)]; ring

/-- End-to-end geometric `O(α^{K+1})` convergence rate for `deepKoopmanModel` on the punctured
frequency cube `(cubeFreqSet d K).erase 0` when `h ∈ L_0^2(𝕋^d)` has `ℓ¹` Fourier decay `α`,
`Q_{N_K}^* v ≠ 0`, and `Q_{N_K} Q_{N_K}^* h ≠ 0`. -/
theorem deepKoopmanModel_convergence_rate {d K : ℕ} {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hC : 0 ≤ C) {v h : L2Torus d} (hh0 : h ∈ L2ZeroTorus d)
    (hh_decay : ∀ n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ C * α ^ (∑ k : Fin d, (n k).natAbs))
    (hv : analysisMap d ((cubeFreqSet d K).erase 0) v ≠ 0)
    (hh_proj : projVN d ((cubeFreqSet d K).erase 0) h ≠ 0) :
    ∃ L : List (Matrix ((cubeFreqSet d K).erase 0) ((cubeFreqSet d K).erase 0) ℂ),
      0 < L.length ∧ (∀ M ∈ L, M ∈ KoopmanGenSet d ((cubeFreqSet d K).erase 0)) ∧
        ‖h - deepKoopmanModel ((cubeFreqSet d K).erase 0) L v‖ ≤
          C * √(2 * (d : ℝ)) * ((1 + α ^ 2) / (1 - α ^ 2)) ^ ((d : ℝ) / 2) * α ^ (K + 1) := by
  let NK := (cubeFreqSet d K).erase 0
  have hmem_NK : projVN d NK h ∈ VN d NK := synthesisMap_mem_VN NK _
  obtain ⟨L, hL_len, hL_gen, hL_eq⟩ :=
    exact_representation_on_VN (fun _ hn ↦ Finset.ne_of_mem_erase hn) hv hmem_NK hh_proj
  have hproj_eq : projVN d NK h = projVN d (cubeFreqSet d K) h := by
    apply UnitAddTorus.mFourierBasis.repr.injective; ext n
    rw [repr_projVN_apply, repr_projVN_apply]
    by_cases hn0 : n = 0
    · subst hn0; simp [NK, (mem_L2ZeroTorus_iff_zero_coeff_eq_zero h).mp hh0]
    · simp [NK, hn0]
  exact ⟨L, hL_len, hL_gen, hL_eq.symm ▸ hproj_eq ▸ (rmk_convergence_rate hα0 hα1 hC hh_decay).2 K⟩

/-- Joint-hypothesis non-vacuity witness for `deepKoopmanModel_convergence_rate` on `𝕋^1` (`K = 1`,
`α = 1 / 2`, `C = 2`, `v = h = fourierModeLp ![1]`). -/
theorem deepKoopmanModel_convergence_rate_witness :
    let NK := (cubeFreqSet 1 1).erase 0
    let h : L2Torus 1 := fourierModeLp ![1]
    h ∈ L2ZeroTorus 1 ∧
      (∀ n : Fin 1 → ℤ,
        ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ 2 * (1 / 2 : ℝ) ^ (∑ k : Fin 1, (n k).natAbs)) ∧
      analysisMap 1 NK h ≠ 0 ∧ projVN 1 NK h ≠ 0 ∧
      ∃ L : List (Matrix NK NK ℂ),
        0 < L.length ∧ (∀ M ∈ L, M ∈ KoopmanGenSet 1 NK) ∧
          ‖h - deepKoopmanModel NK L h‖ ≤
            2 * √(2 * ((1 : ℕ) : ℝ)) *
              ((1 + (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2)) ^ (((1 : ℕ) : ℝ) / 2) *
              (1 / 2 : ℝ) ^ (1 + 1) := by
  intro NK h
  have hk1_ne : (![1] : Fin 1 → ℤ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp at this
  have hk1_mem : (![1] : Fin 1 → ℤ) ∈ NK := by
    simp [NK, hk1_ne]
  have hh0 : h ∈ L2ZeroTorus 1 := fourierModeLp_mem_L2ZeroTorus hk1_ne
  have hh_decay : ∀ n : Fin 1 → ℤ,
      ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ 2 * (1 / 2 : ℝ) ^ (∑ k : Fin 1, (n k).natAbs) :=
    fun n ↦ by
      dsimp only [h]
      rw [fourierModeLp_eq_mFourierBasis, UnitAddTorus.mFourierBasis.repr_self, lp.single_apply]
      by_cases hn : ![1] = n
      · subst hn
        simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (Ne.symm hn), norm_zero]
        positivity
  have hv_ana : analysisMap 1 NK h ≠ 0 := fun h0 ↦ by
    have hc : analysisMap 1 NK h ⟨![1], hk1_mem⟩ = 0 := by rw [h0]; rfl
    rw [analysisMap_apply_coord] at hc
    dsimp only [h] at hc
    rw [inner_fourierModeLp, ite_eq_left rfl] at hc
    exact one_ne_zero hc
  have hh_proj : projVN 1 NK h ≠ 0 := by
    rw [projVN_apply, synthesisMap_analysisMap_eq_on_VN NK (fourierModeLp_mem_VN hk1_mem)]
    intro h0
    have hn := (orthonormal_fourierModeLp (d := 1)).1 ![1]
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact ⟨hh0, hh_decay, hv_ana, hh_proj,
    deepKoopmanModel_convergence_rate (d := 1) (K := 1) (α := 1 / 2) (C := 2)
      (by norm_num) (by norm_num) (by norm_num) hh0 hh_decay hv_ana hh_proj⟩

/-- Counterexample showing that the literal signed-sum bound `|c_n| ≤ α^{n_1 + ⋯ + n_d}` with
`α = 1 / 2` on `ℤ^1` grows exponentially along negative frequencies `n_1 < 0`, so `(α^{n_1})^2` is
neither summable on `ℤ^1` nor summable over the complement of any finite subset `N ⊂ ℤ^1`. -/
theorem rmk_convergence_rate_counterexample :
    let α : ℝ := 1 / 2
    (∀ n : Fin 1 → ℤ, ‖((α : ℂ) ^ (n 0))‖ = α ^ (n 0)) ∧
    ¬ Summable (fun n : Fin 1 → ℤ ↦ (α ^ (n 0)) ^ 2) ∧
    ∀ N : Finset (Fin 1 → ℤ),
      ¬ Summable (fun n : {n : Fin 1 → ℤ // n ∉ N} ↦ (α ^ (n.1 0)) ^ 2) := by
  intro α
  have hnorm : ∀ n : Fin 1 → ℤ, ‖((α : ℂ) ^ (n 0))‖ = α ^ (n 0) := fun n ↦ by
    rw [norm_zpow, Complex.norm_of_nonneg (by positivity : 0 ≤ α)]
  have htail : ∀ N : Finset (Fin 1 → ℤ),
      ¬ Summable (fun n : {n : Fin 1 → ℤ // n ∉ N} ↦ (α ^ (n.1 0)) ^ 2) := fun N hsumm ↦ by
    let M₀ : ℕ := N.sup fun y : Fin 1 → ℤ ↦ (y 0).natAbs + 1
    let ι : ℕ → {n : Fin 1 → ℤ // n ∉ N} := fun m ↦ ⟨fun _ ↦ -((m + M₀ : ℕ) : ℤ), fun hmem ↦ by
      have hle := Finset.le_sup (f := fun y : Fin 1 → ℤ ↦ (y 0).natAbs + 1) hmem
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at hle; omega⟩
    have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) 0; simp only [ι] at h0; omega
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp (hsumm.comp_injective hι_inj).tendsto_atTop_zero)
      1 zero_lt_one
    have hval : α ^ (((ι m).1) 0) = (2 : ℝ) ^ (m + M₀) := by
      change (1 / 2 : ℝ) ^ (-((m + M₀ : ℕ) : ℤ)) = (2 : ℝ) ^ (m + M₀)
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_one]
    have hge1 : (1 : ℝ) ≤ (α ^ (((ι m).1) 0)) ^ 2 := by
      rw [hval]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + M₀) := one_le_pow₀ (by norm_num); nlinarith
    have hlt1 : (α ^ (((ι m).1) 0)) ^ 2 < 1 := by
      simpa [Function.comp_apply, Real.dist_eq, abs_of_nonneg (sq_nonneg (α ^ (((ι m).1) 0)))]
        using hm m le_rfl
    linarith
  exact ⟨hnorm, fun hs ↦ htail ∅ (hs.comp_injective Subtype.val_injective), htail⟩

/-- Shared-carrier `L^2(𝕋^1)` counterexample to the literal signed-exponent condition in Remark 9 /
Appendix D (`rmk:convergence_rate`, `ap:convergence_rate`, L925–929): for `α = 1 / 2`, every cube
radius `K : ℕ`, and every arbitrarily large threshold `M : ℝ`, there exists a genuine function
`h ∈ L2ZeroTorus 1` satisfying `‖⟨q_n, h⟩‖ ≤ α^{n_0}` for **every** `n ∈ ℤ^1` while
`M < ‖h - projVN 1 (cubeFreqSet 1 K) h‖` (so no function of `α` alone can bound the projection
error). -/
theorem rmk_convergence_rate_l2_counterexample (K : ℕ) (M : ℝ) :
    let α : ℝ := 1 / 2
    ∃ h : L2Torus 1, h ∈ L2ZeroTorus 1 ∧ h ≠ 0 ∧
      (∀ n : Fin 1 → ℤ, ‖UnitAddTorus.mFourierBasis.repr h n‖ ≤ α ^ (n 0)) ∧
      M < ‖h - projVN 1 (cubeFreqSet 1 K) h‖ := by
  intro α
  let m : ℕ := max (K + 1) (Nat.ceil (max M 0) + 1)
  have hm_pos : 1 ≤ m := le_trans (Nat.succ_pos K) (le_max_left _ _)
  have hm_gt_K : K < m := Nat.lt_of_succ_le (le_max_left _ _)
  let n₀ : Fin 1 → ℤ := fun _ ↦ -((m : ℤ))
  have hn₀_ne : n₀ ≠ 0 := fun h0 ↦ by
    have hz := congrFun h0 0
    simp only [n₀, Pi.zero_apply] at hz
    omega
  let c : ℝ := (2 : ℝ) ^ m
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let h : L2Torus 1 := (c : ℂ) • fourierModeLp n₀
  have hh_norm : ‖h‖ = c := by
    rw [show h = (c : ℂ) • fourierModeLp n₀ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, (orthonormal_fourierModeLp (d := 1)).1 n₀, mul_one]
  refine ⟨h, Submodule.smul_mem _ _ (fourierModeLp_mem_L2ZeroTorus hn₀_ne),
    fun h0 ↦ hc_pos.ne' (by simpa [h0] using hh_norm.symm), fun n ↦ ?_, ?_⟩
  · dsimp only [h]
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierModeLp_eq_mFourierBasis,
      UnitAddTorus.mFourierBasis.repr_self, lp.single_apply]
    by_cases hn : n₀ = n
    · subst hn
      rw [Pi.single_eq_same, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have hpow : α ^ (n₀ 0) = c := by
        change (1 / 2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ m
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_one]
      exact hpow.symm.le
    · rw [Pi.single_eq_of_ne (Ne.symm hn), mul_zero, norm_zero]
      exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ α) _
  · have hn₀_notMem : n₀ ∉ cubeFreqSet 1 K := by
      rw [mem_cubeFreqSet, not_forall]
      refine ⟨0, ?_⟩
      simp only [n₀, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    have hana0 : analysisMap 1 (cubeFreqSet 1 K) h = 0 := by
      ext u
      have hne : u.1 ≠ n₀ := fun heq ↦ hn₀_notMem (heq ▸ u.2)
      simp [analysisMap_apply_coord, h, inner_fourierModeLp, hne]
    rw [projVN_apply, hana0, map_zero, sub_zero, hh_norm]
    have h2m : (m : ℝ) < c := by
      have hbern : 1 + (m : ℝ) * 1 ≤ (1 + 1 : ℝ) ^ m := one_add_mul_le_pow (by norm_num) m
      dsimp only [c]
      norm_num at hbern
      linarith
    have hm_gt_M : M ≤ (m : ℝ) := by
      have h1 : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (max M 0) + 1 ≤ m := le_max_right _ _
      have h2' : (Nat.ceil (max M 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
      linarith [le_max_left M 0]
    exact lt_of_le_of_lt hm_gt_M h2m

end ConvergenceRate

end Papers.arxiv_2410_02199
