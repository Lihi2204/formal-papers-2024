module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "An
   information-geometric approach for network decomposition using the q-state Potts model",
   arXiv:2406.17144 (v1), https://arxiv.org/abs/2406.17144. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17144.Decomposition

/-!
# Source Discrepancies and Non-Vacuous Network Decomposition Witness

Provides compiling counterexamples on genuine `SimpleGraph` carriers for the mathematical
discrepancies in `arXiv:2406.17144v1` documented in `README.md#formalization-notes`, together
with a complete non-vacuous worked evaluation of the LO-HI decomposition pipeline on a 4-vertex
two-community bridge network.

## Main declarations

- `erratum_eq3_missing_log`: counterexample to Eq. (3) (`paper.tex:101`), where $\log$ is omitted
  before $\sum_{\ell=1}^q \exp\{\beta U_i(\ell)\}$.
- `erratum_eq14_missing_square`: counterexample to Eq. (14) (`paper.tex:176`), where the square on
  $\sum_{\ell=1}^q U_i(\ell) \exp\{\beta U_i(\ell)\}$ is omitted.
- `erratum_eq20_algebra_step`: counterexample to Eq. (20) (`paper.tex:208`).
- `erratum_infoEquality_not_necessary_uniform` and `erratum_infoEquality_not_implies_beta_zero`:
  counterexamples to the necessity claims in `paper.tex:187, 211-222` (Eq. 21).
- `workedBridgeGraph_lohi_witness`: joint non-vacuity and exact LO-HI bipartition witness on a
  4-vertex two-community bridge graph.

## Source correspondence

- `paper.tex:101` (Eq. 3): `erratum_eq3_missing_log`.
- `paper.tex:176` (Eq. 14): `erratum_eq14_missing_square`.
- `paper.tex:187, 208, 211-222` (Eqs. 17, 20, 21): `erratum_eq20_algebra_step`,
  `erratum_infoEquality_not_necessary_uniform`, `erratum_infoEquality_not_implies_beta_zero`.
- `paper.tex:287-296, 305-310`: `workedBridgeGraph_lohi_witness`.
-/

public section

namespace Papers.arxiv_2406_17144

open Finset

section ErrataCounterexamples

/-- Counterexample to Eq. (3) (`paper.tex:101`): on the 1-vertex graph `⊥ : SimpleGraph (Fin 1)`
with $q = 2$ states and $\beta = 0$, the true log-pseudo-likelihood is $-\log 2$, whereas the
paper's Eq. (3) expression omitting $\log$ before $\sum_{\ell=1}^q \exp(\beta U_i(\ell))$
evaluates to $-2 \ne -\log 2$. -/
theorem erratum_eq3_missing_log :
    let G : SimpleGraph (Fin 1) := ⊥
    let x : Fin 1 → Fin 2 := fun _ ↦ 0
    logPseudoLikelihood G x 0 = -Real.log 2 ∧
      (∑ i : Fin 1, (0 * (neighborLabelCount G x i (x i) : ℝ) -
        ∑ l : Fin 2, Real.exp (0 * (neighborLabelCount G x i l : ℝ)))) = -2 ∧
      logPseudoLikelihood G x 0 ≠
        ∑ i : Fin 1, (0 * (neighborLabelCount G x i (x i) : ℝ) -
          ∑ l : Fin 2, Real.exp (0 * (neighborLabelCount G x i l : ℝ))) := by
  dsimp only
  have hlog : logPseudoLikelihood (⊥ : SimpleGraph (Fin 1)) (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 =
      -Real.log 2 := by
    rw [logPseudoLikelihood_eq_sum]
    simp [pottsPartitionFn_zero]
  have hrhs : (∑ i : Fin 1, (0 * (neighborLabelCount (⊥ : SimpleGraph (Fin 1))
      (fun _ : Fin 1 ↦ (0 : Fin 2)) i (0 : Fin 2) : ℝ) -
      ∑ l : Fin 2, Real.exp (0 * (neighborLabelCount (⊥ : SimpleGraph (Fin 1))
        (fun _ : Fin 1 ↦ (0 : Fin 2)) i l : ℝ)))) = -2 := by
    simp
  refine ⟨hlog, hrhs, ?_⟩
  rw [hlog, hrhs]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlt : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp
  linarith

/-- Counterexample to Eq. (14) (`paper.tex:176`): on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) with
$q = 2$, constant labeling $x \equiv 0$, and $\beta = 0$, the true second-order observed Fisher
information is $\Psi_0(0) = 1$, whereas Eq. (14)'s un-squared second numerator term yields
$3 / 2 \ne 1$. -/
theorem erratum_eq14_missing_square :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → Fin 2 := fun _ ↦ 0
    localSecondFisher G x 0 0 = 1 ∧
      (((∑ l : Fin 2, (neighborLabelCount G x 0 l : ℝ) ^ 2 *
          Real.exp (0 * (neighborLabelCount G x 0 l : ℝ))) *
        (∑ l : Fin 2, Real.exp (0 * (neighborLabelCount G x 0 l : ℝ))) -
        (∑ l : Fin 2, (neighborLabelCount G x 0 l : ℝ) *
          Real.exp (0 * (neighborLabelCount G x 0 l : ℝ)))) /
        (∑ l : Fin 2, Real.exp (0 * (neighborLabelCount G x 0 l : ℝ))) ^ 2) = 3 / 2 := by
  dsimp only
  have hu0 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 2)) 0 0 = 2 := by
    rw [neighborLabelCount_def]
    decide
  have hu1 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 2)) 0 1 = 0 := by
    rw [neighborLabelCount_def]
    decide
  refine ⟨?_, ?_⟩
  · rw [localSecondFisher_eq_double_sum]
    simp [Fin.sum_univ_two, hu0, hu1]
    norm_num
  · simp [Fin.sum_univ_two, hu0, hu1]
    norm_num

/-- Counterexample to the algebraic step from Eqs. (17)–(19) to Eq. (20) (`paper.tex:189-209`):
on $K_7$ (`⊤ : SimpleGraph (Fin 7)`) with $q = 3$ and labeling $x = (0, 0, 0, 0, 1, 1, 2)$, at
vertex $i = 0$ and labels $\ell = 1, k = 2$, the neighborhood counts are
$(U_0(x_0), U_0(\ell), U_0(k)) = (3, 2, 1)$. These satisfy Eqs. (17), (18), and (19) ($2 = 2$,
$0 = 0$, $1 = 1$), yet the left-hand side of Eq. (20) evaluates to $1$ while the right-hand side
evaluates to $7$. -/
theorem erratum_eq20_algebra_step :
    let G : SimpleGraph (Fin 7) := ⊤
    let x : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
    let u0 := (neighborLabelCount G x 0 (x 0) : ℝ)
    let ul := (neighborLabelCount G x 0 1 : ℝ)
    let uk := (neighborLabelCount G x 0 2 : ℝ)
    (u0 - ul) * (u0 - uk) = ul ^ 2 - ul * uk ∧
      u0 ^ 2 - u0 * uk - u0 * ul = ul ^ 2 - 2 * ul * uk ∧
      u0 ^ 2 + uk ^ 2 - u0 * uk - u0 * ul = (ul - uk) ^ 2 ∧
      (u0 - uk) ^ 2 + u0 * uk - u0 * ul ≠ (ul - uk) ^ 2 + u0 * ul := by
  dsimp only
  have hx0 : (![0, 0, 0, 0, 1, 1, 2] : Fin 7 → Fin 3) 0 = 0 := rfl
  have hu0 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 7))
        (![0, 0, 0, 0, 1, 1, 2] : Fin 7 → Fin 3) 0 0 = 3 := by
    rw [neighborLabelCount_def]
    decide
  have hu1 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 7))
        (![0, 0, 0, 0, 1, 1, 2] : Fin 7 → Fin 3) 0 1 = 2 := by
    rw [neighborLabelCount_def]
    decide
  have hu2 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 7))
        (![0, 0, 0, 0, 1, 1, 2] : Fin 7 → Fin 3) 0 2 = 1 := by
    rw [neighborLabelCount_def]
    decide
  simp only [hx0, hu0, hu1, hu2]
  norm_num

/-- Counterexample to the necessity of uniform neighborhood counts (`paper.tex:187, 221`): on $K_2$
(`⊤ : SimpleGraph (Fin 2)`) with $q = 2$, labeling $x = (0, 1)$, and $\beta = 0$, local
information equality $\Phi_i(0) = \Psi_i(0) = 1 / 4$ holds at every vertex even though
$U_0(0) = 0 \ne 1 = U_0(1)$. -/
theorem erratum_infoEquality_not_necessary_uniform :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → Fin 2 := ![(0 : Fin 2), (1 : Fin 2)]
    (∀ i : Fin 2, localFirstFisher G x i 0 = localSecondFisher G x i 0) ∧
      neighborLabelCount G x 0 0 ≠ neighborLabelCount G x 0 1 := by
  dsimp only
  have hu00 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 2), (1 : Fin 2)] 0 0 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hu01 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 2), (1 : Fin 2)] 0 1 = 1 := by
    rw [neighborLabelCount_def]
    decide
  have hu10 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 2), (1 : Fin 2)] 1 0 = 1 := by
    rw [neighborLabelCount_def]
    decide
  have hu11 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 2), (1 : Fin 2)] 1 1 = 0 := by
    rw [neighborLabelCount_def]
    decide
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · rw [localFirstFisher_eq_single_sum, localSecondFisher_eq_double_sum]
      simp [pottsPartitionFn_zero, Fin.sum_univ_two, hu00, hu01]
      norm_num
    · rw [localFirstFisher_eq_single_sum, localSecondFisher_eq_double_sum]
      simp [pottsPartitionFn_zero, Fin.sum_univ_two, hu10, hu11]
      norm_num
  · rw [hu00, hu01]
    decide

/-- Counterexample to `paper.tex:222`: on $K_2$ (`⊤ : SimpleGraph (Fin 2)`) with $q = 3$, labeling
$x = (0, 1)$, and $\beta = \ln 2 \ne 0$, local information equality
$\Phi_i(\ln 2) = \Psi_i(\ln 2) = 1 / 4$ holds at every vertex (and
$\Phi(\ln 2) = \Psi(\ln 2) = 1 / 4$) even though $\beta \ne 0$ and the local counts are
non-uniform. -/
theorem erratum_infoEquality_not_implies_beta_zero :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → Fin 3 := ![(0 : Fin 3), (1 : Fin 3)]
    let β : ℝ := Real.log 2
    (∀ i : Fin 2, localFirstFisher G x i β = localSecondFisher G x i β) ∧
      avgFirstFisher G x β = avgSecondFisher G x β ∧
      β ≠ 0 := by
  dsimp only
  have hu00 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 0 0 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hu01 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 0 1 = 1 := by
    rw [neighborLabelCount_def]
    decide
  have hu02 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 0 2 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hu10 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 1 0 = 1 := by
    rw [neighborLabelCount_def]
    decide
  have hu11 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 1 1 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hu12 :
      neighborLabelCount (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] 1 2 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hexp2 : Real.exp (Real.log 2 * 2) = 4 := by
    rw [mul_two, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have hloc : ∀ i : Fin 2,
      localFirstFisher (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] i (Real.log 2) =
        localSecondFisher (⊤ : SimpleGraph (Fin 2)) ![(0 : Fin 3), (1 : Fin 3)] i (Real.log 2) := by
    intro i
    fin_cases i
    · rw [localFirstFisher_eq_single_sum, localSecondFisher_eq_double_sum]
      simp [pottsPartitionFn_def, Fin.sum_univ_three, hu00, hu01, hu02,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num [hexp2]
    · rw [localFirstFisher_eq_single_sum, localSecondFisher_eq_double_sum]
      simp [pottsPartitionFn_def, Fin.sum_univ_three, hu10, hu11, hu12,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num [hexp2]
  refine ⟨hloc, ?_, ne_of_gt (Real.log_pos (by norm_num))⟩
  simp [avgFirstFisher_def, avgSecondFisher_def, hloc]

end ErrataCounterexamples

section WorkedNetworkWitness

/-- Four-vertex two-community bridge graph $P_4$ with edges $\{0, 1\}$, $\{1, 2\}$, $\{2, 3\}$. -/
def bridgeGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      cases h⟩

instance : DecidableRel bridgeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Two-community node labeling $x = (0, 0, 1, 1)$ on `bridgeGraph`. -/
def bridgeLabels : Fin 4 → Fin 2 := ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)]

/-- Joint non-vacuity and exact LO-HI bipartition witness on `bridgeGraph` with `bridgeLabels`
and $\beta = 1$, $\lambda = 0.001$: the boundary bridge vertices $\{1, 2\}$ achieve local shape
score $S_1(1) = S_2(1) = 0$ (normalized score $1$), while the interior vertices $\{0, 3\}$ have
strictly negative score $S_0(1) = S_3(1) < 0$ (normalized score $0$), yielding $T = 1$,
$V_L = \{0, 3\}$, $V_H = \{1, 2\}$, coverage $2 / 3$, and cut conductance $1$. -/
theorem workedBridgeGraph_lohi_witness :
    localShapeScore bridgeGraph bridgeLabels 1 1 paperDefaultReg = 0 ∧
      localShapeScore bridgeGraph bridgeLabels 2 1 paperDefaultReg = 0 ∧
      localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg < 0 ∧
      localShapeScore bridgeGraph bridgeLabels 3 1 paperDefaultReg < 0 ∧
      lowInfoVerts bridgeGraph bridgeLabels 1 paperDefaultReg = {0, 3} ∧
      highInfoVerts bridgeGraph bridgeLabels 1 paperDefaultReg = {1, 2} ∧
      partitionCoverage bridgeGraph bridgeLabels = 2 / 3 ∧
      cutConductance bridgeGraph {0, 3} = 1 := by
  have hlam : (0 : ℝ) < paperDefaultReg := paperDefaultReg_pos
  have hs1 : localShapeScore bridgeGraph bridgeLabels 1 1 paperDefaultReg = 0 := by
    rw [localShapeScore_eq_zero_iff _ _ _ _ _ hlam]
    intro l k
    simp only [neighborLabelCount_def]
    fin_cases l <;> fin_cases k <;> decide
  have hs2 : localShapeScore bridgeGraph bridgeLabels 2 1 paperDefaultReg = 0 := by
    rw [localShapeScore_eq_zero_iff _ _ _ _ _ hlam]
    intro l k
    simp only [neighborLabelCount_def]
    fin_cases l <;> fin_cases k <;> decide
  have h00 : neighborLabelCount bridgeGraph bridgeLabels 0 0 = 1 := by
    rw [neighborLabelCount_def]
    decide
  have h01 : neighborLabelCount bridgeGraph bridgeLabels 0 1 = 0 := by
    rw [neighborLabelCount_def]
    decide
  have hs0_eq_s3 :
      localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg =
        localShapeScore bridgeGraph bridgeLabels 3 1 paperDefaultReg := by
    have hx0 : bridgeLabels 0 = 0 := by decide
    have hx3 : bridgeLabels 3 = 1 := by decide
    have h30 : neighborLabelCount bridgeGraph bridgeLabels 3 0 = 0 := by
      rw [neighborLabelCount_def]
      decide
    have h31 : neighborLabelCount bridgeGraph bridgeLabels 3 1 = 1 := by
      rw [neighborLabelCount_def]
      decide
    simp only [localShapeScore_def, matrixEntrySum_pottsLambdaHadWeight,
      matrixEntrySum_pottsWeightedDiffOuter, Fin.sum_univ_two, hx0, hx3, h00, h01, h30, h31]
    ring
  have hs0_lt : localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg < 0 := by
    refine lt_of_le_of_ne (localShapeScore_nonpos _ _ _ _ _ hlam) ?_
    intro h0
    rw [localShapeScore_eq_zero_iff _ _ _ _ _ hlam] at h0
    have hneq := h0 0 1
    omega
  have hs3_lt : localShapeScore bridgeGraph bridgeLabels 3 1 paperDefaultReg < 0 := by
    rw [← hs0_eq_s3]
    exact hs0_lt
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin 4 ↦ localShapeScore bridgeGraph bridgeLabels j 1 paperDefaultReg) =
      localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]
      intro j _
      fin_cases j
      · exact le_rfl
      · change localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg ≤
          localShapeScore bridgeGraph bridgeLabels 1 1 paperDefaultReg
        linarith
      · change localShapeScore bridgeGraph bridgeLabels 0 1 paperDefaultReg ≤
          localShapeScore bridgeGraph bridgeLabels 2 1 paperDefaultReg
        linarith
      · exact hs0_eq_s3.le
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 4 ↦ localShapeScore bridgeGraph bridgeLabels j 1 paperDefaultReg) = 0 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      exact localShapeScore_nonpos _ _ _ _ _ hlam
    · rw [← hs1]
      exact Finset.le_sup'
        (f := fun j : Fin 4 ↦ localShapeScore bridgeGraph bridgeLabels j 1 paperDefaultReg)
        (Finset.mem_univ 1)
  have hnorm0 : normalizedShapeScore bridgeGraph bridgeLabels 1 paperDefaultReg 0 = 0 := by
    simp [normalizedShapeScore_def, minMaxNormalize_def, hinf, hsup]
  have hnorm3 : normalizedShapeScore bridgeGraph bridgeLabels 1 paperDefaultReg 3 = 0 := by
    simp [normalizedShapeScore_def, minMaxNormalize_def, hinf, hsup, hs0_eq_s3]
  have hnorm1 : normalizedShapeScore bridgeGraph bridgeLabels 1 paperDefaultReg 1 = 1 := by
    rw [normalizedShapeScore_def, minMaxNormalize_def]
    dsimp only
    rw [hinf, hsup, hs1]
    split_ifs
    simp [div_self (ne_of_lt hs0_lt)]
  have hnorm2 : normalizedShapeScore bridgeGraph bridgeLabels 1 paperDefaultReg 2 = 1 := by
    rw [normalizedShapeScore_def, minMaxNormalize_def]
    dsimp only
    rw [hinf, hsup, hs2]
    split_ifs
    simp [div_self (ne_of_lt hs0_lt)]
  have hT : lohiThreshold bridgeGraph bridgeLabels 1 paperDefaultReg = 1 := by
    rw [lohiThreshold_def, thirdQuartile_def]
    apply le_antisymm
    · refine empiricalQuantile_le_of_forall_le _ _ 1 fun i ↦ ?_
      rw [normalizedShapeScore_def]
      exact minMaxNormalize_le_one _ i
    · refine le_empiricalQuantile_of_card_lt_le _ _ 1 ?_
      have hfilt : (Finset.univ.filter
          (fun i : Fin 4 ↦ normalizedShapeScore bridgeGraph bridgeLabels 1 paperDefaultReg i < 1)) =
          {0, 3} := by
        ext i
        fin_cases i <;> simp [hnorm0, hnorm1, hnorm2, hnorm3]
      rw [hfilt]
      norm_num [Nat.le_floor_iff]
  have hVL : lowInfoVerts bridgeGraph bridgeLabels 1 paperDefaultReg = {0, 3} := by
    ext i
    fin_cases i <;> simp [hT, hnorm0, hnorm1, hnorm2, hnorm3]
  have hVH : highInfoVerts bridgeGraph bridgeLabels 1 paperDefaultReg = {1, 2} := by
    ext i
    fin_cases i <;> simp [hT, hnorm0, hnorm1, hnorm2, hnorm3]
  have hcov : partitionCoverage bridgeGraph bridgeLabels = 2 / 3 := by
    have hintra : intraClusterAdjPairs bridgeGraph bridgeLabels = 4 := by
      rw [intraClusterAdjPairs_def]
      decide
    have htot : totalAdjPairs bridgeGraph = 6 := by
      rw [totalAdjPairs_def]
      decide
    rw [partitionCoverage_def, hintra, htot]
    norm_num
  have hcond : cutConductance bridgeGraph {0, 3} = 1 := by
    have hcut : cutEdgeCount bridgeGraph {0, 3} = 2 := by
      rw [cutEdgeCount_def]
      decide
    have hvol1 : subsetVolume bridgeGraph {0, 3} = 2 := by
      rw [subsetVolume_def]
      decide
    have hvol2 : subsetVolume bridgeGraph ({0, 3} : Finset (Fin 4))ᶜ = 4 := by
      rw [subsetVolume_def]
      decide
    rw [cutConductance_def, hcut, hvol1, hvol2]
    norm_num
  exact ⟨hs1, hs2, hs0_lt, hs3_lt, hVL, hVH, hcov, hcond⟩

end WorkedNetworkWitness

end Papers.arxiv_2406_17144

end
