module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ThresholdCore
public import Papers.arxiv_2409_02660.Peierls
public import Papers.arxiv_2409_02660.ToomRemarks

import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Main Threshold Theorems, General-Depth Toom Presence, and Binary-Tree Isomorphism

Synthesizes the main theorems and structural identities from Sections 1.1, 1.2, 2.4, and 2.8 of
Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660v1`, `2024-09-04`) under standard Lean axioms:

1. **Golden-ratio and Pearl threshold identities** (`pearlCrit_lt_half`,
   `one_sub_pearlCrit_eq_inv_goldenRatio`, `pearlCrit_eq_inv_goldenRatio_sq`,
   `probAB_tendsto_pearlCrit`): $p^{\rm AB}_{\rm c} = \beta^{-2} < 1 / 2$,
   $1 - p^{\rm AB}_{\rm c} = \beta^{-1}$ for $\beta = \frac{1}{2}(1 + \sqrt{5})$, and
   $P^{\rm AB}_n(p^{\rm AB}_{\rm c}) \to p^{\rm AB}_{\rm c}$.
2. **Rigorous bounds on the critical thresholds** (`critAb_le_seven_eighths`, `critAb_lt_one`,
   `one_sixteenth_le_critaB`, `critaB_pos`, `critaB_lt_critAb`, `threshold_bounds`):
   $1 / 2 \le p^{\rm Ab}_{\rm c} \le 7 / 8$ and
   $1 / 16 \le p^{\rm aB}_{\rm c} \le \frac{1}{2}(3 - \sqrt{5})$, whence
   $0 < p^{\rm aB}_{\rm c} < p^{\rm Ab}_{\rm c} < 1$.
3. **Sharp phase transition and uniqueness** (`probAb_tendsto_zero_iff_real`,
   `probAb_tendsto_one_of_gt_real`, `probaB_tendsto_zero_of_lt_real`,
   `probaB_tendsto_one_iff_real`, `sharp_threshold`, `existsUnique_sharp_thresholds`).
4. **Asymptotic regime bounds for ${\rm ab}_n(p)$** (`bounds_small_large_probab`):
   $P^{\rm ab}_n(p) \to 0$ for $p < 1 / 64$ and $P^{\rm ab}_n(p) \to 1$ for $p > 15 / 16$.
5. **All-depth Toom-cycle presence** (`exists_present_toomCycle_ltimes_of_aliceWinning`,
   `exists_present_toomCycle_rtimes_of_aliceWinning`,
   `exists_present_toomCycle_treeGrid_truncate`, `exists_present_toomCycle_treeGridR_truncate'`,
   `exists_present_toomCycle_gridGrid_truncate`, `exists_present_toomCycle_gridGridR_truncate'`):
   Toom-cycle presence whenever Alice has a winning strategy at any depth $n \ge 1$ (even or odd).
6. **Outcome cardinalities and $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$**
   (`card_layer_binTreeGraph`, `card_layer_gridGraph`, `card_boundary_gameAB`,
   `card_boundary_gameAb`, `card_boundary_gameaB`, `card_boundary_gameab`, `treeTreeEquivBinTree`,
   `treeTreeEquivBinTree_root`, `treeTreeEquivBinTree_depth`, `treeTreeEquivBinTree_adj_iff`).

## Source correspondence

- `minmax.tex` (`arXiv:2409.02660v1`):
  - §1.1 Pearl's minimax threshold (`\eqref{Pearl}`, L354–362), outcome counts (L354, L364),
    Theorem `T:threshold` (`\label{T:threshold}`, L376–388), Proposition `P:bounds`
    (`\label{P:bounds}`, L401–403), and Proposition `P:ab` (`\label{P:ab}`, L413–421).
  - §1.2 Boundary product decomposition and $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$
    (L545–547).
  - §2.4 All-depth game-graphs (`\eqref{Abgr}`, L975–980) and Theorem `T:Toom`
    (`\label{T:Toom}`, L1051–1053).
  - §2.8 Proofs of Theorem `T:threshold` and Proposition `P:bounds` (L1459–1509).

## Formalization Notes

None in this module (see `ThresholdCore.lean` and `ToomRemarks.lean` for documented remarks).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

open Filter ProbabilityTheory

/-! ### Golden-Ratio and Pearl Threshold Identities (`minmax.tex` L354–362, `\eqref{Pearl}`) -/

/-- Pearl's binary-tree critical probability $p^{\rm AB}_{\rm c} = \frac{1}{2}(3 - \sqrt{5})$ is
strictly smaller than $1 / 2$. -/
theorem pearlCrit_lt_half : pearlCrit < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [pearlCrit_def]; linarith

/-- Complementary golden-ratio identity $1 - p^{\rm AB}_{\rm c} = \beta^{-1}$ for
$\beta = \frac{1}{2}(1 + \sqrt{5})$. -/
theorem one_sub_pearlCrit_eq_inv_goldenRatio :
    1 - pearlCrit = ((1 + Real.sqrt 5) / 2)⁻¹ := by
  have h5Pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hDenNe : 1 + Real.sqrt 5 ≠ 0 := by positivity
  have hSq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [pearlCrit_def, inv_div]; field_simp [hDenNe]; nlinarith [hSq]

/-- Golden-ratio square identity $p^{\rm AB}_{\rm c} = \beta^{-2}$ for
$\beta = \frac{1}{2}(1 + \sqrt{5})$. -/
theorem pearlCrit_eq_inv_goldenRatio_sq :
    pearlCrit = ((1 + Real.sqrt 5) / 2)⁻¹ ^ 2 := by
  rw [← one_sub_pearlCrit_eq_inv_goldenRatio, pearlCrit_def]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- At the critical parameter $p^{\rm AB}_{\rm c}$, Bob's winning probability $P^{\rm AB}_n$
converges to $p^{\rm AB}_{\rm c}$ as $n \to \infty$. -/
theorem probAB_tendsto_pearlCrit :
    Tendsto (fun n ↦ probAB n pearlCrit) atTop (nhds pearlCrit) := by
  simp only [probAB_eq_pearlCrit]; exact tendsto_const_nhds

/-! ### Bounds on the Critical Thresholds (`\label{P:bounds}`, `minmax.tex` L401–403, L1495,
L1508) -/

/-- Peierls upper bound $p^{\rm Ab}_{\rm c} \le 7 / 8$ on the critical threshold of
${\rm Ab}_n(p)$. -/
theorem critAb_le_seven_eighths : critAb ≤ 7 / 8 := by
  by_contra hGt; push Not at hGt
  have hLe1 : critAb ≤ 1 := critAb_le_one
  let p : unitInterval := ⟨(7 / 8 + critAb) / 2, by linarith, by linarith⟩
  have hpGt : 7 / 8 < (p : ℝ) := by change (7 : ℝ) / 8 < (7 / 8 + critAb) / 2; linarith
  have hpLt : (p : ℝ) < critAb := by change (7 / 8 + critAb) / 2 < critAb; linarith
  linarith [critAb_le_of_tendsto_one (probAb_tendsto_one_of_gt_seven_eighths hpGt)]

/-- Strict upper bound $p^{\rm Ab}_{\rm c} < 1$ on the critical threshold of ${\rm Ab}_n(p)$. -/
theorem critAb_lt_one : critAb < 1 :=
  critAb_le_seven_eighths.trans_lt (by norm_num)

/-- Peierls lower bound $1 / 16 \le p^{\rm aB}_{\rm c}$ on the critical threshold of
${\rm aB}_n(p)$. -/
theorem one_sixteenth_le_critaB : 1 / 16 ≤ critaB := by
  by_contra hLt; push Not at hLt
  have hGe0 : 0 ≤ critaB := critaB_nonneg
  let p : unitInterval := ⟨(critaB + 1 / 16) / 2, by linarith, by linarith⟩
  have hpLt : (p : ℝ) < 1 / 16 := by change (critaB + 1 / 16) / 2 < 1 / 16; linarith
  have hpGt : critaB < (p : ℝ) := by change critaB < (critaB + 1 / 16) / 2; linarith
  linarith [le_critaB_of_tendsto_zero (probaB_tendsto_zero_of_lt_one_sixteenth hpLt)]

/-- Strict positivity $0 < p^{\rm aB}_{\rm c}$ of the critical threshold of ${\rm aB}_n(p)$. -/
theorem critaB_pos : 0 < critaB :=
  lt_of_lt_of_le (by norm_num) one_sixteenth_le_critaB

/-- Strict separation $p^{\rm aB}_{\rm c} < p^{\rm Ab}_{\rm c}$ between the two critical
thresholds. -/
theorem critaB_lt_critAb : critaB < critAb :=
  (critaB_le_pearlCrit.trans_lt pearlCrit_lt_half).trans_le half_le_critAb

/-- Combined lower and upper bounds $1 / 2 \le p^{\rm Ab}_{\rm c} \le 7 / 8$ and
$1 / 16 \le p^{\rm aB}_{\rm c} \le \frac{1}{2}(3 - \sqrt{5})$ on the critical thresholds. -/
theorem threshold_bounds :
    (1 / 2 ≤ critAb ∧ critAb ≤ 7 / 8) ∧
      (1 / 16 ≤ critaB ∧ critaB ≤ (3 - Real.sqrt 5) / 2) :=
  ⟨⟨half_le_critAb, critAb_le_seven_eighths⟩,
    ⟨one_sixteenth_le_critaB, pearlCrit_def ▸ critaB_le_pearlCrit⟩⟩

/-! ### Sharp Threshold Theorem and Uniqueness (`\label{T:threshold}`, `minmax.tex` L376–388,
L1459–1509) -/

private lemma coe_projIcc_lt_iff {p c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (Set.projIcc 0 1 zero_le_one p : ℝ) < c ↔ p < c := by
  rw [Set.coe_projIcc]
  rcases le_total p 0 with hp0 | hp0
  · rw [min_eq_right (by linarith), max_eq_left hp0]
    exact ⟨fun _ ↦ hp0.trans_lt hc0, fun _ ↦ hc0⟩
  · rcases le_total p 1 with hp1 | hp1
    · rw [min_eq_right hp1, max_eq_right hp0]
    · rw [min_eq_left hp1, max_eq_right zero_le_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma lt_coe_projIcc_iff {p c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c < (Set.projIcc 0 1 zero_le_one p : ℝ) ↔ c < p := by
  rw [Set.coe_projIcc]
  rcases le_total p 0 with hp0 | hp0
  · rw [min_eq_right (by linarith), max_eq_left hp0]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rcases le_total p 1 with hp1 | hp1
    · rw [min_eq_right hp1, max_eq_right hp0]
    · rw [min_eq_left hp1, max_eq_right zero_le_one]
      exact ⟨fun _ ↦ hc1.trans_le hp1, fun _ ↦ hc1⟩

private lemma probAb_eq_coe_projIcc (n : ℕ) (p : ℝ) :
    probAb n p = probAb n (Set.projIcc 0 1 zero_le_one p : ℝ) := by
  rw [probAb_def, probAb_def, Set.projIcc_val]

private lemma probaB_eq_coe_projIcc (n : ℕ) (p : ℝ) :
    probaB n p = probaB n (Set.projIcc 0 1 zero_le_one p : ℝ) := by
  rw [probaB_def, probaB_def, Set.projIcc_val]

private lemma probab_eq_coe_projIcc (n : ℕ) (p : ℝ) :
    probab n p = probab n (Set.projIcc 0 1 zero_le_one p : ℝ) := by
  rw [probab_def, probab_def, Set.projIcc_val]

/-- For every real parameter $p \in \mathbb{R}$, $P^{\rm Ab}_n(p) \to 0$ as $n \to \infty$ if and
only if $p < p^{\rm Ab}_{\rm c}$. -/
theorem probAb_tendsto_zero_iff_real (p : ℝ) :
    Tendsto (fun n ↦ probAb n p) atTop (nhds 0) ↔ p < critAb := by
  simp only [probAb_eq_coe_projIcc _ p]
  exact (probAb_tendsto_zero_iff (Set.projIcc 0 1 zero_le_one p)).trans
    (coe_projIcc_lt_iff critAb_pos critAb_lt_one)

/-- For every real parameter $p > p^{\rm Ab}_{\rm c}$, $P^{\rm Ab}_n(p) \to 1$ as
$n \to \infty$. -/
theorem probAb_tendsto_one_of_gt_real {p : ℝ} (hp : critAb < p) :
    Tendsto (fun n ↦ probAb n p) atTop (nhds 1) := by
  simp only [probAb_eq_coe_projIcc _ p]
  exact probAb_tendsto_one_of_gt ((lt_coe_projIcc_iff critAb_pos critAb_lt_one).mpr hp)

/-- For every real parameter $p < p^{\rm aB}_{\rm c}$, $P^{\rm aB}_n(p) \to 0$ as
$n \to \infty$. -/
theorem probaB_tendsto_zero_of_lt_real {p : ℝ} (hp : p < critaB) :
    Tendsto (fun n ↦ probaB n p) atTop (nhds 0) := by
  simp only [probaB_eq_coe_projIcc _ p]
  exact probaB_tendsto_zero_of_lt ((coe_projIcc_lt_iff critaB_pos critaB_lt_one).mpr hp)

/-- For every real parameter $p \in \mathbb{R}$, $P^{\rm aB}_n(p) \to 1$ as $n \to \infty$ if and
only if $p^{\rm aB}_{\rm c} < p$. -/
theorem probaB_tendsto_one_iff_real (p : ℝ) :
    Tendsto (fun n ↦ probaB n p) atTop (nhds 1) ↔ critaB < p := by
  simp only [probaB_eq_coe_projIcc _ p]
  exact (probaB_tendsto_one_iff (Set.projIcc 0 1 zero_le_one p)).trans
    (lt_coe_projIcc_iff critaB_pos critaB_lt_one)

/-- Sharp threshold laws for the random games ${\rm Ab}_n(p)$ and ${\rm aB}_n(p)$ at the interior
critical constants $p^{\rm Ab}_{\rm c}, p^{\rm aB}_{\rm c} \in (0, 1)$. -/
theorem sharp_threshold :
    0 < critAb ∧ critAb < 1 ∧ 0 < critaB ∧ critaB < 1 ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (Tendsto (fun n ↦ probAb n p) atTop (nhds 0) ↔ p < critAb) ∧
      (critAb < p → Tendsto (fun n ↦ probAb n p) atTop (nhds 1))) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (p < critaB → Tendsto (fun n ↦ probaB n p) atTop (nhds 0)) ∧
      (Tendsto (fun n ↦ probaB n p) atTop (nhds 1) ↔ critaB < p)) :=
  ⟨critAb_pos, critAb_lt_one, critaB_pos, critaB_lt_one,
    fun p _ ↦ ⟨probAb_tendsto_zero_iff_real p, probAb_tendsto_one_of_gt_real⟩,
    fun p _ ↦ ⟨probaB_tendsto_zero_of_lt_real, probaB_tendsto_one_iff_real p⟩⟩

/-- Existence and uniqueness of the pair of sharp threshold constants in $(0, 1)^2$ for
${\rm Ab}_n(p)$ and ${\rm aB}_n(p)$. -/
theorem existsUnique_sharp_thresholds :
    ∃! pc : ℝ × ℝ,
      0 < pc.1 ∧ pc.1 < 1 ∧ 0 < pc.2 ∧ pc.2 < 1 ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        (Tendsto (fun n ↦ probAb n p) atTop (nhds 0) ↔ p < pc.1) ∧
        (pc.1 < p → Tendsto (fun n ↦ probAb n p) atTop (nhds 1))) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        (p < pc.2 → Tendsto (fun n ↦ probaB n p) atTop (nhds 0)) ∧
        (Tendsto (fun n ↦ probaB n p) atTop (nhds 1) ↔ pc.2 < p)) := by
  refine ⟨(critAb, critaB), sharp_threshold, ?_⟩
  rintro ⟨c₁, c₂⟩ ⟨hc₁0, hc₁1, hc₂0, hc₂1, hAb, haB⟩
  have hEq₁ : c₁ = critAb := by
    have h1 : ¬ c₁ < critAb := fun hLt ↦
      lt_irrefl c₁
        (((hAb c₁ ⟨hc₁0.le, hc₁1.le⟩).1).mp ((probAb_tendsto_zero_iff_real c₁).mpr hLt))
    have h2 : ¬ critAb < c₁ := fun hLt ↦
      lt_irrefl critAb ((probAb_tendsto_zero_iff_real critAb).mp
        (((hAb critAb ⟨critAb_pos.le, critAb_lt_one.le⟩).1).mpr hLt))
    exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  have hEq₂ : c₂ = critaB := by
    have h1 : ¬ critaB < c₂ := fun hLt ↦
      lt_irrefl c₂ (((haB c₂ ⟨hc₂0.le, hc₂1.le⟩).2).mp ((probaB_tendsto_one_iff_real c₂).mpr hLt))
    have h2 : ¬ c₂ < critaB := fun hLt ↦
      lt_irrefl critaB ((probaB_tendsto_one_iff_real critaB).mp
        (((haB critaB ⟨critaB_pos.le, critaB_lt_one.le⟩).2).mpr hLt))
    exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
  exact Prod.ext hEq₁ hEq₂

/-! ### Bounds for Small and Large Parameters in ${\rm ab}_n(p)$ (`\label{P:ab}`, `minmax.tex`
L413–421) -/

/-- Asymptotic winning-probability regimes for the lattice game ${\rm ab}_n(p)$:
$P^{\rm ab}_n(p) \to 0$ when $p < 1 / 64$ and $P^{\rm ab}_n(p) \to 1$ when $p > 15 / 16$. -/
theorem bounds_small_large_probab (p : ℝ) :
    (p < 1 / 64 → Tendsto (fun n ↦ probab n p) atTop (nhds 0)) ∧
      (15 / 16 < p → Tendsto (fun n ↦ probab n p) atTop (nhds 1)) := by
  simp only [probab_eq_coe_projIcc _ p]
  refine ⟨fun hp ↦ probab_tendsto_zero_of_lt_one_sixty_fourth
      ((coe_projIcc_lt_iff (by norm_num) (by norm_num)).mpr hp),
    fun hp ↦ probab_tendsto_one_of_gt_fifteen_sixteenths
      ((lt_coe_projIcc_iff (by norm_num) (by norm_num)).mpr hp)⟩

/-! ### All-Depth Toom-Cycle Presence (`\label{T:Toom}`, `\eqref{Abgr}`, `minmax.tex` L975–980,
L1051–1053) -/

/-- On any Alice-starts truncation $G_n(D_1 \ltimes \mathbb{N}^2)$ of depth $n \ge 1$ (even or
odd), if Alice has a winning strategy for outcome assignment $x$, then a Toom cycle is present in
$(G_n(D_1 \ltimes \mathbb{N}^2), x)$. -/
theorem exists_present_toomCycle_ltimes_of_aliceWinning {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    {x : ((D₁.ltimes gridGraph).truncateGraph n).boundary → Bool}
    (hWin : ∃ σ₁ : ((D₁.ltimes gridGraph).truncateGraph n).AliceStrategy,
      ∀ σ₂ : ((D₁.ltimes gridGraph).truncateGraph n).BobStrategy,
        x (((D₁.ltimes gridGraph).truncateGraph n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
      ψ.Present ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n) x := by
  let G := (D₁.ltimes gridGraph).truncateGraph n
  obtain ⟨σ₁, hσ₁⟩ := hWin
  obtain ⟨ψ, hSub⟩ := exists_toomCycle_ltimes_of_aliceStrategy D₁ hn σ₁
  refine ⟨ψ, (ψ.present_iff_forall_mem_boundarySet G (bobCoordLtimes D₁ n) x).mpr fun v hv ↦ ?_⟩
  obtain ⟨σ₂, rfl⟩ := G.mem_stratZeroSet_iff.mp (hSub v hv)
  exact hσ₁ σ₂

/-- On any Bob-starts truncation $G'_n(D_1 \rtimes \mathbb{N}^2)$ of depth $n \ge 1$ (even or
odd), if Alice has a winning strategy for outcome assignment $x$, then a Toom cycle is present in
$(G'_n(D_1 \rtimes \mathbb{N}^2), x)$. -/
theorem exists_present_toomCycle_rtimes_of_aliceWinning {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    {x : ((D₁.rtimes gridGraph).truncateGraph' n).boundary → Bool}
    (hWin : ∃ σ₁ : ((D₁.rtimes gridGraph).truncateGraph' n).AliceStrategy,
      ∀ σ₂ : ((D₁.rtimes gridGraph).truncateGraph' n).BobStrategy,
        x (((D₁.rtimes gridGraph).truncateGraph' n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
      ψ.Present ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n) x := by
  let G := (D₁.rtimes gridGraph).truncateGraph' n
  obtain ⟨σ₁, hσ₁⟩ := hWin
  obtain ⟨ψ, hSub⟩ := exists_toomCycle_rtimes_of_aliceStrategy D₁ hn σ₁
  refine ⟨ψ, (ψ.present_iff_forall_mem_boundarySet G (bobCoordRtimes D₁ n) x).mpr fun v hv ↦ ?_⟩
  obtain ⟨σ₂, rfl⟩ := G.mem_stratZeroSet_iff.mp (hSub v hv)
  exact hσ₁ σ₂

/-- If Alice has a winning strategy on $G_n(\mathbb{T} \ltimes \mathbb{N}^2)$ for any $n \ge 1$,
then a Toom cycle is present. -/
theorem exists_present_toomCycle_treeGrid_truncate {n : ℕ} (hn : 1 ≤ n)
    {x : (treeGrid.truncateGraph n).boundary → Bool}
    (hWin : ∃ σ₁ : (treeGrid.truncateGraph n).AliceStrategy,
      ∀ σ₂ : (treeGrid.truncateGraph n).BobStrategy,
        x ((treeGrid.truncateGraph n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle (treeGrid.truncateGraph n) (bobCoordLtimes binTreeGraph n),
      ψ.Present (treeGrid.truncateGraph n) (bobCoordLtimes binTreeGraph n) x :=
  exists_present_toomCycle_ltimes_of_aliceWinning binTreeGraph hn hWin

/-- If Alice has a winning strategy on $G'_n(\mathbb{T} \rtimes \mathbb{N}^2)$ for any $n \ge 1$,
then a Toom cycle is present. -/
theorem exists_present_toomCycle_treeGridR_truncate' {n : ℕ} (hn : 1 ≤ n)
    {x : (treeGridR.truncateGraph' n).boundary → Bool}
    (hWin : ∃ σ₁ : (treeGridR.truncateGraph' n).AliceStrategy,
      ∀ σ₂ : (treeGridR.truncateGraph' n).BobStrategy,
        x ((treeGridR.truncateGraph' n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle (treeGridR.truncateGraph' n) (bobCoordRtimes binTreeGraph n),
      ψ.Present (treeGridR.truncateGraph' n) (bobCoordRtimes binTreeGraph n) x :=
  exists_present_toomCycle_rtimes_of_aliceWinning binTreeGraph hn hWin

/-- If Alice has a winning strategy on $G_n(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ for any $n \ge 1$,
then a Toom cycle is present. -/
theorem exists_present_toomCycle_gridGrid_truncate {n : ℕ} (hn : 1 ≤ n)
    {x : (gridGrid.truncateGraph n).boundary → Bool}
    (hWin : ∃ σ₁ : (gridGrid.truncateGraph n).AliceStrategy,
      ∀ σ₂ : (gridGrid.truncateGraph n).BobStrategy,
        x ((gridGrid.truncateGraph n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle (gridGrid.truncateGraph n) (bobCoordLtimes gridGraph n),
      ψ.Present (gridGrid.truncateGraph n) (bobCoordLtimes gridGraph n) x :=
  exists_present_toomCycle_ltimes_of_aliceWinning gridGraph hn hWin

/-- If Alice has a winning strategy on $G'_n(\mathbb{N}^2 \rtimes \mathbb{N}^2)$ for any
$n \ge 1$, then a Toom cycle is present. -/
theorem exists_present_toomCycle_gridGridR_truncate' {n : ℕ} (hn : 1 ≤ n)
    {x : (gridGridR.truncateGraph' n).boundary → Bool}
    (hWin : ∃ σ₁ : (gridGridR.truncateGraph' n).AliceStrategy,
      ∀ σ₂ : (gridGridR.truncateGraph' n).BobStrategy,
        x ((gridGridR.truncateGraph' n).outcome σ₁ σ₂) = false) :
    ∃ ψ : ToomCycle (gridGridR.truncateGraph' n) (bobCoordRtimes gridGraph n),
      ψ.Present (gridGridR.truncateGraph' n) (bobCoordRtimes gridGraph n) x :=
  exists_present_toomCycle_rtimes_of_aliceWinning gridGraph hn hWin

/-! ### Outcome Cardinalities and $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$ (`minmax.tex`
L354, L364, L545–547) -/

private def binTreeLayerSuccEquiv (n : ℕ) :
    binTreeGraph.Layer (n + 1) ≃ Fin 2 × binTreeGraph.Layer n where
  toFun w :=
    have hne : w.1 ≠ [] := List.ne_nil_of_length_eq_add_one w.2
    (w.1.head hne, ⟨w.1.tail, by
      have hw := w.2; simp only [binTreeGraph_depth] at hw ⊢; rw [List.length_tail, hw]; omega⟩)
  invFun p := ⟨p.1 :: p.2.1, by
    have hw := p.2.2; simp only [binTreeGraph_depth, List.length_cons] at hw ⊢; omega⟩
  left_inv w := Subtype.ext (List.cons_head_tail (List.ne_nil_of_length_eq_add_one w.2))
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)

/-- Layer $n$ of the binary-word decision graph $\mathbb{T}$ has cardinality $2^n$. -/
theorem card_layer_binTreeGraph (n : ℕ) : Nat.card (binTreeGraph.Layer n) = 2 ^ n := by
  induction n with
  | zero =>
    let e : binTreeGraph.Layer 0 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨[], rfl⟩,
        fun ⟨w, hw⟩ ↦ Subtype.ext (List.eq_nil_of_length_eq_zero hw).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_unique, pow_zero]
  | succ k ih =>
    rw [Nat.card_congr (binTreeLayerSuccEquiv k), Nat.card_prod, Nat.card_fin, ih, pow_succ']

private def gridLayerEquivFin (n : ℕ) : gridGraph.Layer n ≃ Fin (n + 1) where
  toFun p := ⟨p.1.1, by have hp := p.2; simp only [gridGraph_depth] at hp; omega⟩
  invFun k := ⟨(k.1, n - k.1), by simp only [gridGraph_depth]; omega⟩
  left_inv p := by
    dsimp only; apply Subtype.ext; apply Prod.ext
    · rfl
    · have hp := p.2; simp only [gridGraph_depth] at hp; dsimp only; omega
  right_inv k := Fin.ext rfl

/-- Layer $n$ of the lattice decision graph $\mathbb{N}^2$ has cardinality $n + 1$. -/
theorem card_layer_gridGraph (n : ℕ) : Nat.card (gridGraph.Layer n) = n + 1 := by
  rw [Nat.card_congr (gridLayerEquivFin n), Nat.card_fin]

private lemma card_boundary_ltimes_even {α β : Type*} (D₁ : DecisionGraph α)
    (D₂ : DecisionGraph β) [IsDecisionGraph D₁] [IsDecisionGraph D₂] (n : ℕ) :
    Nat.card (((D₁.ltimes D₂).truncateGraph (2 * n)).boundary) =
      Nat.card (D₁.Layer n) * Nat.card (D₂.Layer n) := by
  rw [Nat.card_congr ((D₁.ltimes D₂).boundaryTruncateEquiv (2 * n)),
    Nat.card_congr (DecisionGraph.layerEvenLtimesEquiv D₁ D₂ n), Nat.card_prod]

/-- The game-graph $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$ of ${\rm AB}_n(p)$ has $2^{2n}$
boundary outcomes. -/
theorem card_boundary_gameAB (n : ℕ) : Nat.card (gameAB n).boundary = 2 ^ (2 * n) := by
  rw [gameAB_def]
  change Nat.card (((binTreeGraph.ltimes binTreeGraph).truncateGraph (2 * n)).boundary) = _
  rw [card_boundary_ltimes_even, card_layer_binTreeGraph, ← pow_add, two_mul]

/-- The game-graph $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ of ${\rm Ab}_n(p)$ has
$2^n (n + 1)$ boundary outcomes. -/
theorem card_boundary_gameAb (n : ℕ) : Nat.card (gameAb n).boundary = 2 ^ n * (n + 1) := by
  rw [gameAb_def]
  change Nat.card (((binTreeGraph.ltimes gridGraph).truncateGraph (2 * n)).boundary) = _
  rw [card_boundary_ltimes_even, card_layer_binTreeGraph, card_layer_gridGraph]

/-- The game-graph $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{T})$ of ${\rm aB}_n(p)$ has
$(n + 1) 2^n$ boundary outcomes. -/
theorem card_boundary_gameaB (n : ℕ) : Nat.card (gameaB n).boundary = (n + 1) * 2 ^ n := by
  rw [gameaB_def]
  change Nat.card (((gridGraph.ltimes binTreeGraph).truncateGraph (2 * n)).boundary) = _
  rw [card_boundary_ltimes_even, card_layer_gridGraph, card_layer_binTreeGraph]

/-- The game-graph $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ of ${\rm ab}_n(p)$ has
$(n + 1)^2 = (n + 1)(n + 1)$ boundary outcomes. -/
theorem card_boundary_gameab (n : ℕ) : Nat.card (gameab n).boundary = (n + 1) * (n + 1) := by
  rw [gameab_def]
  change Nat.card (((gridGraph.ltimes gridGraph).truncateGraph (2 * n)).boundary) = _
  rw [card_boundary_ltimes_even, card_layer_gridGraph]

private def interleaveWords : List (Fin 2) → List (Fin 2) → List (Fin 2)
  | [], _ => []
  | c :: _, [] => [c]
  | c :: cs, d :: ds => c :: d :: interleaveWords cs ds

private def deinterleaveWord : List (Fin 2) → List (Fin 2) × List (Fin 2)
  | [] => ([], [])
  | [c] => ([c], [])
  | c :: d :: rest => (c :: (deinterleaveWord rest).1, d :: (deinterleaveWord rest).2)

private lemma deinterleaveWord_lengths :
    ∀ w : List (Fin 2),
      (deinterleaveWord w).1.length = (deinterleaveWord w).2.length ∨
        (deinterleaveWord w).1.length = (deinterleaveWord w).2.length + 1
  | [] => Or.inl rfl
  | [_] => Or.inr rfl
  | _ :: _ :: rest =>
      (deinterleaveWord_lengths rest).imp (by simp [deinterleaveWord])
        (by simp [deinterleaveWord])

private lemma interleaveWords_deinterleaveWord :
    ∀ w : List (Fin 2), interleaveWords (deinterleaveWord w).1 (deinterleaveWord w).2 = w
  | [] | [_] => rfl
  | _ :: _ :: rest => by
      simp only [deinterleaveWord, interleaveWords, interleaveWords_deinterleaveWord rest]

private lemma deinterleaveWord_interleaveWords :
    ∀ (a b : List (Fin 2)),
      (a.length = b.length ∨ a.length = b.length + 1) →
        deinterleaveWord (interleaveWords a b) = (a, b) ∧
          (interleaveWords a b).length = a.length + b.length
  | [], b, h => by
      simp only [List.length_nil] at h
      obtain rfl := List.eq_nil_of_length_eq_zero (l := b) (by omega); exact ⟨rfl, rfl⟩
  | _ :: cs, [], h => by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl := List.eq_nil_of_length_eq_zero (l := cs) (by omega); exact ⟨rfl, rfl⟩
  | _ :: cs, _ :: ds, h => by
      simp only [List.length_cons] at h
      obtain ⟨hDe, hLen⟩ := deinterleaveWord_interleaveWords cs ds (by omega)
      exact ⟨by simp [interleaveWords, deinterleaveWord, hDe],
        by simp only [interleaveWords, List.length_cons, hLen]; omega⟩

private lemma interleaveWords_append_left :
    ∀ (a b : List (Fin 2)) (k : Fin 2),
      a.length = b.length → interleaveWords (a ++ [k]) b = interleaveWords a b ++ [k]
  | [], b, _, h => by
      simp only [List.length_nil] at h
      obtain rfl := List.eq_nil_of_length_eq_zero h.symm; rfl
  | _ :: _, [], _, h => by simp at h
  | _ :: cs, _ :: ds, k, h => by
      simp only [List.length_cons] at h
      simp only [List.cons_append, interleaveWords,
        interleaveWords_append_left cs ds k (by omega)]

private lemma interleaveWords_append_right :
    ∀ (a b : List (Fin 2)) (k : Fin 2),
      a.length = b.length + 1 → interleaveWords a (b ++ [k]) = interleaveWords a b ++ [k]
  | [], _, _, h => by simp at h
  | _ :: cs, [], _, h => by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl := List.eq_nil_of_length_eq_zero (l := cs) (by omega); rfl
  | _ :: cs, _ :: ds, k, h => by
      simp only [List.length_cons] at h
      simp only [List.cons_append, interleaveWords,
        interleaveWords_append_right cs ds k (by omega)]

/-- Canonical bijection between vertices of the semidirect product $\mathbb{T} \ltimes \mathbb{T}$
and binary words in $\mathbb{T}$, interleaving Alice's and Bob's move sequences. -/
def treeTreeEquivBinTree :
    DecisionGraph.LtimesVert binTreeGraph binTreeGraph ≃ List (Fin 2) where
  toFun v := interleaveWords v.1.1 v.1.2
  invFun w := ⟨deinterleaveWord w, by
    simpa only [binTreeGraph_depth] using deinterleaveWord_lengths w⟩
  left_inv v := Subtype.ext ((deinterleaveWord_interleaveWords v.1.1 v.1.2 (by
    simpa only [binTreeGraph_depth] using v.2)).1)
  right_inv w := interleaveWords_deinterleaveWord w

/-- `treeTreeEquivBinTree` maps the root of $\mathbb{T} \ltimes \mathbb{T}$ to the root `[]` of
$\mathbb{T}$. -/
theorem treeTreeEquivBinTree_root :
    treeTreeEquivBinTree treeTree.root = binTreeGraph.root := by rfl

/-- Word length of `treeTreeEquivBinTree v` equals the sum of Alice's and Bob's move counts. -/
@[simp] theorem treeTreeEquivBinTree_length
    (v : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    (treeTreeEquivBinTree v).length = v.1.1.length + v.1.2.length :=
  (deinterleaveWord_interleaveWords v.1.1 v.1.2 (by
    simpa only [binTreeGraph_depth] using v.2)).2

/-- `treeTreeEquivBinTree` preserves vertex depth. -/
theorem treeTreeEquivBinTree_depth
    (v : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    binTreeGraph.depth (treeTreeEquivBinTree v) = treeTree.depth v := by
  simp only [binTreeGraph_depth, treeTree_depth, treeTreeEquivBinTree_length]

/-- `treeTreeEquivBinTree` preserves and reflects directed edges, exhibiting the decision-graph
isomorphism $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$. -/
theorem treeTreeEquivBinTree_adj_iff
    (v w : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    binTreeGraph.graph.Adj (treeTreeEquivBinTree v) (treeTreeEquivBinTree w) ↔
      treeTree.graph.Adj v w := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (by simpa only [binTreeGraph_depth] using v.2 :
        v.1.1.length = v.1.2.length ∨ v.1.1.length = v.1.2.length + 1) with hEq | hSucc
    · let w' : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
        ⟨(v.1.1 ++ [k], v.1.2), Or.inr (by simp [hEq])⟩
      have hw'Eq : treeTreeEquivBinTree w' = treeTreeEquivBinTree w :=
        (interleaveWords_append_left v.1.1 v.1.2 k hEq).trans hk.symm
      rw [← treeTreeEquivBinTree.injective hw'Eq, treeTree_def, DecisionGraph.ltimes_adj]
      exact Or.inl ⟨by simp [hEq], ⟨k, rfl⟩, rfl⟩
    · let w' : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
        ⟨(v.1.1, v.1.2 ++ [k]), Or.inl (by simp [hSucc])⟩
      have hw'Eq : treeTreeEquivBinTree w' = treeTreeEquivBinTree w :=
        (interleaveWords_append_right v.1.1 v.1.2 k hSucc).trans hk.symm
      rw [← treeTreeEquivBinTree.injective hw'Eq, treeTree_def, DecisionGraph.ltimes_adj]
      exact Or.inr ⟨by simp [hSucc], rfl, ⟨k, rfl⟩⟩
  · intro hAdj
    rw [treeTree_def, DecisionGraph.ltimes_adj] at hAdj
    rcases hAdj with ⟨hEq, ⟨k, hk⟩, hSnd⟩ | ⟨hSucc, hFst, ⟨k, hk⟩⟩
    · simp only [binTreeGraph_depth] at hEq
      exact ⟨k, by
        change interleaveWords w.1.1 w.1.2 = interleaveWords v.1.1 v.1.2 ++ [k]
        rw [hk, ← hSnd, interleaveWords_append_left v.1.1 v.1.2 k hEq]⟩
    · simp only [binTreeGraph_depth] at hSucc
      exact ⟨k, by
        change interleaveWords w.1.1 w.1.2 = interleaveWords v.1.1 v.1.2 ++ [k]
        rw [← hFst, hk, interleaveWords_append_right v.1.1 v.1.2 k hSucc]⟩

end Papers.arxiv_2409_02660
