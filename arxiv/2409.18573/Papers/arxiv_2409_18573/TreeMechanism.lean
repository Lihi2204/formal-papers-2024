module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.TreeCovering
public import Papers.arxiv_2409_18573.SimpleMechanisms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Uniform Tree-Based Approximate CDF Mechanism and Differential Privacy

This module formalizes the level-uniform tree-based mechanism
$\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$, the
height-1 specialization remark (`l2-opt.tex:50`), per-level $\ell_1$-sensitivity, and Proposition
IV.1 (`l2-opt.tex:57-59`) from Section IV.1 (`l2-opt.tex`) of
Rameshwar, Tandon, and Sharma (`arXiv:2409.18573`) under standard Lean axioms:

1. **Noisy node counts and post-processing (Definition IV.1)**: `treeNonRootNoisyCounts`,
   `extendRootCount`, `treeNoisyCounts`, `treeCDFPostProcess`, and `treeCDFMechanism`.
2. **Height-1 equivalence with `F^{hist}`**: `treeCDFMechanism_height_one_eq` and
   `treeCDFMechanism_height_one_eq_histCDFMechanism` showing that for $h = 1$ ($m = 2$) and
   $n_0 = K$, $\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$ recovers the
   histogram-based CDF mechanism $\mathbf{F}^{\mathrm{hist}}$ of Section III.
3. **Differential privacy (Proposition IV.1)**: per-level $\ell_1$-sensitivity bound
   `treeLevel_l1_dist_le_two`, composition `treeNonRootNoisyCounts_isDifferentiallyPrivate`, and
   post-processing `treeCDFMechanism_isDifferentiallyPrivate` establishing $(\varepsilon, 0)$-DP
   whenever $\varepsilon_r > 0$ and $\sum_r \varepsilon_r = \varepsilon$.

## Main declarations

- `Papers.arxiv_2409_18573.NonRootNode`, `Papers.arxiv_2409_18573.nonRootLevel`:
  non-root nodes of $\mathcal{T}_m$ and their level index in $\mathrm{Fin}\,h$.
- `Papers.arxiv_2409_18573.treeNonRootNoisyCounts`, `Papers.arxiv_2409_18573.extendRootCount`,
  `Papers.arxiv_2409_18573.treeNoisyCounts`, `Papers.arxiv_2409_18573.treeCDFPostProcess`,
  `Papers.arxiv_2409_18573.treeCDFMechanism`:
  Definition IV.1.
- `Papers.arxiv_2409_18573.treeCDFMechanism_height_one_eq`,
  `Papers.arxiv_2409_18573.treeCDFMechanism_height_one_eq_histCDFMechanism`:
  height-1 remark (`l2-opt.tex:50`).
- `Papers.arxiv_2409_18573.treeLevel_l1_dist_le_two`,
  `Papers.arxiv_2409_18573.treeNonRootNoisyCounts_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.treeCDFMechanism_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.treeCDFMechanism_isDifferentiallyPrivate_inInterval`:
  Proposition IV.1 (`l2-opt.tex:57-59`).

## Source correspondence

From `l2-opt.tex` (Section IV.1,
`arXiv:2409.18573`):

- Definition IV.1 (`\label{def:cdftree}`, `\eqref{eq:mchi}`–`\eqref{eq:cdfcompute}`):
  `treeNonRootNoisyCounts`, `treeNoisyCounts`, `treeCDFPostProcess`, `treeCDFMechanism`.
- Height-1 remark (`l2-opt.tex:50`): `treeCDFMechanism_height_one_eq`,
  `treeCDFMechanism_height_one_eq_histCDFMechanism`.
- Proposition IV.1 (`l2-opt.tex:57-59`): `treeLevel_l1_dist_le_two`,
  `treeNonRootNoisyCounts_isDifferentiallyPrivate`, `treeCDFMechanism_isDifferentiallyPrivate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

section TreeMechanism

/-- Non-root nodes $u \in \mathcal{T}_m$ (levels $1 \le i \le h$). -/
abbrev NonRootNode (h : ℕ) (n : Fin h → ℕ) :=
  {u : TreeNode h n // u.1.1 ≠ 0}

/-- Level index in $\mathrm{Fin}\,h$ of a non-root node $u$ (sending level $i \in \{1, \dots, h\}$
to $i - 1 \in \mathrm{Fin}\,h$). -/
def nonRootLevel {h : ℕ} {n : Fin h → ℕ} (u : NonRootNode h n) : Fin h :=
  ⟨u.1.1.1 - 1, by have := u.1.1.2; have := u.2; omega⟩

/-- Unfolding formula for `nonRootLevel`. -/
lemma nonRootLevel_def {h : ℕ} {n : Fin h → ℕ} (u : NonRootNode h n) :
    nonRootLevel u = ⟨u.1.1.1 - 1, by have := u.1.1.2; have := u.2; omega⟩ := rfl

/-- Product Laplace noise law on non-root nodes (`\eqref{eq:mchi}`): each non-root node $u$ at
level $r = \mathrm{nonRootLevel}(u)$ receives independent
$\mathrm{Lap}(\chi(u), 2 / \varepsilon_r)$ noise. -/
noncomputable def treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) (ε : Fin h → ℝ) (x : Fin N → ℝ) : Measure (NonRootNode h n → ℝ) :=
  Measure.pi fun u : NonRootNode h n ↦
    TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u))

/-- Unfolding formula for `treeNonRootNoisyCounts`. -/
lemma treeNonRootNoisyCounts_def {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) (ε : Fin h → ℝ) (x : Fin N → ℝ) :
    treeNonRootNoisyCounts (N := N) (n := n) a b ε x =
      Measure.pi fun u : NonRootNode h n ↦
        TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) := rfl

/-- Extend a non-root count vector $z : \mathrm{NonRootNode}\,h\,n \to \mathbb{R}$ to all nodes
of $\mathcal{T}_m$ by assigning the publicly known sample size $N$ to the root node $v_1$. -/
def extendRootCount {N h : ℕ} {n : Fin h → ℕ} (z : NonRootNode h n → ℝ)
    (u : TreeNode h n) : ℝ :=
  if hu : u.1.1 = 0 then (N : ℝ) else z ⟨u, hu⟩

/-- Unfolding formula for `extendRootCount`. -/
lemma extendRootCount_def {N h : ℕ} {n : Fin h → ℕ} (z : NonRootNode h n → ℝ)
    (u : TreeNode h n) :
    extendRootCount (N := N) z u = if hu : u.1.1 = 0 then (N : ℝ) else z ⟨u, hu⟩ := rfl

/-- Measurability of `extendRootCount`. -/
lemma measurable_extendRootCount {N h : ℕ} {n : Fin h → ℕ} :
    Measurable (extendRootCount (N := N) (h := h) (n := n)) := by
  refine Measurable.of_eval fun u ↦ ?_
  by_cases hu : u.1.1 = 0
  · simp only [extendRootCount_def, hu, ↓reduceDIte]
    exact measurable_const
  · simp only [extendRootCount_def, hu, ↓reduceDIte]
    exact measurable_pi_apply (⟨u, hu⟩ : NonRootNode h n)

/-- Joint distribution $M_{\chi}^{\mathrm{Lap}}(\mathcal{D})$ of noisy node counts across all
nodes of $\mathcal{T}_m$ (`\eqref{eq:mchilap}`), with
$M_{\chi(v_1)}^{\mathrm{Lap}}(\mathcal{D}) = N$ at the root and
$M_{\chi(u)}^{\mathrm{Lap}}(\mathcal{D}) = \chi(u) + Z_u$ at non-root nodes. -/
noncomputable def treeNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) (ε : Fin h → ℝ) (x : Fin N → ℝ) : Measure (TreeNode h n → ℝ) :=
  (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (extendRootCount (N := N))

/-- Unfolding formula for `treeNoisyCounts`. -/
lemma treeNoisyCounts_def {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) (ε : Fin h → ℝ) (x : Fin N → ℝ) :
    treeNoisyCounts (N := N) (n := n) a b ε x =
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (extendRootCount (N := N)) := rfl

/-- Post-processing map transforming noisy node counts into a length-$K$ approximate CDF vector
via greedy coverings (`\eqref{eq:cdfcompute}`). -/
noncomputable def treeCDFPostProcess {N h K : ℕ} {n : Fin h → ℕ}
    (hProd : ∏ r : Fin h, n r = K) (val : TreeNode h n → ℝ) : Fin K → ℝ :=
  fun j ↦
    let v := (leafEquiv.trans (finCongr hProd)).symm j
    (∑ u ∈ greedyCovering v, val u) / (N : ℝ)

/-- Unfolding formula for `treeCDFPostProcess`. -/
lemma treeCDFPostProcess_def {N h K : ℕ} {n : Fin h → ℕ}
    (hProd : ∏ r : Fin h, n r = K) (val : TreeNode h n → ℝ) :
    treeCDFPostProcess (N := N) hProd val =
      fun j ↦
        let v := (leafEquiv.trans (finCongr hProd)).symm j
        (∑ u ∈ greedyCovering v, val u) / (N : ℝ) := rfl

/-- Applied characterization of `treeCDFPostProcess`. -/
@[simp] lemma treeCDFPostProcess_apply {N h K : ℕ} {n : Fin h → ℕ}
    (hProd : ∏ r : Fin h, n r = K) (val : TreeNode h n → ℝ) (j : Fin K) :
    treeCDFPostProcess (N := N) hProd val j =
      (∑ u ∈ greedyCovering ((leafEquiv.trans (finCongr hProd)).symm j), val u) / (N : ℝ) := rfl

/-- Measurability of `treeCDFPostProcess`. -/
lemma measurable_treeCDFPostProcess {N h K : ℕ} {n : Fin h → ℕ}
    (hProd : ∏ r : Fin h, n r = K) :
    Measurable (treeCDFPostProcess (N := N) hProd) := by
  refine Measurable.of_eval fun j ↦ ?_
  simp only [treeCDFPostProcess_apply]
  exact (Finset.measurable_fun_sum _ fun u _ ↦ measurable_pi_apply u).div_const _

/-- The level-uniform tree-based mechanism
$\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$ for differentially private
approximate CDF release. -/
noncomputable def treeCDFMechanism {N K : ℕ} (a b : ℝ) (h : ℕ) (n : Fin h → ℕ)
    (hProd : ∏ r : Fin h, n r = K) (ε : Fin h → ℝ) (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (treeNoisyCounts (N := N) (n := n) a b ε x).map (treeCDFPostProcess (N := N) hProd)

/-- Unfolding formula for `treeCDFMechanism`. -/
lemma treeCDFMechanism_def {N K : ℕ} (a b : ℝ) (h : ℕ) (n : Fin h → ℕ)
    (hProd : ∏ r : Fin h, n r = K) (ε : Fin h → ℝ) (x : Fin N → ℝ) :
    treeCDFMechanism a b h n hProd ε x =
      (treeNoisyCounts (N := N) (n := n) a b ε x).map (treeCDFPostProcess (N := N) hProd) := rfl

/-- `treeNonRootNoisyCounts` is a probability measure whenever all level budgets are positive. -/
theorem isProbabilityMeasure_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ) :
    IsProbabilityMeasure (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) := by
  have _ : ∀ u : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u))) :=
    fun u ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
      (div_pos two_pos (hε (nonRootLevel u))) _
  rw [treeNonRootNoisyCounts_def]
  infer_instance

/-- `treeNoisyCounts` is a probability measure whenever all level privacy budgets are positive. -/
theorem isProbabilityMeasure_treeNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ) :
    IsProbabilityMeasure (treeNoisyCounts (N := N) (n := n) a b ε x) := by
  have _ : IsProbabilityMeasure (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) :=
    isProbabilityMeasure_treeNonRootNoisyCounts a b hε x
  rw [treeNoisyCounts_def,
    Measure.isProbabilityMeasure_map_iff measurable_extendRootCount.aemeasurable]
  infer_instance

/-- `treeCDFMechanism` is a probability measure whenever all level privacy budgets are positive. -/
theorem isProbabilityMeasure_treeCDFMechanism {N K : ℕ} (a b : ℝ) (h : ℕ) (n : Fin h → ℕ)
    (hProd : ∏ r : Fin h, n r = K) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ) :
    IsProbabilityMeasure (treeCDFMechanism a b h n hProd ε x) := by
  have _ : IsProbabilityMeasure (treeNoisyCounts (N := N) (n := n) a b ε x) :=
    isProbabilityMeasure_treeNoisyCounts a b hε x
  rw [treeCDFMechanism_def,
    Measure.isProbabilityMeasure_map_iff (measurable_treeCDFPostProcess hProd).aemeasurable]
  infer_instance

/-- Remark (`l2-opt.tex:50`, subtype form): for height $h = 1$ ($m = 2$), $n_0 = K$, and
$\varepsilon_0 > 0$, the tree-based CDF mechanism
$\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}(\mathcal{D})$ coincides with
adding i.i.d. $\mathrm{Lap}(2/\varepsilon_0)$ noise to the first $K - 1$ bin counts and taking
prefix sums normalized by $N$. -/
theorem treeCDFMechanism_height_one_eq {N K : ℕ} (hK : 0 < K) (a b : ℝ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (x : Fin N → ℝ) :
    treeCDFMechanism (K := K) a b 1 (fun _ : Fin 1 ↦ K) (by simp) (fun _ : Fin 1 ↦ ε₀) x =
      (laplacePiMeasure
        (fun j : {j : Fin K // j.1 < K - 1} ↦ binCount a b K x j.1) (2 / ε₀)).map
        (fun z (j : Fin K) ↦
          if j.1 < K - 1 then
            (∑ r ∈ Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1), z r) /
              (N : ℝ)
          else (N : ℝ) / (N : ℝ)) := by
  classical
  let n1 : Fin 1 → ℕ := fun _ ↦ K
  have hn1 : ∀ r : Fin 1, 0 < n1 r := fun _ ↦ hK
  have hProd : ∏ r : Fin 1, n1 r = K := by simp [n1]
  have hb : 0 < 2 / ε₀ := div_pos two_pos hε₀
  have _ : ∀ j : Fin K,
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (binCount a b K x j) (2 / ε₀)) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  let nodeEquiv : NonRootNode 1 n1 ≃ Fin K :=
    { toFun := fun u ↦
        have hlvl : u.1.1.1 = 1 := by
          have hi2 := u.1.1.2; have hu0 := u.2; omega
        u.1.2 ⟨0, by omega⟩
      invFun := fun j ↦
        ⟨⟨⟨1, by decide⟩, fun _ ↦ j⟩, by simp⟩
      left_inv := fun u ↦ by
        rcases u with ⟨⟨i, f⟩, hu⟩
        have hlvl : i.1 = 1 := by
          have hi2 : i.1 < 2 := i.2
          have hu0 : i.1 ≠ 0 := hu
          omega
        have hi : i = ⟨1, by decide⟩ := Fin.ext hlvl
        subst hi
        ext
        · rfl
        · simp only [heq_eq_eq]
          funext r
          have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by have hr2 : r.1 < 1 := r.2; omega)
          subst hr0
          rfl
      right_inv := fun _ ↦ rfl }
  have hcount : ∀ u : NonRootNode 1 n1,
      nodeCount a b u.1 x = binCount a b K x (nodeEquiv u) := by
    intro u
    rcases u with ⟨⟨i, f⟩, hu⟩
    have hlvl : i.1 = 1 := by
      have hi2 : i.1 < 2 := i.2
      have hu0 : i.1 ≠ 0 := hu
      omega
    have hi : i = ⟨1, by decide⟩ := Fin.ext hlvl
    subst hi
    rw [nodeCount_def, binCount_def]
    congr 2
    rw [nodeInterval_def, binInterval_def]
    have hidx : (nodeLevelEquiv (⟨1, by decide⟩ : Fin 2) f).1 = (f ⟨0, by decide⟩).1 := by
      change (mixedRadixEquiv 1 _ f).1 = (f ⟨0, zero_lt_one⟩).1
      exact mixedRadixEquiv_one_val _ f
    have hP : levelProd n1 1 (le_refl 1) = K := by simp [levelProd_def, n1]
    rw [hidx, hP]
    rfl
  have hpi_eq :
      treeNonRootNoisyCounts (N := N) (n := n1) a b (fun _ : Fin 1 ↦ ε₀) x =
        (laplacePiMeasure (fun j : Fin K ↦ binCount a b K x j) (2 / ε₀)).map
          (fun w (u : NonRootNode 1 n1) ↦ w (nodeEquiv u)) := by
    rw [treeNonRootNoisyCounts_def, laplacePiMeasure_def]
    simp_rw [hcount]
    have h1 :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (α := fun _ : NonRootNode 1 n1 ↦ ℝ)
        (μ := fun u : NonRootNode 1 n1 ↦
          TauCeti.Probability.laplaceMeasure (binCount a b K x (nodeEquiv u)) (2 / ε₀))
        nodeEquiv.symm).map_eq
    have h2 :
        (fun j : Fin K ↦
          TauCeti.Probability.laplaceMeasure (binCount a b K x (nodeEquiv (nodeEquiv.symm j)))
            (2 / ε₀)) =
          (fun j : Fin K ↦
            TauCeti.Probability.laplaceMeasure (binCount a b K x j) (2 / ε₀)) := by
      funext j; rw [nodeEquiv.apply_symm_apply]
    have hfn :
        (MeasurableEquiv.piCongrLeft (fun _ : NonRootNode 1 n1 ↦ ℝ) nodeEquiv.symm :
          (Fin K → ℝ) → (NonRootNode 1 n1 → ℝ)) =
          fun w u ↦ w (nodeEquiv u) := by
      funext w u
      simpa using
        (MeasurableEquiv.piCongrLeft_apply_apply nodeEquiv.symm (β := fun _ ↦ ℝ) w (nodeEquiv u))
    rw [h2, hfn] at h1
    exact h1.symm
  have hrestrict :
      (laplacePiMeasure (fun j : {j : Fin K // j.1 < K - 1} ↦ binCount a b K x j.1) (2 / ε₀)) =
        (laplacePiMeasure (fun j : Fin K ↦ binCount a b K x j) (2 / ε₀)).map
          (fun w (j : {j : Fin K // j.1 < K - 1}) ↦ w j.1) := by
    rw [laplacePiMeasure_def, laplacePiMeasure_def]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
      (MeasurableSet.univ_pi hs)]
    have hpre :
        ((fun (w : Fin K → ℝ) (j : {j : Fin K // j.1 < K - 1}) ↦ w j.1) ⁻¹'
          Set.univ.pi s) =
          Set.univ.pi (fun j : Fin K ↦ if hj : j.1 < K - 1 then s ⟨j, hj⟩ else Set.univ) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Subtype.forall]
      constructor
      · intro h j
        by_cases hj : j.1 < K - 1
        · simp [hj, h j hj]
        · simp [hj]
      · intro h j hj
        simpa [hj] using h j
    rw [hpre, Measure.pi_pi]
    have hlast_mem : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K) ∈ Finset.univ :=
      Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hlast_mem]
    have hlast_val :
        TauCeti.Probability.laplaceMeasure
          (binCount a b K x ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) (2 / ε₀)
          (if hj : (K - 1) < K - 1 then s ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, hj⟩
           else Set.univ) = 1 := by
      simp
    rw [hlast_val, one_mul]
    symm
    refine Finset.prod_bij
      (fun (j : {j : Fin K // j.1 < K - 1}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ by
          have hval : j.1.1 = K - 1 := congrArg Fin.val hEq
          have hj2 : j.1.1 < K - 1 := j.2
          omega,
         Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ hEq ↦ Subtype.ext hEq)
      (fun j hj ↦ by
        have hj_ne : j.1 ≠ K - 1 := fun hEq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hEq)
        have hj_lt : j.1 < K - 1 := by have := j.2; omega
        exact ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.2])
  have hmeas_w_to_u : Measurable (fun w : Fin K → ℝ ↦ fun u : NonRootNode 1 n1 ↦ w (nodeEquiv u)) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (nodeEquiv u)
  have hmeas_w_to_sub :
      Measurable (fun w : Fin K → ℝ ↦ fun j : {j : Fin K // j.1 < K - 1} ↦ w j.1) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  have hmeas_out :
      Measurable (fun (z : {j : Fin K // j.1 < K - 1} → ℝ) (j : Fin K) ↦
        if j.1 < K - 1 then
          (∑ r ∈ Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1), z r) /
            (N : ℝ)
        else (N : ℝ) / (N : ℝ)) := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j.1 < K - 1
    · simp only [hj, ↓reduceIte]
      exact (Finset.measurable_fun_sum _ fun r _ ↦ measurable_pi_apply r).div_const _
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  rw [treeCDFMechanism_def, treeNoisyCounts_def]
  change ((treeNonRootNoisyCounts (N := N) (n := n1) a b (fun _ : Fin 1 ↦ ε₀) x).map
    (extendRootCount (N := N))).map (treeCDFPostProcess (N := N) hProd) = _
  rw [hpi_eq, Measure.map_map measurable_extendRootCount hmeas_w_to_u,
    Measure.map_map (measurable_treeCDFPostProcess hProd)
      (measurable_extendRootCount.comp hmeas_w_to_u),
    hrestrict, Measure.map_map hmeas_out hmeas_w_to_sub]
  congr 1
  funext w j
  dsimp only [Function.comp_apply, treeCDFPostProcess_apply]
  set v : TreeLeaf 1 n1 := (leafEquiv.trans (finCongr hProd)).symm j
  have hv0 : (v ⟨0, by decide⟩).1 = j.1 := by
    have h1 : (leafEquiv v).1 = j.1 :=
      congrArg Fin.val ((leafEquiv.trans (finCongr hProd)).apply_symm_apply j)
    rw [leafEquiv_def, mixedRadixEquiv_one_val] at h1
    exact h1
  rcases greedyCovering_eq_explicit hn1 v with ⟨hLast, hCov⟩ | ⟨hNotLast, hCov⟩
  · have hj_last : ¬ (j.1 < K - 1) := by
      have h0 : (v ⟨0, by decide⟩).1 + 1 = K := hLast ⟨0, by decide⟩
      omega
    simp only [hCov, Finset.sum_singleton, extendRootCount_def, rootNode_def, ↓reduceDIte,
      hj_last, ↓reduceIte]
  · have hτ0 : lastNonMaxIndex v hNotLast = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hj_lt : j.1 < K - 1 := by
      have hlt0 := lastNonMaxIndex_lt v hNotLast
      rw [hτ0] at hlt0
      change (v ⟨0, by decide⟩).1 + 1 < K at hlt0
      omega
    simp only [hj_lt, ↓reduceIte]
    rw [hCov, hτ0]
    have hsnoc_ext : ∀ c : Fin K,
        (extendPrefixNode v ⟨0, by decide⟩ c).2 (Fin.last 0) = c := by
      intro c
      simp only [extendPrefixNode_def, childNode_def]
      exact @Fin.snoc_last 0 (fun _ : Fin 1 ↦ Fin K) c (leafPrefix v 0 (Nat.zero_le 1))
    have hext_eq : ∀ c : Fin K, extendPrefixNode v ⟨0, by decide⟩ c = (nodeEquiv.symm c).1 := by
      intro c
      ext
      · rfl
      · refine heq_of_eq (funext fun s : Fin 1 ↦ ?_)
        have hs0 : s = Fin.last 0 := Fin.ext (by have : s.1 < 1 := s.2; omega)
        rw [hs0]
        exact hsnoc_ext c
    have hdisj :
        Disjoint
          (Finset.univ.biUnion fun r : Fin 1 ↦
            if r ≤ ⟨0, by decide⟩ then
              (Finset.univ.filter fun c : Fin (n1 r) ↦ c.1 < (v r).1).image (extendPrefixNode v r)
            else ∅)
          {prefixPathNode v ⟨0, by decide⟩} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      rintro ⟨r, hr⟩
      have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by have : r.1 < 1 := r.2; omega)
      subst hr0
      rw [ite_eq_left (le_refl _)] at hr
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨c, hc, hEq⟩
      rw [prefixPathNode_def, hext_eq, hext_eq] at hEq
      have hc_eq : c = v ⟨0, by decide⟩ := nodeEquiv.symm.injective (Subtype.ext hEq)
      rw [hc_eq] at hc
      exact lt_irrefl _ hc
    rw [Finset.sum_union hdisj, Finset.sum_singleton]
    have hbi :
        (Finset.univ.biUnion fun r : Fin 1 ↦
          if r ≤ ⟨0, by decide⟩ then
            (Finset.univ.filter fun c : Fin (n1 r) ↦ c.1 < (v r).1).image (extendPrefixNode v r)
          else ∅) =
          (Finset.univ.filter fun c : Fin K ↦ c.1 < j.1).image
            (fun c : Fin K ↦ (nodeEquiv.symm c).1) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by have : r.1 < 1 := r.2; omega)
        subst hr0
        rw [ite_eq_left (le_refl _)] at hr
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨c, hc, rfl⟩
        exact ⟨c, by omega, (hext_eq c).symm⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨⟨0, by decide⟩, ?_⟩
        rw [ite_eq_left (le_refl _)]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, by omega, hext_eq c⟩
    rw [hbi, Finset.sum_image (fun c₁ _ c₂ _ hEq ↦ nodeEquiv.symm.injective (Subtype.ext hEq))]
    have hprefix_eq :
        extendRootCount (N := N) (fun u ↦ w (nodeEquiv u)) (prefixPathNode v ⟨0, by decide⟩) =
          w j := by
      have hjv : j = v ⟨0, by decide⟩ := Fin.ext hv0.symm
      rw [prefixPathNode_def, hext_eq, hjv]
      simp [extendRootCount_def, nodeEquiv]
    rw [hprefix_eq]
    have hsum_split :
        (∑ r ∈ Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1), w r.1) =
          (∑ c ∈ Finset.univ.filter (fun c : Fin K ↦ c.1 < j.1), w c) + w j := by
      have hfilter_eq :
          (Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1)).image Subtype.val =
            insert j (Finset.univ.filter fun c : Fin K ↦ c.1 < j.1) := by
        ext c
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨⟨r, hr⟩, hle, rfl⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact ⟨⟨c, hj_lt⟩, le_rfl, rfl⟩
          · exact ⟨⟨c, lt_trans hlt hj_lt⟩, Nat.le_of_lt hlt, rfl⟩
      have hnotmem : j ∉ Finset.univ.filter (fun c : Fin K ↦ c.1 < j.1) := by simp
      calc
        ∑ r ∈ Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1), w r.1
            = ∑ c ∈ (Finset.univ.filter
                (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1)).image Subtype.val, w c := by
              rw [Finset.sum_image (fun a _ b _ hEq ↦ Subtype.ext hEq)]
        _ = ∑ c ∈ insert j (Finset.univ.filter fun c : Fin K ↦ c.1 < j.1), w c := by
              rw [hfilter_eq]
        _ = w j + ∑ c ∈ Finset.univ.filter (fun c : Fin K ↦ c.1 < j.1), w c :=
              Finset.sum_insert hnotmem
        _ = (∑ c ∈ Finset.univ.filter (fun c : Fin K ↦ c.1 < j.1), w c) + w j := add_comm _ _
    rw [hsum_split]
    congr 1

/-- Remark (`l2-opt.tex:50`, canonical `histCDFMechanism` form): for height $h = 1$ ($m = 2$),
$n_0 = K$, and $\varepsilon_0 > 0$, the tree-based mechanism
$\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}(\mathcal{D})$ equals
`histCDFMechanism a b K hK ε₀ x`. -/
theorem treeCDFMechanism_height_one_eq_histCDFMechanism {N K : ℕ} (hK : 0 < K) (a b : ℝ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (x : Fin N → ℝ) :
    treeCDFMechanism (K := K) a b 1 (fun _ : Fin 1 ↦ K) (by simp) (fun _ : Fin 1 ↦ ε₀) x =
      histCDFMechanism a b K hK ε₀ x := by
  rw [treeCDFMechanism_height_one_eq hK a b hε₀ x]
  let subEquiv : {j : Fin K // j.1 < K - 1} ≃ Fin (K - 1) :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun r ↦ ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩, r.2⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have hb : 0 < 2 / ε₀ := div_pos two_pos hε₀
  have _ : ∀ r : Fin (K - 1),
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure
          (binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩) (2 / ε₀)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  have _ : ∀ j : {j : Fin K // j.1 < K - 1},
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (binCount a b K x j.1) (2 / ε₀)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  have hpi :
      laplacePiMeasure
        (fun j : {j : Fin K // j.1 < K - 1} ↦ binCount a b K x j.1) (2 / ε₀) =
        (histLaplaceMechanism a b K ε₀ x).map
          (fun w (j : {j : Fin K // j.1 < K - 1}) ↦ w (subEquiv j)) := by
    rw [laplacePiMeasure_def, histLaplaceMechanism_def, laplacePiMeasure_def]
    have h1 :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (α := fun _ : {j : Fin K // j.1 < K - 1} ↦ ℝ)
        (μ := fun j : {j : Fin K // j.1 < K - 1} ↦
          TauCeti.Probability.laplaceMeasure (binCount a b K x j.1) (2 / ε₀))
        subEquiv.symm).map_eq
    have h2 :
        (fun r : Fin (K - 1) ↦
          TauCeti.Probability.laplaceMeasure (binCount a b K x (subEquiv.symm r).1) (2 / ε₀)) =
          (fun r : Fin (K - 1) ↦
            TauCeti.Probability.laplaceMeasure
              (binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩) (2 / ε₀)) := rfl
    have hfn :
        (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin K // j.1 < K - 1} ↦ ℝ) subEquiv.symm :
          (Fin (K - 1) → ℝ) → ({j : Fin K // j.1 < K - 1} → ℝ)) =
          fun w j ↦ w (subEquiv j) := by
      funext w j
      simpa using
        (MeasurableEquiv.piCongrLeft_apply_apply subEquiv.symm (β := fun _ ↦ ℝ) w (subEquiv j))
    rw [h2, hfn] at h1
    exact h1.symm
  have hmeas_out :
      Measurable (fun (z : {j : Fin K // j.1 < K - 1} → ℝ) (j : Fin K) ↦
        if j.1 < K - 1 then
          (∑ r ∈ Finset.univ.filter (fun r : {r : Fin K // r.1 < K - 1} ↦ r.1 ≤ j.1), z r) /
            (N : ℝ)
        else (N : ℝ) / (N : ℝ)) := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j.1 < K - 1
    · simp only [hj, ↓reduceIte]
      exact (Finset.measurable_fun_sum _ fun r _ ↦ measurable_pi_apply r).div_const _
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  have hmeas_sub :
      Measurable (fun w : Fin (K - 1) → ℝ ↦ fun j : {j : Fin K // j.1 < K - 1} ↦ w (subEquiv j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (subEquiv j)
  have hmeas_div : Measurable (fun y : Fin K → ℝ ↦ fun j ↦ y j / (N : ℝ)) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).div_const _
  have hmeas_pref :
      Measurable (fun z : Fin (K - 1) → ℝ ↦
        appendLast hK
          (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s)
          (N : ℝ)) := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    · subst hj
      simp only [appendLast_apply, ↓reduceDIte]
      exact measurable_const
    · have heq :
          (fun z : Fin (K - 1) → ℝ ↦
            appendLast hK
              (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s)
              (N : ℝ) j) =
          fun z ↦ ∑ s ∈ Finset.univ.filter
            (fun s : Fin (K - 1) ↦ s ≤ ⟨j.1, lt_pred_of_ne_last hK j hj⟩), z s := by
        funext z; simp [appendLast_apply, hj]
      rw [heq]
      exact Finset.measurable_fun_sum _ fun s _ ↦ measurable_pi_apply s
  rw [hpi, Measure.map_map hmeas_out hmeas_sub,
    histCDFMechanism_def, histCumLaplaceMechanism_def, Measure.map_map hmeas_div hmeas_pref]
  congr 1
  funext w j
  dsimp only [Function.comp_apply]
  by_cases hj : j.1 < K - 1
  · have hj_ne : j ≠ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := fun hEq ↦ by
      have := congrArg Fin.val hEq; dsimp at this; omega
    simp only [hj, ↓reduceIte, appendLast_apply, hj_ne, ↓reduceDIte]
    congr 1
    refine Finset.sum_bij
      (fun (r : {r : Fin K // r.1 < K - 1}) _ ↦ subEquiv r)
      (fun r hr ↦ by
        have hr_le : r.1.1 ≤ j.1 := (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.le_def.mpr hr_le)
      (fun r₁ _ r₂ _ hEq ↦ subEquiv.injective hEq)
      (fun s hs ↦ by
        have hs_le : s.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_filter.mp hs).2
        refine ⟨subEquiv.symm s, ?_, subEquiv.apply_symm_apply s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs_le)
      (fun _ _ ↦ rfl)
  · have hj_lt_K : j.1 < K := j.2
    have hj_val : j.1 = K - 1 := by omega
    have hj_eq : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext hj_val
    rw [ite_eq_right hj]
    simp only [appendLast_apply, hj_eq, ↓reduceDIte]

/-- At each tree level $r \in \mathrm{Fin}\,h$, the $\ell_1$-sensitivity of the vector of node
counts $(\chi(u))_{\mathrm{nonRootLevel}(u) = r}$ under dataset adjacency is at most $2$. -/
theorem treeLevel_l1_dist_le_two {N h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (r : Fin h)
    {x x' : Fin N → ℝ} (hAdj : AdjacentDatasets x x') :
    ∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
      |nodeCount a b u.1 x - nodeCount a b u.1 x'| ≤ 2 := by
  classical
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  have hterm : ∀ u : NonRootNode h n,
      |nodeCount a b u.1 x - nodeCount a b u.1 x'| ≤
        (if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) +
          (if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) := by
    intro u
    have hsum : ∀ z : Fin N → ℝ,
        nodeCount a b u.1 z =
          ∑ i : Fin N, (if z i ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) := by
      intro z
      rw [nodeCount_def]
      simp [Finset.sum_boole]
    have habs_le :
        |nodeCount a b u.1 x - nodeCount a b u.1 x'| ≤
          |(if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) -
            (if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0)| := by
      rw [hsum x, hsum x', ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · intro i _ hi; rw [hEq i hi, sub_self]
      · simp
    calc
      |nodeCount a b u.1 x - nodeCount a b u.1 x'|
          ≤ |(if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) -
              (if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0)| := habs_le
      _ ≤ (if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) +
            (if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
  have hsum_le1 : ∀ z : ℝ,
      (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
        if z ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) ≤ 1 := by
    intro z
    by_cases hab : a < b
    · by_cases hz : ∃ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
          z ∈ nodeInterval a b u.1
      · rcases hz with ⟨u₀, hu₀, hmem₀⟩
        rw [Finset.sum_eq_single u₀]
        · simp [hmem₀]
        · intro u hu hne
          have hlvl_u : u.1.1 = ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := by
            have hval : u.1.1.1 - 1 = r.1 :=
              congrArg Fin.val ((nonRootLevel_def u).symm.trans (Finset.mem_filter.mp hu).2)
            have hu_ne : u.1.1.1 ≠ 0 := u.2
            exact Fin.ext (by dsimp; omega)
          have hlvl_u₀ : u₀.1.1 = ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := by
            have hval : u₀.1.1.1 - 1 = r.1 :=
              congrArg Fin.val ((nonRootLevel_def u₀).symm.trans (Finset.mem_filter.mp hu₀).2)
            have hu₀_ne : u₀.1.1.1 ≠ 0 := u₀.2
            exact Fin.ext (by dsimp; omega)
          have hdisj := disjoint_nodeInterval_of_level_eq hab (hlvl_u.trans hlvl_u₀.symm)
            (Subtype.coe_ne_coe.mpr hne)
          have hnot : z ∉ nodeInterval a b u.1 := fun hmem ↦
            Set.disjoint_left.mp hdisj hmem hmem₀
          simp [hnot]
        · intro hnot; exact False.elim (hnot hu₀)
      · push Not at hz
        have hzero :
            (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
              if z ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ ite_eq_right (hz u hu)
        linarith
    · have hemp : ∀ u : NonRootNode h n, nodeInterval a b u.1 = ∅ := by
        intro u
        ext y
        simp only [nodeInterval_def, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and,
          not_lt]
        intro hy
        have hP : (0 : ℝ) < (levelProd n u.1.1.1 (Nat.le_of_lt_succ u.1.1.2) : ℝ) :=
          Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (nodeLevelEquiv u.1.1 u.1.2).2)
        have hba : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
        have h1 : (((nodeLevelEquiv u.1.1 u.1.2).1 + 1 : ℕ) : ℝ) * (b - a) /
            (levelProd n u.1.1.1 (Nat.le_of_lt_succ u.1.1.2) : ℝ) ≤
            ((nodeLevelEquiv u.1.1 u.1.2).1 : ℝ) * (b - a) /
              (levelProd n u.1.1.1 (Nat.le_of_lt_succ u.1.1.2) : ℝ) := by
          rw [div_le_div_iff_of_pos_right hP]
          have : ((nodeLevelEquiv u.1.1 u.1.2).1 : ℝ) ≤
              (((nodeLevelEquiv u.1.1 u.1.2).1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ _
          nlinarith
        linarith
      simp [hemp]
  calc
    ∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
        |nodeCount a b u.1 x - nodeCount a b u.1 x'|
        ≤ ∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
            ((if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) +
              (if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
          if x i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) +
        (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
          if x' i₀ ∈ nodeInterval a b u.1 then (1 : ℝ) else 0) :=
      Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (hsum_le1 (x i₀)) (hsum_le1 (x' i₀))
    _ = 2 := by norm_num

/-- Non-root noisy node counts `treeNonRootNoisyCounts` satisfy pure $\varepsilon$-differential
privacy whenever $\varepsilon_r > 0$ for all $r$ and $\sum_r \varepsilon_r = \varepsilon$. -/
theorem treeNonRootNoisyCounts_isDifferentiallyPrivate {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {εTotal : ℝ} (hε_sum : ∑ r : Fin h, ε r = εTotal) :
    IsDifferentiallyPrivate (treeNonRootNoisyCounts (N := N) (n := n) a b ε) εTotal 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have hcomp :
      ∀ u : NonRootNode h n,
        IsApproxIndistinguishable
          (|nodeCount a b u.1 x - nodeCount a b u.1 x'| / (2 / ε (nonRootLevel u))) 0
          (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)))
          (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x') (2 / ε (nonRootLevel u))) :=
    fun u ↦ isApproxIndistinguishable_laplaceMeasure
      (div_pos two_pos (hε (nonRootLevel u))) _ _
  have hpi := IsApproxIndistinguishable.pi hcomp
  have hsum_le :
      (∑ u : NonRootNode h n,
        |nodeCount a b u.1 x - nodeCount a b u.1 x'| / (2 / ε (nonRootLevel u))) ≤ εTotal := by
    have hrewrite :
        (∑ u : NonRootNode h n,
          |nodeCount a b u.1 x - nodeCount a b u.1 x'| / (2 / ε (nonRootLevel u))) =
          ∑ r : Fin h, (ε r / 2) *
            ∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
              |nodeCount a b u.1 x - nodeCount a b u.1 x'| := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := nonRootLevel) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hr : nonRootLevel u = r := (Finset.mem_filter.mp hu).2
      rw [hr]
      field_simp [(hε r).ne']
    rw [hrewrite, ← hε_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hnonneg : 0 ≤ ε r / 2 := div_nonneg (hε r).le zero_le_two
    calc
      (ε r / 2) *
          ∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
            |nodeCount a b u.1 x - nodeCount a b u.1 x'|
          ≤ (ε r / 2) * 2 :=
        mul_le_mul_of_nonneg_left (treeLevel_l1_dist_le_two a b r hAdj) hnonneg
      _ = ε r := by ring
  rw [treeNonRootNoisyCounts_def, treeNonRootNoisyCounts_def]
  exact hpi.mono hsum_le le_rfl

/-- Any level-uniform tree-based mechanism
$\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$ with positive level privacy
budgets summing to $\varepsilon$ is $(\varepsilon, 0)$-differentially private
(`l2-opt.tex:57-59`). -/
theorem treeCDFMechanism_isDifferentiallyPrivate {N K : ℕ} (a b : ℝ) {h : ℕ}
    (n : Fin h → ℕ) (hProd : ∏ r : Fin h, n r = K) {ε : Fin h → ℝ}
    (hε : ∀ r : Fin h, 0 < ε r) {εTotal : ℝ} (hε_sum : ∑ r : Fin h, ε r = εTotal) :
    IsDifferentiallyPrivate (treeCDFMechanism (N := N) a b h n hProd ε) εTotal 0 := by
  have hdp := treeNonRootNoisyCounts_isDifferentiallyPrivate (N := N) (n := n) a b hε hε_sum
  have hmeas : Measurable (treeCDFPostProcess (N := N) hProd ∘ extendRootCount (N := N)) :=
    (measurable_treeCDFPostProcess hProd).comp measurable_extendRootCount
  have hmap := hdp.map hmeas
  convert hmap using 1
  funext x
  rw [treeCDFMechanism_def, treeNoisyCounts_def,
    Measure.map_map (measurable_treeCDFPostProcess hProd) measurable_extendRootCount]

/-- Restriction of `treeCDFMechanism_isDifferentiallyPrivate` to datasets taking values in
$[a, b)$ (`l2-opt.tex:57-59`). -/
theorem treeCDFMechanism_isDifferentiallyPrivate_inInterval {N K : ℕ} (a b : ℝ) {h : ℕ}
    (n : Fin h → ℕ) (hProd : ∏ r : Fin h, n r = K) {ε : Fin h → ℝ}
    (hε : ∀ r : Fin h, 0 < ε r) {εTotal : ℝ} (hε_sum : ∑ r : Fin h, ε r = εTotal) :
    IsDifferentiallyPrivate
      (fun x : Fin N → {y : ℝ // y ∈ Set.Ico a b} ↦
        treeCDFMechanism a b h n hProd ε (fun i ↦ (x i).1)) εTotal 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  exact (isDifferentiallyPrivate_iff _ _ _).mp
    (treeCDFMechanism_isDifferentiallyPrivate (N := N) a b n hProd hε hε_sum)
    (fun i ↦ (x i).1) (fun i ↦ (x' i).1)
    (adjacentDatasets_iff _ _ |>.mpr ⟨i₀, fun i hi ↦ congrArg Subtype.val (hEq i hi)⟩)

end TreeMechanism

end Papers.arxiv_2409_18573
