module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.RouteNeighborhoods
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Problem Formulation, Hamiltonian Circuit Edge Coding, and Bayesian Design Criteria

Core carriers, definitions, and foundational identities for Section 2, Section 3, and Section 4 of
Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*
(`arXiv:2410.17392v1`):

1. **Undirected edges of $K_m$ (`EdgePair m`) and overlap matrix $Q$ (`edgeOverlapMatrix m`)**:
   Strict upper-triangular index pairs `(j, k)` with `j < k` in `Fin m`, undirected pair constructor
   `mkEdgePair`, vertex-edge incidence `EdgePair.Inc`, edge disjointness `EdgePair.Disjoint`,
   cardinality identities `Fintype.card (EdgePair m) = m.choose 2` and
   `(Finset.univ.filter (·.Inc v)).card = m - 1`, the overlap matrix $Q$ of Theorem 2, and the
   closed-form full-design moment matrix formula
   `fullMomentFormula m`.
2. **Hamiltonian circuits and edge-indicator coding $x_{jk}(\mathbf{a})$**:
   Cyclic successor `cyclicNext` and predecessor `cyclicPrev` on `Fin m`, undirected edge membership
   `tourHasEdge a e`, 0-1 indicator coding `edgeIndicator a e` (`codeVec a`), the Section 4.2
   vertex-degree identity $\sum_{e \ni v} x_e(\mathbf{a}) = 2$ (`sum_inc_edgeIndicator_eq_two`) and
   total circuit edge count $\sum_e x_e(\mathbf{a}) = m$ (`sum_edgeIndicator_eq_card`) for every
   Hamiltonian permutation `a : Equiv.Perm (Fin m)` when `3 ≤ m`, and invariance of `edgeIndicator`
   under tour reversal `tourReverse` and cyclic shifts `tourShift`.
3. **Route cost $\tau(\mathbf{a})$, linear model Eq. (2), Bayesian estimator Eq. (3), Bayesian
   $D$-optimality Eq. (4), and relative $D$-efficiency Eq. (5)**:
   True route cost `trueRouteCost`, optimal circuit predicate `IsOptimalCircuit`, design matrix
   `designMatrix`, Gram matrix `designGramMatrix`, normalized moment matrix `designMomentMatrix`
   with its bridge to `ProbabilityTheory.infoMatrix` on
   `ProbabilityTheory.DiscreteDesign.empiricalFin`, observation vector `observedCostVec`, Bayesian
   posterior ridge estimator `bayesEstimator`, predicted route cost `predictedRouteCost`, Bayesian
   $D$-optimality `bayesDOptimality`, `momentBayesDCriterion`, and relative $D$-efficiency
   `relativeDEfficiency`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_17392

/-! ### 1. Undirected Edges of $K_m$ (`EdgePair m`) and Overlap Matrix $Q$ -/

/-- Undirected edges of the complete graph $K_m$ on `Fin m`, represented canonically by pairs
`(j, k) : Fin m × Fin m` with `j < k`. -/
abbrev EdgePair (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 < p.2}

/-- Construct the canonical undirected edge `EdgePair m` connecting distinct vertices `i ≠ j`. -/
def mkEdgePair {m : ℕ} {i j : Fin m} (h : i ≠ j) : EdgePair m :=
  if hij : i < j then ⟨(i, j), hij⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩

theorem mkEdgePair_def {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    mkEdgePair h =
      if hij : i < j then ⟨(i, j), hij⟩
      else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩ := by
  rfl

@[simp]
theorem mkEdgePair_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) :
    mkEdgePair (ne_of_lt hij) = ⟨(i, j), hij⟩ := by
  simp [mkEdgePair, hij]

theorem mkEdgePair_of_gt {m : ℕ} {i j : Fin m} (hij : j < i) :
    mkEdgePair (ne_of_gt hij) = ⟨(j, i), hij⟩ := by
  have hnot : ¬ i < j := not_lt_of_gt hij
  simp [mkEdgePair, hnot]

theorem mkEdgePair_comm {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    mkEdgePair h = mkEdgePair (Ne.symm h) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · rw [mkEdgePair_of_lt hij, mkEdgePair_of_gt hij]
  · rw [mkEdgePair_of_gt hji, mkEdgePair_of_lt hji]

theorem mkEdgePair_fst_lt_snd {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (mkEdgePair h).1.1 < (mkEdgePair h).1.2 :=
  (mkEdgePair h).2

@[simp]
theorem mkEdgePair_eta {m : ℕ} (e : EdgePair m) :
    mkEdgePair (ne_of_lt e.2) = e := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  exact mkEdgePair_of_lt hij

/-- Incidence relation between an undirected edge `e : EdgePair m` and a vertex `v : Fin m`. -/
def EdgePair.Inc {m : ℕ} (e : EdgePair m) (v : Fin m) : Prop :=
  v = e.1.1 ∨ v = e.1.2

theorem EdgePair.inc_def {m : ℕ} (e : EdgePair m) (v : Fin m) :
    e.Inc v = (v = e.1.1 ∨ v = e.1.2) := by
  rfl

@[simp]
theorem EdgePair.inc_iff {m : ℕ} (e : EdgePair m) (v : Fin m) :
    e.Inc v ↔ v = e.1.1 ∨ v = e.1.2 := by
  rfl

instance {m : ℕ} (e : EdgePair m) : DecidablePred e.Inc :=
  fun v ↦ inferInstanceAs (Decidable (v = e.1.1 ∨ v = e.1.2))

instance {m : ℕ} : DecidableRel (@EdgePair.Inc m) :=
  fun e v ↦ inferInstanceAs (Decidable (v = e.1.1 ∨ v = e.1.2))

theorem EdgePair.inc_fst {m : ℕ} (e : EdgePair m) : e.Inc e.1.1 :=
  Or.inl rfl

theorem EdgePair.inc_snd {m : ℕ} (e : EdgePair m) : e.Inc e.1.2 :=
  Or.inr rfl

theorem EdgePair.inc_mkEdgePair_iff {m : ℕ} {i j : Fin m} (h : i ≠ j) (v : Fin m) :
    (mkEdgePair h).Inc v ↔ v = i ∨ v = j := by
  rcases lt_or_gt_of_ne h with hij | hji
  · rw [mkEdgePair_of_lt hij, EdgePair.inc_iff]
  · rw [mkEdgePair_of_gt hji, EdgePair.inc_iff, or_comm]

/-- Two undirected edges `e₁, e₂ : EdgePair m` are vertex-disjoint if neither endpoint of `e₁`
coincides with either endpoint of `e₂` (Theorem 2 `\label{thm:fullmomentmat}`, case $Q = 2$). -/
def EdgePair.Disjoint {m : ℕ} (e₁ e₂ : EdgePair m) : Prop :=
  e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2

theorem EdgePair.disjoint_def {m : ℕ} (e₁ e₂ : EdgePair m) :
    e₁.Disjoint e₂ =
      (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2) := by
  rfl

theorem EdgePair.disjoint_iff {m : ℕ} (e₁ e₂ : EdgePair m) :
    e₁.Disjoint e₂ ↔
      e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 := by
  rfl

instance {m : ℕ} : DecidableRel (@EdgePair.Disjoint m) :=
  fun e₁ e₂ ↦ inferInstanceAs
    (Decidable (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2))

theorem EdgePair.Disjoint.symm {m : ℕ} {e₁ e₂ : EdgePair m} (h : e₁.Disjoint e₂) :
    e₂.Disjoint e₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem EdgePair.disjoint_comm {m : ℕ} (e₁ e₂ : EdgePair m) :
    e₁.Disjoint e₂ ↔ e₂.Disjoint e₁ :=
  ⟨EdgePair.Disjoint.symm, EdgePair.Disjoint.symm⟩

theorem EdgePair.not_disjoint_self {m : ℕ} (e : EdgePair m) : ¬ e.Disjoint e :=
  fun h ↦ h.1 rfl

theorem EdgePair.Disjoint.ne {m : ℕ} {e₁ e₂ : EdgePair m} (h : e₁.Disjoint e₂) :
    e₁ ≠ e₂ := by
  intro heq
  subst heq
  exact e₁.not_disjoint_self h

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- The number of undirected edges in $K_m$ is $\binom{m}{2}$. -/
theorem card_edgePair (m : ℕ) : Fintype.card (EdgePair m) = m.choose 2 := by
  let U : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let L : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1)
  let D : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2)
  have hcardU : Fintype.card (EdgePair m) = U.card := Fintype.card_subtype _
  have hUL : U.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, Prod.swap_swap p⟩
  have hD : D.card = m := by
    have hbij : D.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hdisj_UL : Disjoint U L := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hdisj_ULD : Disjoint (U ∪ L) D := by
    rw [Finset.disjoint_left]
    intro p hp hD_mem
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter] at hD_mem
    rcases hp with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact (ne_of_lt hlt) hD_mem.2
    · exact (ne_of_gt hgt) hD_mem.2
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext p
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have htotal : U.card + L.card + D.card = m * m := by
    calc
      U.card + L.card + D.card = (U ∪ L).card + D.card := by
        rw [Finset.card_union_of_disjoint hdisj_UL]
      _ = ((U ∪ L) ∪ D).card := (Finset.card_union_of_disjoint hdisj_ULD).symm
      _ = (Finset.univ : Finset (Fin m × Fin m)).card := by rw [hunion]
      _ = m * m := by simp [Fintype.card_prod]
  have hcho := two_mul_choose_two_add m
  omega

/-- Every vertex `v : Fin m` in $K_m$ is incident to exactly `m - 1` undirected edges. -/
theorem card_edgePair_inc {m : ℕ} (v : Fin m) :
    (Finset.univ.filter (fun e : EdgePair m ↦ e.Inc v)).card = m - 1 := by
  have hbij : (Finset.univ.filter (fun e : EdgePair m ↦ e.Inc v)).card =
      (Finset.univ.erase v).card := by
    refine Finset.card_bij (fun e _ ↦ if v = e.1.1 then e.1.2 else e.1.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, EdgePair.inc_iff] at he
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      split_ifs with h1
      · exact (ne_of_lt (h1 ▸ e.2)).symm
      · rcases he.2 with hv1 | hv2
        · exact absurd hv1 h1
        · exact ne_of_lt (hv2 ▸ e.2)
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter, EdgePair.inc_iff] at he₁ he₂
      apply Subtype.ext
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (h1.symm.trans h2) heq
      · rcases he₂.2 with hv2 | hv2
        · exact absurd hv2 h2
        · exact absurd (h1 ▸ e₁.2) (not_lt_of_gt (heq ▸ hv2 ▸ e₂.2))
      · rcases he₁.2 with hv1 | hv1
        · exact absurd hv1 h1
        · exact absurd (h2 ▸ e₂.2) (not_lt_of_gt (heq.symm ▸ hv1 ▸ e₁.2))
      · rcases he₁.2 with hv1 | hv1
        · exact absurd hv1 h1
        · rcases he₂.2 with hv2 | hv2
          · exact absurd hv2 h2
          · exact Prod.ext heq (hv1.symm.trans hv2)
    · intro u hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      refine ⟨mkEdgePair huv, ?_, ?_⟩
      · rw [Finset.mem_filter, EdgePair.inc_mkEdgePair_iff]
        exact ⟨Finset.mem_univ _, Or.inr rfl⟩
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · rw [mkEdgePair_of_lt hlt]
          have hne : v ≠ u := huv.symm
          simp [hne]
        · rw [mkEdgePair_of_gt hgt]
          simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- The $\binom{m}{2} \times \binom{m}{2}$ edge overlap matrix $Q$ from Theorem 2, taking value
`0` on the diagonal, `2` on vertex-disjoint edge pairs,
and `1` on distinct edges sharing an endpoint. -/
def edgeOverlapMatrix (m : ℕ) : Matrix (EdgePair m) (EdgePair m) ℝ :=
  Matrix.of fun e₁ e₂ ↦
    if e₁ = e₂ then 0 else if e₁.Disjoint e₂ then 2 else 1

theorem edgeOverlapMatrix_def (m : ℕ) :
    edgeOverlapMatrix m =
      Matrix.of fun e₁ e₂ ↦ if e₁ = e₂ then 0 else if e₁.Disjoint e₂ then 2 else 1 := by
  rfl

@[simp]
theorem edgeOverlapMatrix_apply (m : ℕ) (e₁ e₂ : EdgePair m) :
    edgeOverlapMatrix m e₁ e₂ =
      if e₁ = e₂ then 0 else if e₁.Disjoint e₂ then 2 else 1 := by
  rfl

theorem edgeOverlapMatrix_self {m : ℕ} (e : EdgePair m) :
    edgeOverlapMatrix m e e = 0 := by
  simp [edgeOverlapMatrix]

theorem edgeOverlapMatrix_of_disjoint {m : ℕ} {e₁ e₂ : EdgePair m} (h : e₁.Disjoint e₂) :
    edgeOverlapMatrix m e₁ e₂ = 2 := by
  simp [edgeOverlapMatrix_apply, h.ne, h]

theorem edgeOverlapMatrix_of_adj {m : ℕ} {e₁ e₂ : EdgePair m}
    (hne : e₁ ≠ e₂) (hnd : ¬ e₁.Disjoint e₂) :
    edgeOverlapMatrix m e₁ e₂ = 1 := by
  simp [edgeOverlapMatrix_apply, hne, hnd]

theorem edgeOverlapMatrix_isSymm (m : ℕ) : (edgeOverlapMatrix m).IsSymm := by
  ext e₁ e₂
  rw [Matrix.transpose_apply, edgeOverlapMatrix_apply, edgeOverlapMatrix_apply]
  by_cases h : e₁ = e₂
  · subst h; rfl
  · by_cases hd : e₁.Disjoint e₂
    · simp [h, Ne.symm h, hd, hd.symm]
    · have hd' : ¬ e₂.Disjoint e₁ := fun h2 ↦ hd h2.symm
      simp [h, Ne.symm h, hd, hd']

@[simp]
theorem edgeOverlapMatrix_transpose (m : ℕ) :
    (edgeOverlapMatrix m)ᵀ = edgeOverlapMatrix m :=
  edgeOverlapMatrix_isSymm m

/-- The closed-form full-design moment matrix
$\frac{2}{m - 1} I + \frac{2}{(m - 1)(m - 2)} Q$ from Theorem 2. -/
noncomputable def fullMomentFormula (m : ℕ) : Matrix (EdgePair m) (EdgePair m) ℝ :=
  (2 / ((m : ℝ) - 1)) • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) +
    (2 / (((m : ℝ) - 1) * ((m : ℝ) - 2))) • edgeOverlapMatrix m

theorem fullMomentFormula_def (m : ℕ) :
    fullMomentFormula m =
      (2 / ((m : ℝ) - 1)) • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) +
        (2 / (((m : ℝ) - 1) * ((m : ℝ) - 2))) • edgeOverlapMatrix m := by
  rfl

@[simp]
theorem fullMomentFormula_apply (m : ℕ) (e₁ e₂ : EdgePair m) :
    fullMomentFormula m e₁ e₂ =
      (2 / ((m : ℝ) - 1)) * (if e₁ = e₂ then 1 else 0) +
        (2 / (((m : ℝ) - 1) * ((m : ℝ) - 2))) * edgeOverlapMatrix m e₁ e₂ := by
  simp [fullMomentFormula, Matrix.one_apply]

theorem fullMomentFormula_isSymm (m : ℕ) : (fullMomentFormula m).IsSymm := by
  rw [Matrix.IsSymm, fullMomentFormula_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, edgeOverlapMatrix_transpose]

@[simp]
theorem fullMomentFormula_transpose (m : ℕ) :
    (fullMomentFormula m)ᵀ = fullMomentFormula m :=
  fullMomentFormula_isSymm m

/-! ### 2. Hamiltonian Circuits and Edge-Indicator Coding $x_{jk}(\mathbf{a})$ -/

/-- Cyclic successor index `(i + 1) mod m` along a closed tour of length `m`. -/
def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩

theorem cyclicNext_def {m : ℕ} (i : Fin m) :
    cyclicNext i = ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Cyclic predecessor index `(i + m - 1) mod m` along a closed tour of length `m`. -/
def cyclicPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ i.pos⟩

theorem cyclicPrev_def {m : ℕ} (i : Fin m) :
    cyclicPrev i = ⟨(i.1 + m - 1) % m, Nat.mod_lt _ i.pos⟩ := by
  rfl

@[simp]
theorem cyclicNext_cyclicPrev {m : ℕ} (i : Fin m) :
    cyclicNext (cyclicPrev i) = i := by
  ext
  simp only [cyclicNext, cyclicPrev]
  have hi : i.1 < m := i.2
  have hm : 0 < m := i.pos
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm, Nat.mod_self]
  · have heq : i.1 + m - 1 = (i.1 - 1) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m),
      Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt hi]

@[simp]
theorem cyclicPrev_cyclicNext {m : ℕ} (i : Fin m) :
    cyclicPrev (cyclicNext i) = i := by
  ext
  simp only [cyclicNext, cyclicPrev]
  have hi : i.1 < m := i.2
  by_cases hlast : i.1 + 1 = m
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega
  · have hlt : i.1 + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + m - 1 = i.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cyclicNext_injective {m : ℕ} : Function.Injective (@cyclicNext m) :=
  Function.LeftInverse.injective cyclicPrev_cyclicNext

theorem cyclicPrev_injective {m : ℕ} : Function.Injective (@cyclicPrev m) :=
  Function.LeftInverse.injective cyclicNext_cyclicPrev

theorem cyclicNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cyclicNext i ≠ i := by
  intro h
  have hval : (i.1 + 1) % m = i.1 := congrArg Fin.val h
  by_cases hlast : i.1 + 1 = m
  · rw [hlast, Nat.mod_self] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)] at hval
    omega

theorem cyclicPrev_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cyclicPrev i ≠ i := by
  intro h
  have h' := congrArg cyclicNext h
  rw [cyclicNext_cyclicPrev] at h'
  exact cyclicNext_ne_self hm i h'.symm

theorem cyclicNext_ne_cyclicPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cyclicNext i ≠ cyclicPrev i := by
  intro h
  have hval : (i.1 + 1) % m = (i.1 + m - 1) % m := congrArg Fin.val h
  have hi : i.1 < m := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hval
    omega
  · have hprev : (i.1 + m - 1) % m = i.1 - 1 := by
      rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)]
    rw [hprev] at hval
    by_cases hlast : i.1 + 1 = m
    · rw [hlast, Nat.mod_self] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)] at hval
      omega

/-- Predicate holding when the closed vertex tour `a : Fin m → Fin m` traverses the undirected edge
`e : EdgePair m` at some cyclic position `r` (either as `a r → a (cyclicNext r)` or in reverse). -/
def tourHasEdge {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) : Prop :=
  ∃ r : Fin m,
    (a r = e.1.1 ∧ a (cyclicNext r) = e.1.2) ∨ (a r = e.1.2 ∧ a (cyclicNext r) = e.1.1)

theorem tourHasEdge_def {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    tourHasEdge a e =
      (∃ r : Fin m,
        (a r = e.1.1 ∧ a (cyclicNext r) = e.1.2) ∨ (a r = e.1.2 ∧ a (cyclicNext r) = e.1.1)) := by
  rfl

theorem tourHasEdge_iff {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    tourHasEdge a e ↔
      ∃ r : Fin m,
        (a r = e.1.1 ∧ a (cyclicNext r) = e.1.2) ∨ (a r = e.1.2 ∧ a (cyclicNext r) = e.1.1) := by
  rfl

instance {m : ℕ} (a : Fin m → Fin m) : DecidablePred (tourHasEdge a) :=
  fun e ↦ inferInstanceAs
    (Decidable (∃ r : Fin m,
      (a r = e.1.1 ∧ a (cyclicNext r) = e.1.2) ∨ (a r = e.1.2 ∧ a (cyclicNext r) = e.1.1)))

theorem tourHasEdge_mkEdgePair_iff {m : ℕ} (a : Fin m → Fin m) {i j : Fin m} (h : i ≠ j) :
    tourHasEdge a (mkEdgePair h) ↔
      ∃ r : Fin m, (a r = i ∧ a (cyclicNext r) = j) ∨ (a r = j ∧ a (cyclicNext r) = i) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · rw [mkEdgePair_of_lt hij, tourHasEdge_iff]
  · rw [mkEdgePair_of_gt hji, tourHasEdge_iff]
    exact exists_congr fun r ↦ or_comm

/-- The 0-1 edge-indicator coding variable $x_{jk}(\mathbf{a}) \in \{0, 1\}$ from Section 3,
Eq. (2). -/
def edgeIndicator {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) : ℝ :=
  if tourHasEdge a e then 1 else 0

theorem edgeIndicator_def {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e = if tourHasEdge a e then 1 else 0 := by
  rfl

@[simp]
theorem edgeIndicator_apply {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e = if tourHasEdge a e then 1 else 0 := by
  rfl

/-- The coded regressor vector $\mathbf{x}(\mathbf{a}) \in \mathbb{R}^{\binom{m}{2}}$ of a tour
`a : Fin m → Fin m`. -/
def codeVec {m : ℕ} (a : Fin m → Fin m) : EdgePair m → ℝ :=
  edgeIndicator a

theorem codeVec_def {m : ℕ} (a : Fin m → Fin m) :
    codeVec a = edgeIndicator a := by
  rfl

@[simp]
theorem codeVec_apply {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    codeVec a e = edgeIndicator a e := by
  rfl

theorem edgeIndicator_eq_one_or_zero {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e = 1 ∨ edgeIndicator a e = 0 := by
  rw [edgeIndicator_def]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem edgeIndicator_nonneg {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    0 ≤ edgeIndicator a e := by
  rw [edgeIndicator_def]
  split_ifs <;> norm_num

theorem edgeIndicator_le_one {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e ≤ 1 := by
  rw [edgeIndicator_def]
  split_ifs <;> norm_num

theorem edgeIndicator_sq {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e ^ 2 = edgeIndicator a e := by
  rcases edgeIndicator_eq_one_or_zero a e with h | h <;> rw [h] <;> norm_num

theorem edgeIndicator_mul_self {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator a e * edgeIndicator a e = edgeIndicator a e := by
  rcases edgeIndicator_eq_one_or_zero a e with h | h <;> rw [h] <;> norm_num

private lemma mkEdgePair_eq_of_inc {m : ℕ} {e : EdgePair m} {u v : Fin m}
    (huv : u ≠ v) (hu : e.Inc u) (hv : e.Inc v) :
    e = mkEdgePair huv := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  rw [EdgePair.inc_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact (mkEdgePair_of_lt hab).symm
  · exact (mkEdgePair_of_gt hab).symm
  · exact absurd rfl huv

/-- **Vertex degree identity** (Section 4.2, L349–351): in any Hamiltonian circuit represented by a
permutation `a : Equiv.Perm (Fin m)` on `m ≥ 3` vertices, every vertex `v : Fin m` is incident to
exactly two edges of the circuit ($\sum_{e \ni v} x_e(\mathbf{a}) = 2$). -/
theorem sum_inc_edgeIndicator_eq_two {m : ℕ} (hm : 3 ≤ m) (a : Equiv.Perm (Fin m)) (v : Fin m) :
    (∑ e : EdgePair m with e.Inc v, edgeIndicator a e) = 2 := by
  have hm2 : 2 ≤ m := by omega
  let r₀ : Fin m := a.symm v
  have hr₀ : a r₀ = v := a.apply_symm_apply v
  let u₁ : Fin m := a (cyclicPrev r₀)
  let u₂ : Fin m := a (cyclicNext r₀)
  have hu₁ : u₁ ≠ v := by
    rw [← hr₀]
    exact a.injective.ne (cyclicPrev_ne_self hm2 r₀)
  have hu₂ : u₂ ≠ v := by
    rw [← hr₀]
    exact a.injective.ne (cyclicNext_ne_self hm2 r₀)
  let e₁ : EdgePair m := mkEdgePair hu₁
  let e₂ : EdgePair m := mkEdgePair hu₂
  have he₁_ne_e₂ : e₁ ≠ e₂ := by
    intro h
    have hu₂_inc : e₁.Inc u₂ := by
      rw [h]
      exact (EdgePair.inc_mkEdgePair_iff hu₂ u₂).mpr (Or.inl rfl)
    rw [EdgePair.inc_mkEdgePair_iff hu₁] at hu₂_inc
    rcases hu₂_inc with h12 | h2v
    · exact a.injective.ne (cyclicNext_ne_cyclicPrev hm r₀) h12
    · exact hu₂ h2v
  have hfilter :
      Finset.univ.filter (fun e : EdgePair m ↦ e.Inc v ∧ tourHasEdge a e) = {e₁, e₂} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hinc, r, hstep⟩ ↦ ?_, ?_⟩
    · rcases hinc with hv1 | hv2 <;> rcases hstep with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have hr : r = r₀ := a.injective (hr1.trans (hv1.symm.trans hr₀.symm))
        subst hr
        exact Or.inr (mkEdgePair_eq_of_inc hu₂ (Or.inr hr2) (Or.inl hv1))
      · have hnext : cyclicNext r = r₀ := a.injective (hr2.trans (hv1.symm.trans hr₀.symm))
        have hr : r = cyclicPrev r₀ := by rw [← hnext, cyclicPrev_cyclicNext]
        subst hr
        exact Or.inl (mkEdgePair_eq_of_inc hu₁ (Or.inr hr1) (Or.inl hv1))
      · have hnext : cyclicNext r = r₀ := a.injective (hr2.trans (hv2.symm.trans hr₀.symm))
        have hr : r = cyclicPrev r₀ := by rw [← hnext, cyclicPrev_cyclicNext]
        subst hr
        exact Or.inl (mkEdgePair_eq_of_inc hu₁ (Or.inl hr1) (Or.inr hv2))
      · have hr : r = r₀ := a.injective (hr1.trans (hv2.symm.trans hr₀.symm))
        subst hr
        exact Or.inr (mkEdgePair_eq_of_inc hu₂ (Or.inl hr2) (Or.inr hv2))
    · rintro (rfl | rfl)
      · refine ⟨(EdgePair.inc_mkEdgePair_iff hu₁ v).mpr (Or.inr rfl), ?_⟩
        rw [tourHasEdge_mkEdgePair_iff]
        exact ⟨cyclicPrev r₀, Or.inl ⟨rfl, by rw [cyclicNext_cyclicPrev, hr₀]⟩⟩
      · refine ⟨(EdgePair.inc_mkEdgePair_iff hu₂ v).mpr (Or.inr rfl), ?_⟩
        rw [tourHasEdge_mkEdgePair_iff]
        exact ⟨r₀, Or.inr ⟨hr₀, rfl⟩⟩
  calc
    (∑ e : EdgePair m with e.Inc v, edgeIndicator a e) =
        ∑ e : EdgePair m with e.Inc v ∧ tourHasEdge a e, (1 : ℝ) := by
      simp_rw [edgeIndicator_def, ← Finset.sum_filter]
      rw [Finset.filter_filter]
    _ = ((Finset.univ.filter (fun e : EdgePair m ↦ e.Inc v ∧ tourHasEdge a e)).card : ℝ) := by
      simp
    _ = (({e₁, e₂} : Finset (EdgePair m)).card : ℝ) := by rw [hfilter]
    _ = 2 := by
      rw [Finset.card_pair he₁_ne_e₂]
      norm_num

/-- Every Hamiltonian circuit `a : Equiv.Perm (Fin m)` on `m ≥ 3` vertices contains exactly `m`
undirected edges ($\sum_e x_e(\mathbf{a}) = m$). -/
theorem sum_edgeIndicator_eq_card {m : ℕ} (hm : 3 ≤ m) (a : Equiv.Perm (Fin m)) :
    (∑ e : EdgePair m, edgeIndicator a e) = m := by
  have hdouble :
      (∑ v : Fin m, ∑ e : EdgePair m with e.Inc v, edgeIndicator a e) =
        2 * ∑ e : EdgePair m, edgeIndicator a e := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter]
    have hverts : Finset.univ.filter (fun v : Fin m ↦ e.Inc v) = {e.1.1, e.1.2} := by
      ext v
      simp [EdgePair.inc_iff]
    simp only [Finset.sum_const, hverts, Finset.card_pair (ne_of_lt e.2), nsmul_eq_mul,
      Nat.cast_ofNat]
  have hlhs : (∑ v : Fin m, ∑ e : EdgePair m with e.Inc v, edgeIndicator a e) = (m : ℝ) * 2 := by
    simp_rw [sum_inc_edgeIndicator_eq_two hm a]
    simp
  linarith

/-- Reversal of a tour `a : Fin m → Fin m` (`r ↦ a ((m - r) mod m)`), fixing index `0` and reversing
the traversal direction of the remaining vertices. -/
def tourReverse {m : ℕ} (a : Fin m → Fin m) : Fin m → Fin m :=
  fun r ↦ a ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩

theorem tourReverse_def {m : ℕ} (a : Fin m → Fin m) :
    tourReverse a = fun r ↦ a ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩ := by
  rfl

@[simp]
theorem tourReverse_apply {m : ℕ} (a : Fin m → Fin m) (r : Fin m) :
    tourReverse a r = a ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩ := by
  rfl

private def revIdx {m : ℕ} (r : Fin m) : Fin m :=
  ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩

private lemma revIdx_involutive {m : ℕ} (r : Fin m) : revIdx (revIdx r) = r := by
  ext
  simp only [revIdx]
  have hr : r.1 < m := r.2
  by_cases h0 : r.1 = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m), show m - (m - r.1) = r.1 by omega,
      Nat.mod_eq_of_lt hr]

private lemma cyclicNext_revIdx_cyclicNext {m : ℕ} (r : Fin m) :
    cyclicNext (revIdx (cyclicNext r)) = revIdx r := by
  ext
  simp only [cyclicNext, revIdx]
  have hr : r.1 < m := r.2
  by_cases h0 : r.1 = 0
  · rw [h0, zero_add, Nat.sub_zero, Nat.mod_self]
    by_cases hm1 : m = 1
    · subst hm1; rfl
    · rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m),
        Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m)]
    by_cases hlast : r.1 + 1 = m
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < m)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : r.1 + 1 < m),
        Nat.mod_eq_of_lt (by omega : m - (r.1 + 1) < m),
        show m - (r.1 + 1) + 1 = m - r.1 by omega,
        Nat.mod_eq_of_lt (by omega : m - r.1 < m)]

@[simp]
theorem tourReverse_tourReverse {m : ℕ} (a : Fin m → Fin m) :
    tourReverse (tourReverse a) = a :=
  funext fun r ↦ congrArg a (revIdx_involutive r)

@[simp]
theorem tourHasEdge_tourReverse {m : ℕ} (a : Fin m → Fin m) (e : EdgePair m) :
    tourHasEdge (tourReverse a) e ↔ tourHasEdge a e := by
  have hdir : ∀ b : Fin m → Fin m, tourHasEdge b e → tourHasEdge (tourReverse b) e := by
    rintro b ⟨r, h⟩
    refine ⟨revIdx (cyclicNext r), ?_⟩
    have h1 : tourReverse b (revIdx (cyclicNext r)) = b (cyclicNext r) :=
      congrArg b (revIdx_involutive (cyclicNext r))
    have h2 : tourReverse b (cyclicNext (revIdx (cyclicNext r))) = b r :=
      congrArg b (congrArg revIdx (cyclicNext_revIdx_cyclicNext r) |>.trans (revIdx_involutive r))
    rw [h1, h2]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩
  exact ⟨fun h ↦ by simpa using hdir (tourReverse a) h, hdir a⟩

/-- Undirected edge-indicator coding is invariant under tour reversal (Section 2, L96). -/
@[simp]
theorem edgeIndicator_tourReverse {m : ℕ} (a : Fin m → Fin m) :
    edgeIndicator (tourReverse a) = edgeIndicator a := by
  ext e
  simp

@[simp]
theorem codeVec_tourReverse {m : ℕ} (a : Fin m → Fin m) :
    codeVec (tourReverse a) = codeVec a :=
  edgeIndicator_tourReverse a

/-- Cyclic shift of a tour `a : Fin m → Fin m` by `k` steps (`r ↦ a ((r + k) mod m)`). -/
def tourShift {m : ℕ} (k : ℕ) (a : Fin m → Fin m) : Fin m → Fin m :=
  fun r ↦ a ⟨(r.1 + k) % m, Nat.mod_lt _ r.pos⟩

theorem tourShift_def {m : ℕ} (k : ℕ) (a : Fin m → Fin m) :
    tourShift k a = fun r ↦ a ⟨(r.1 + k) % m, Nat.mod_lt _ r.pos⟩ := by
  rfl

@[simp]
theorem tourShift_apply {m : ℕ} (k : ℕ) (a : Fin m → Fin m) (r : Fin m) :
    tourShift k a r = a ⟨(r.1 + k) % m, Nat.mod_lt _ r.pos⟩ := by
  rfl

private def shiftIdx {m : ℕ} (k : ℕ) (r : Fin m) : Fin m :=
  ⟨(r.1 + k) % m, Nat.mod_lt _ r.pos⟩

private lemma shiftIdx_cyclicNext {m : ℕ} (k : ℕ) (r : Fin m) :
    shiftIdx k (cyclicNext r) = cyclicNext (shiftIdx k r) := by
  ext
  simp only [shiftIdx, cyclicNext, Nat.mod_add_mod]
  congr 1
  omega

private lemma shiftIdx_surjective {m : ℕ} (k : ℕ) :
    Function.Surjective (@shiftIdx m k) := by
  intro r
  have hm : 0 < m := r.pos
  let k' : ℕ := m - k % m
  refine ⟨shiftIdx k' r, ?_⟩
  ext
  simp only [shiftIdx]
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hk' : k' + k = m * (k / m + 1) := by
    have : k' + k % m = m := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt k hm))
    linarith
  rw [Nat.mod_add_mod, Nat.add_assoc, hk', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]

@[simp]
theorem tourHasEdge_tourShift {m : ℕ} (k : ℕ) (a : Fin m → Fin m) (e : EdgePair m) :
    tourHasEdge (tourShift k a) e ↔ tourHasEdge a e := by
  have hstep : ∀ r : Fin m,
      tourShift k a r = a (shiftIdx k r) ∧
        tourShift k a (cyclicNext r) = a (cyclicNext (shiftIdx k r)) :=
    fun r ↦ ⟨rfl, congrArg a (shiftIdx_cyclicNext k r)⟩
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨shiftIdx k r, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · rcases hstep r with ⟨h1, h2⟩
    rwa [h1, h2] at hr
  · obtain ⟨r, rfl⟩ := shiftIdx_surjective k s
    refine ⟨r, ?_⟩
    rcases hstep r with ⟨h1, h2⟩
    rwa [h1, h2]

/-- Undirected edge-indicator coding is invariant under cyclic shifts (Section 2, L96). -/
@[simp]
theorem edgeIndicator_tourShift {m : ℕ} (k : ℕ) (a : Fin m → Fin m) :
    edgeIndicator (tourShift k a) = edgeIndicator a := by
  ext e
  simp

@[simp]
theorem codeVec_tourShift {m : ℕ} (k : ℕ) (a : Fin m → Fin m) :
    codeVec (tourShift k a) = codeVec a :=
  edgeIndicator_tourShift k a

/-- A vertex sequence `a : Fin m → Fin m` is a Hamiltonian tour if it visits every vertex in `Fin m`
bijectively. -/
def IsHamiltonianTour {m : ℕ} (a : Fin m → Fin m) : Prop :=
  Function.Bijective a

theorem isHamiltonianTour_def {m : ℕ} (a : Fin m → Fin m) :
    IsHamiltonianTour a = Function.Bijective a := by
  rfl

@[simp]
theorem isHamiltonianTour_iff {m : ℕ} (a : Fin m → Fin m) :
    IsHamiltonianTour a ↔ Function.Bijective a := by
  rfl

theorem isHamiltonianTour_perm {m : ℕ} (a : Equiv.Perm (Fin m)) :
    IsHamiltonianTour (a : Fin m → Fin m) :=
  a.bijective

/-- The set of all Hamiltonian vertex tours on `Fin m`. -/
def hamiltonianTours (m : ℕ) : Set (Fin m → Fin m) :=
  {a | IsHamiltonianTour a}

theorem hamiltonianTours_def (m : ℕ) :
    hamiltonianTours m = {a | IsHamiltonianTour a} := by
  rfl

@[simp]
theorem mem_hamiltonianTours_iff {m : ℕ} (a : Fin m → Fin m) :
    a ∈ hamiltonianTours m ↔ IsHamiltonianTour a := by
  rfl

/-! ### 3. Route Cost $\tau(\mathbf{a})$, Linear Model Eq. (2), Bayesian Estimator Eq. (3),
Bayesian $D$-Optimality Eq. (4), and Relative $D$-Efficiency Eq. (5) -/

/-- True average route cost $\tau(\mathbf{a}) = \sum_{j < k} \beta_{jk}^* x_{jk}(\mathbf{a})$ of a
tour `a` under true edge travel costs `β_star` (Section 2, L96 and Theorem 4, L296). -/
def trueRouteCost {m : ℕ} (β_star : EdgePair m → ℝ) (a : Fin m → Fin m) : ℝ :=
  codeVec a ⬝ᵥ β_star

theorem trueRouteCost_def {m : ℕ} (β_star : EdgePair m → ℝ) (a : Fin m → Fin m) :
    trueRouteCost β_star a = codeVec a ⬝ᵥ β_star := by
  rfl

@[simp]
theorem trueRouteCost_apply {m : ℕ} (β_star : EdgePair m → ℝ) (a : Fin m → Fin m) :
    trueRouteCost β_star a = ∑ e : EdgePair m, edgeIndicator a e * β_star e := by
  rfl

theorem trueRouteCost_tourReverse {m : ℕ} (β_star : EdgePair m → ℝ) (a : Fin m → Fin m) :
    trueRouteCost β_star (tourReverse a) = trueRouteCost β_star a := by
  rw [trueRouteCost_def, codeVec_tourReverse, trueRouteCost_def]

theorem trueRouteCost_tourShift {m : ℕ} (k : ℕ) (β_star : EdgePair m → ℝ) (a : Fin m → Fin m) :
    trueRouteCost β_star (tourShift k a) = trueRouteCost β_star a := by
  rw [trueRouteCost_def, codeVec_tourShift, trueRouteCost_def]

/-- Predicate stating that `a_star` minimizes the true route cost $\tau(\mathbf{a})$ over a
candidate circuit family `S` (Eq. (1) `\label{eqn:optproblem}`). -/
def IsOptimalCircuit {m : ℕ} (β_star : EdgePair m → ℝ)
    (S : Set (Fin m → Fin m)) (a_star : Fin m → Fin m) : Prop :=
  a_star ∈ S ∧ ∀ a ∈ S, trueRouteCost β_star a_star ≤ trueRouteCost β_star a

theorem isOptimalCircuit_def {m : ℕ} (β_star : EdgePair m → ℝ)
    (S : Set (Fin m → Fin m)) (a_star : Fin m → Fin m) :
    IsOptimalCircuit β_star S a_star =
      (a_star ∈ S ∧ ∀ a ∈ S, trueRouteCost β_star a_star ≤ trueRouteCost β_star a) := by
  rfl

@[simp]
theorem isOptimalCircuit_iff {m : ℕ} (β_star : EdgePair m → ℝ)
    (S : Set (Fin m → Fin m)) (a_star : Fin m → Fin m) :
    IsOptimalCircuit β_star S a_star ↔
      a_star ∈ S ∧ ∀ a ∈ S, trueRouteCost β_star a_star ≤ trueRouteCost β_star a := by
  rfl

/-- The $n \times \binom{m}{2}$ coded design matrix $X_D$ of an $n$-run experimental design
`D : Fin n → (Fin m → Fin m)` (Section 3, L117). -/
def designMatrix {n m : ℕ} (D : Fin n → (Fin m → Fin m)) : Matrix (Fin n) (EdgePair m) ℝ :=
  Matrix.of fun i e ↦ codeVec (D i) e

theorem designMatrix_def {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    designMatrix D = Matrix.of fun i e ↦ codeVec (D i) e := by
  rfl

@[simp]
theorem designMatrix_apply {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (i : Fin n) (e : EdgePair m) :
    designMatrix D i e = edgeIndicator (D i) e := by
  rfl

@[simp]
theorem designMatrix_mulVec_apply {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (β : EdgePair m → ℝ) (i : Fin n) :
    (designMatrix D *ᵥ β) i = trueRouteCost β (D i) := by
  rfl

/-- Unnormalized Gram matrix $X_D^{\mathsf{T}} X_D$ of an $n$-run design `D` (Section 3, L119 &
Eq. (4) `\label{eqn:phiD}`). -/
def designGramMatrix {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    Matrix (EdgePair m) (EdgePair m) ℝ :=
  ProbabilityTheory.gramMatrix (designMatrix D)

theorem designGramMatrix_def {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    designGramMatrix D = ProbabilityTheory.gramMatrix (designMatrix D) := by
  rfl

theorem designGramMatrix_eq_transpose_mul {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    designGramMatrix D = (designMatrix D)ᵀ * designMatrix D := by
  rfl

@[simp]
theorem designGramMatrix_apply {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (e₁ e₂ : EdgePair m) :
    designGramMatrix D e₁ e₂ = ∑ i : Fin n, edgeIndicator (D i) e₁ * edgeIndicator (D i) e₂ := by
  simp [designGramMatrix, ProbabilityTheory.gramMatrix_apply]

theorem designGramMatrix_eq_sum_elemInfoMatrix {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    designGramMatrix D = ∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (codeVec (D i)) := by
  ext e₁ e₂
  simp [designGramMatrix_apply, Matrix.sum_apply, ProbabilityTheory.elemInfoMatrix_apply]

theorem designGramMatrix_isSymm {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designGramMatrix D).IsSymm :=
  ProbabilityTheory.gramMatrix_isSymm (designMatrix D)

@[simp]
theorem designGramMatrix_transpose {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designGramMatrix D)ᵀ = designGramMatrix D :=
  designGramMatrix_isSymm D

theorem designGramMatrix_posSemidef {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designGramMatrix D).PosSemidef :=
  ProbabilityTheory.gramMatrix_posSemidef (designMatrix D)

/-- Normalized moment matrix $M(D) = \frac{1}{n} X_D^{\mathsf{T}} X_D$ of an $n$-run design `D`
(Theorem 2, L142; Section 4.1, Eq. (5), L316). -/
noncomputable def designMomentMatrix {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    Matrix (EdgePair m) (EdgePair m) ℝ :=
  (n : ℝ)⁻¹ • designGramMatrix D

theorem designMomentMatrix_def {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    designMomentMatrix D = (n : ℝ)⁻¹ • designGramMatrix D := by
  rfl

@[simp]
theorem designMomentMatrix_apply {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (e₁ e₂ : EdgePair m) :
    designMomentMatrix D e₁ e₂ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, edgeIndicator (D i) e₁ * edgeIndicator (D i) e₂ := by
  simp [designMomentMatrix]

theorem designMomentMatrix_isSymm {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designMomentMatrix D).IsSymm := by
  rw [Matrix.IsSymm, designMomentMatrix_def, Matrix.transpose_smul, designGramMatrix_transpose]

@[simp]
theorem designMomentMatrix_transpose {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designMomentMatrix D)ᵀ = designMomentMatrix D :=
  designMomentMatrix_isSymm D

theorem designMomentMatrix_posSemidef {n m : ℕ} (D : Fin n → (Fin m → Fin m)) :
    (designMomentMatrix D).PosSemidef :=
  (designGramMatrix_posSemidef D).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Bridge between the normalized exact-design moment matrix `designMomentMatrix D` and the
canonical approximate-design Fisher information matrix `ProbabilityTheory.infoMatrix` of the
empirical design `ProbabilityTheory.DiscreteDesign.empiricalFin hn D`. -/
theorem designMomentMatrix_eq_infoMatrix_empiricalFin {n m : ℕ} (hn : 0 < n)
    (D : Fin n → (Fin m → Fin m)) :
    designMomentMatrix D =
      ProbabilityTheory.infoMatrix codeVec
        (ProbabilityTheory.DiscreteDesign.empiricalFin hn D) := by
  rw [ProbabilityTheory.infoMatrix_empiricalFin hn codeVec D, designMomentMatrix_def,
    designGramMatrix_eq_sum_elemInfoMatrix]

/-- Linear edge-effect observation vector
$\mathbf{Y} = X_D \boldsymbol{\beta} + \boldsymbol{\epsilon}$ from Model (2)
(`\label{eqn:edgemodel}`, L110). -/
def observedCostVec {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (β : EdgePair m → ℝ) (ε : Fin n → ℝ) : Fin n → ℝ :=
  designMatrix D *ᵥ β + ε

theorem observedCostVec_def {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (β : EdgePair m → ℝ) (ε : Fin n → ℝ) :
    observedCostVec D β ε = designMatrix D *ᵥ β + ε := by
  rfl

@[simp]
theorem observedCostVec_apply {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (β : EdgePair m → ℝ) (ε : Fin n → ℝ) (i : Fin n) :
    observedCostVec D β ε i = trueRouteCost β (D i) + ε i := by
  rfl

/-- Bayesian posterior mean / ridge parameter estimator
$\hat{\boldsymbol{\beta}} = (X^{\mathsf{T}} X + R)^{-1}
(X^{\mathsf{T}} \mathbf{Y} + R \boldsymbol{\mu})$ from Eq. (3) (`\label{eqn:paramest}`, L119). -/
noncomputable def bayesEstimator {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ)
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ : EdgePair m → ℝ) (Y : Fin n → ℝ) : EdgePair m → ℝ :=
  (Xᵀ * X + R)⁻¹ *ᵥ (Xᵀ *ᵥ Y + R *ᵥ μ)

theorem bayesEstimator_def {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ)
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ : EdgePair m → ℝ) (Y : Fin n → ℝ) :
    bayesEstimator X R μ Y = (Xᵀ * X + R)⁻¹ *ᵥ (Xᵀ *ᵥ Y + R *ᵥ μ) := by
  rfl

@[simp]
theorem bayesEstimator_apply {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ)
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ : EdgePair m → ℝ) (Y : Fin n → ℝ) (e : EdgePair m) :
    bayesEstimator X R μ Y e = ((Xᵀ * X + R)⁻¹ *ᵥ (Xᵀ *ᵥ Y + R *ᵥ μ)) e := by
  rfl

/-- When the prior precision matrix is `R = 0`, `bayesEstimator` specializes to the canonical
multivariate ordinary least-squares estimator `ProbabilityTheory.multipleOlsEstimate`. -/
theorem bayesEstimator_zero_prior {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ) (μ : EdgePair m → ℝ) (Y : Fin n → ℝ) :
    bayesEstimator X 0 μ Y = ProbabilityTheory.multipleOlsEstimate X Y := by
  simp [bayesEstimator_def, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.gramMatrix_def]

/-- Predicted total travel cost
$\hat{y}(\mathbf{a}) = \mathbf{x}(\mathbf{a})^{\mathsf{T}} \hat{\boldsymbol{\beta}}$ for a circuit
`a` under estimated edge coefficients `β_hat` (Theorem 4, L296 & L530). -/
def predictedRouteCost {m : ℕ} (β_hat : EdgePair m → ℝ) (a : Fin m → Fin m) : ℝ :=
  codeVec a ⬝ᵥ β_hat

theorem predictedRouteCost_def {m : ℕ} (β_hat : EdgePair m → ℝ) (a : Fin m → Fin m) :
    predictedRouteCost β_hat a = codeVec a ⬝ᵥ β_hat := by
  rfl

@[simp]
theorem predictedRouteCost_apply {m : ℕ} (β_hat : EdgePair m → ℝ) (a : Fin m → Fin m) :
    predictedRouteCost β_hat a = ∑ e : EdgePair m, edgeIndicator a e * β_hat e := by
  rfl

theorem predictedRouteCost_eq_trueRouteCost {m : ℕ}
    (β_hat : EdgePair m → ℝ) (a : Fin m → Fin m) :
    predictedRouteCost β_hat a = trueRouteCost β_hat a := by
  rfl

theorem abs_predictedRouteCost_sub_trueRouteCost_le {m : ℕ}
    (β_hat β_star : EdgePair m → ℝ) (a : Fin m → Fin m) :
    |predictedRouteCost β_hat a - trueRouteCost β_star a| ≤
      ∑ e : EdgePair m, |β_hat e - β_star e| := by
  rw [predictedRouteCost_apply, trueRouteCost_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (edgeIndicator_nonneg a e)]
  exact mul_le_of_le_one_left (abs_nonneg _) (edgeIndicator_le_one a e)

/-- Unnormalized Bayesian $D$-optimality criterion $\phi(D) = |X_D^{\mathsf{T}} X_D + R|$
from Eq. (4) (`\label{eqn:phiD}`, L127). -/
noncomputable def bayesDOptimality {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) : ℝ :=
  (designGramMatrix D + R).det

theorem bayesDOptimality_def {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) :
    bayesDOptimality R D = (designGramMatrix D + R).det := by
  rfl

@[simp]
theorem bayesDOptimality_apply {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) :
    bayesDOptimality R D = (designGramMatrix D + R).det := by
  rfl

/-- Moment-matrix Bayesian $D$-optimality criterion $|M + R|$ evaluated on a design moment matrix
$M \in \mathbb{R}^{\binom{m}{2} \times \binom{m}{2}}$ (Section 3.1, L128 & Section 4.1, L316). -/
noncomputable def momentBayesDCriterion {m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M : Matrix (EdgePair m) (EdgePair m) ℝ) : ℝ :=
  (M + R).det

theorem momentBayesDCriterion_def {m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M : Matrix (EdgePair m) (EdgePair m) ℝ) :
    momentBayesDCriterion R M = (M + R).det := by
  rfl

@[simp]
theorem momentBayesDCriterion_apply {m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M : Matrix (EdgePair m) (EdgePair m) ℝ) :
    momentBayesDCriterion R M = (M + R).det := by
  rfl

/-- Relative Bayesian $D$-efficiency
$\left(\frac{|X_D^{\mathsf{T}} X_D / n + R|}{|M_f + R|}\right)^{1 / \binom{m}{2}}$ of an $n$-run
design `D` relative to the full-design moment matrix `M_f` (Section 4.1, Eq. (5), L316). -/
noncomputable def relativeDEfficiency {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M_f : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) : ℝ :=
  ((designMomentMatrix D + R).det / (M_f + R).det) ^ (1 / (m.choose 2 : ℝ))

theorem relativeDEfficiency_def {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M_f : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) :
    relativeDEfficiency R M_f D =
      ((designMomentMatrix D + R).det / (M_f + R).det) ^ (1 / (m.choose 2 : ℝ)) := by
  rfl

@[simp]
theorem relativeDEfficiency_apply {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M_f : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m)) :
    relativeDEfficiency R M_f D =
      ((designMomentMatrix D + R).det / (M_f + R).det) ^ (1 / (m.choose 2 : ℝ)) := by
  rfl

/-- Any fractional design `D` whose moment matrix matches `(M_f + R).det ≠ 0` achieves relative
Bayesian $D$-efficiency equal to `1` (Section 4.1, L317). -/
theorem relativeDEfficiency_self_eq_one {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M_f : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m))
    (heq : (designMomentMatrix D + R).det = (M_f + R).det)
    (hne : (M_f + R).det ≠ 0) :
    relativeDEfficiency R M_f D = 1 := by
  rw [relativeDEfficiency_def, heq, div_self hne, Real.one_rpow]

theorem relativeDEfficiency_nonneg {n m : ℕ}
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (M_f : Matrix (EdgePair m) (EdgePair m) ℝ)
    (D : Fin n → (Fin m → Fin m))
    (hnum : 0 ≤ (designMomentMatrix D + R).det)
    (hden : 0 ≤ (M_f + R).det) :
    0 ≤ relativeDEfficiency R M_f D :=
  Real.rpow_nonneg (div_nonneg hnum hden) _

end Papers.arxiv_2410_17392
