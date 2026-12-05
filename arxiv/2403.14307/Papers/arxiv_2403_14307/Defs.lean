module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Core Definitions, Ising Model, Cavity Function, and Non-Backtracking Matrix

Foundational definitions and analytic APIs for the ferromagnetic Ising model on random
multiregular (`k`-regular) graphs, following Alberici–Contucci–Mingione–Zimmaro
(`arXiv:2403.14307v1`, `Draft2.tex` Sections 2, 3, and Appendix).

## Main declarations
- Multiregular parameters and random graphs: `classDeg`, `EdgeIdx`, `EdgeIdx.rev`,
  `neighborClasses`, `IsFeasibleMultiregular`, `classCard`, `IsAdmissibleN`, `admissibleFilter`,
  `VertexSet`, `IsKRegularGraph`, `kRegularGraphs`, `uniformFinsetMeasure`,
  `randomKRegularMeasure`, `kRegularGraphsWithEdge`, `randomKRegularEdgeMeasure`.
- Ising model on class-labeled graphs: `IsFerromagneticCoupling`, `graphCouplingMatrix`,
  `isingHamiltonian_graphCouplingMatrix`, `graphMagnetization`, `graphTwoPointCorr`,
  `graphPartition`, `graphPressure`, and isomorphism invariance lemmas.
- Cavity function, belief-propagation recursion, and Bethe pressure: `cavityF`, `cavityFEReal`,
  `hasDerivAt_cavityF`, `deriv_cavityF_le_tanh`, `hasDerivAt_deriv_cavityF`,
  `secondDeriv_cavityF_nonpos`, `cavityF_sub_le_tanh_mul`, `deriv_cavityF_mul_lt`,
  `tendsto_cavityF_atTop`, `tendsto_cavityF_atBot`, `bpStep`, `bpStepEReal`, `bpIter`,
  `bpIterReal`, `IsBPFixedPoint`, `rootCavity`, `rootMagnetization`, `edgeCorrelationLimit`,
  `bethePressure`.
- Non-backtracking matrices and cyclicity: `nonBacktrackingMatrix`,
  `unweightedNonBacktrackingMatrix`, `nonBacktrackingSpectralRadius`, `unweightedSpectralRadius`,
  `IsPlusAdj`, `IsMinusAdj`, `IsSimplyCyclicLiteral`, `IsSimplyCyclic`.

## Source correspondence
In `Draft2.tex` (`arXiv:2403.14307v1`):
- Section 2 (`Draft2.tex:119-150`): `classDeg`, `EdgeIdx`, `neighborClasses`,
  `IsFeasibleMultiregular`, `classCard`, `IsAdmissibleN`, `admissibleFilter`, `VertexSet`,
  `IsKRegularGraph`, `kRegularGraphs`, `randomKRegularMeasure`, `kRegularGraphsWithEdge`,
  `randomKRegularEdgeMeasure`.
- Section 2 (`Draft2.tex:151-160`): `IsFerromagneticCoupling`,
  `graphCouplingMatrix`, `isingHamiltonian_graphCouplingMatrix`, `graphMagnetization`,
  `graphTwoPointCorr`, `graphPartition`, `graphPressure`.
- Section 2–3 (`Draft2.tex:175-226`, `632-658`): `cavityF`,
  `cavityFEReal`, `bpStep`, `bpStepEReal`, `bpIter`, `bpIterReal`, `IsBPFixedPoint`, `rootCavity`,
  `rootMagnetization`, `edgeCorrelationLimit`, `bethePressure`.
- Section 2 & Appendix (`Draft2.tex:231-243`, `355-364`, `1596-1602`): `nonBacktrackingMatrix`,
  `unweightedNonBacktrackingMatrix`,
  `nonBacktrackingSpectralRadius`, `unweightedSpectralRadius`, `IsPlusAdj`, `IsMinusAdj`,
  `IsSimplyCyclicLiteral`, `IsSimplyCyclic`.

## Formalization Notes
In `Draft2.tex:1597`, the vertex-relabeling clause is commented out
in the compiled text; this module defines both the literal predicate `IsSimplyCyclicLiteral` and
the relabeling-invariant predicate `IsSimplyCyclic`.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Multiregular Graph Parameters -/

section MultiregularParams

/-- Total vertex degree $k_a = \sum_{b=1}^n k_{ab}$ for vertices of class $a$. -/
def classDeg {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) : ℕ := ∑ b : Fin n, k a b
theorem classDeg_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) :
    classDeg k a = ∑ b : Fin n, k a b := rfl

/-- Directed edges $\mathcal{E} = \{(a, b) : k_{ab} \neq 0\}$ of the class graph $\mathcal{G}$. -/
abbrev EdgeIdx {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) := {p : Fin n × Fin n // k p.1 p.2 ≠ 0}

/-- Reverse directed class edge $(b, a)$ of $(a, b) \in \mathcal{E}$ when $k$ has symmetric support.
-/
def EdgeIdx.rev {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e : EdgeIdx k) : EdgeIdx k :=
  ⟨(e.1.2, e.1.1), (hsym e.1.1 e.1.2).mp e.2⟩

@[simp] theorem EdgeIdx.rev_val {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e : EdgeIdx k) :
    (e.rev hsym).1 = (e.1.2, e.1.1) := rfl

@[simp] theorem EdgeIdx.rev_rev {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e : EdgeIdx k) :
    (e.rev hsym).rev hsym = e := Subtype.ext rfl

/-- Set of neighboring classes $\mathcal{E}_a = \{b : k_{ab} \neq 0\}$ of class $a$. -/
def neighborClasses {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun b ↦ k a b ≠ 0
theorem neighborClasses_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) :
    neighborClasses k a = Finset.univ.filter fun b ↦ k a b ≠ 0 := rfl
@[simp] theorem mem_neighborClasses {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {a b : Fin n} :
    b ∈ neighborClasses k a ↔ k a b ≠ 0 := by simp [neighborClasses]

/-- Standing feasibility conditions on $(\mathbf{k}, \boldsymbol{\alpha})$: irreducibility of
$\mathbf{k}$, $\alpha_a > 0$, $\sum_a \alpha_a = 1$, and $\alpha_a k_{ab} = \alpha_b k_{ba}$. -/
def IsFeasibleMultiregular {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) : Prop :=
  (k.map (Nat.cast : ℕ → ℝ)).IsIrreducible ∧ (∀ a, 0 < α a) ∧
    (∑ a : Fin n, α a = 1) ∧ (∀ a b, α a * k a b = α b * k b a)
theorem isFeasibleMultiregular_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) :
    IsFeasibleMultiregular k α = ((k.map (Nat.cast : ℕ → ℝ)).IsIrreducible ∧ (∀ a, 0 < α a) ∧
      (∑ a : Fin n, α a = 1) ∧ (∀ a b, α a * k a b = α b * k b a)) := rfl

section FeasibleAPI
variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}

theorem IsFeasibleMultiregular.irreducible (h : IsFeasibleMultiregular k α) :
    (k.map (Nat.cast : ℕ → ℝ)).IsIrreducible := h.1
theorem IsFeasibleMultiregular.alpha_pos (h : IsFeasibleMultiregular k α) (a : Fin n) :
    0 < α a := h.2.1 a
theorem IsFeasibleMultiregular.sum_alpha (h : IsFeasibleMultiregular k α) :
    ∑ a : Fin n, α a = 1 := h.2.2.1
theorem IsFeasibleMultiregular.detailed_balance (h : IsFeasibleMultiregular k α) (a b : Fin n) :
    α a * k a b = α b * k b a := h.2.2.2 a b

/-- Feasibility implies `Nonempty (Fin n)` since $\sum_a \alpha_a = 1$. -/
theorem IsFeasibleMultiregular.nonempty_fin (h : IsFeasibleMultiregular k α) :
    Nonempty (Fin n) := by
  by_contra hne
  have _ : IsEmpty (Fin n) := not_nonempty_iff.mp hne
  have hsum := h.sum_alpha; simp [Finset.univ_eq_empty] at hsum

/-- Detailed balance with positive $\boldsymbol{\alpha}$ makes the support of $\mathbf{k}$
symmetric. -/
theorem IsFeasibleMultiregular.k_ne_zero_iff (h : IsFeasibleMultiregular k α) (a b : Fin n) :
    k a b ≠ 0 ↔ k b a ≠ 0 := by
  have ha := (h.alpha_pos a).ne'; have hb := (h.alpha_pos b).ne'
  have hbal := h.detailed_balance a b
  constructor <;> intro hne heq
  · rw [heq, Nat.cast_zero, mul_zero] at hbal
    exact hne (Nat.cast_eq_zero.mp ((mul_eq_zero.mp hbal).resolve_left ha))
  · rw [heq, Nat.cast_zero, mul_zero] at hbal
    exact hne (Nat.cast_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left hb))

private lemma exists_hom_of_pos_length {V : Type*} [Quiver V] {i j : V} (p : Quiver.Path i j)
    (hp : 0 < p.length) : ∃ b : V, Nonempty (i ⟶ b) := by
  induction p with
  | nil => exact absurd hp (lt_irrefl 0)
  | @cons b c q e ih => cases q with | nil => exact ⟨c, ⟨e⟩⟩ | cons _ _ => exact ih (Nat.succ_pos _)

/-- Irreducibility ensures every class $a$ has a neighbor $b$ with $k_{ab} \neq 0$. -/
theorem IsFeasibleMultiregular.exists_neighbor (h : IsFeasibleMultiregular k α) (a : Fin n) :
    ∃ b : Fin n, k a b ≠ 0 := by
  let _ : Quiver (Fin n) := (k.map (Nat.cast : ℕ → ℝ)).toQuiver
  obtain ⟨p, hp⟩ := h.irreducible.connected a a
  obtain ⟨b, ⟨e⟩⟩ := exists_hom_of_pos_length p hp
  exact ⟨b, (Nat.cast_pos.mp (e.down : (0 : ℝ) < (k a b : ℝ))).ne'⟩

/-- Every class in a feasible multiregular model has strictly positive total degree. -/
theorem IsFeasibleMultiregular.classDeg_pos (h : IsFeasibleMultiregular k α) (a : Fin n) :
    0 < classDeg k a := by
  obtain ⟨b, hab⟩ := h.exists_neighbor a
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hab)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))

/-- The directed class edge set `EdgeIdx k` is nonempty for every feasible model. -/
theorem IsFeasibleMultiregular.nonempty_edgeIdx (h : IsFeasibleMultiregular k α) :
    Nonempty (EdgeIdx k) := by
  obtain ⟨a⟩ := h.nonempty_fin; obtain ⟨b, hab⟩ := h.exists_neighbor a; exact ⟨⟨(a, b), hab⟩⟩

/-- Every class proportion satisfies $\alpha_a \le 1$. -/
theorem IsFeasibleMultiregular.alpha_le_one (h : IsFeasibleMultiregular k α) (a : Fin n) :
    α a ≤ 1 :=
  (Finset.single_le_sum (fun b _ ↦ (h.alpha_pos b).le) (Finset.mem_univ a)).trans_eq h.sum_alpha

/-- Reverse directed class edge map induced by feasibility. -/
def IsFeasibleMultiregular.edgeSymm (h : IsFeasibleMultiregular k α) (e : EdgeIdx k) : EdgeIdx k :=
  e.rev h.k_ne_zero_iff
@[simp] theorem IsFeasibleMultiregular.edgeSymm_val (h : IsFeasibleMultiregular k α)
    (e : EdgeIdx k) : (h.edgeSymm e).1 = (e.1.2, e.1.1) := rfl
@[simp] theorem IsFeasibleMultiregular.edgeSymm_edgeSymm (h : IsFeasibleMultiregular k α)
    (e : EdgeIdx k) : h.edgeSymm (h.edgeSymm e) = e := Subtype.ext rfl

end FeasibleAPI

/-- Integer cardinality $N_a = (\alpha_a N).\mathrm{num}.\mathrm{toNat}$ of class $V_N^{(a)}$. -/
def classCard {n : ℕ} (α : Fin n → ℚ) (N : ℕ) (a : Fin n) : ℕ := (α a * N).num.toNat
theorem classCard_def {n : ℕ} (α : Fin n → ℚ) (N : ℕ) (a : Fin n) :
    classCard α N a = (α a * N).num.toNat := rfl

/-- Admissibility conditions (iii)–(iv) on system size $N$: $N > 0$, $\alpha_a N \in \mathbb{Z}$,
and $N_a k_{aa}$ is even for all $a$. -/
def IsAdmissibleN {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ) : Prop :=
  0 < N ∧ (∀ a, (α a * N).den = 1) ∧ (∀ a, Even (classCard α N a * k a a))
theorem isAdmissibleN_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ) :
    IsAdmissibleN k α N =
      (0 < N ∧ (∀ a, (α a * N).den = 1) ∧ (∀ a, Even (classCard α N a * k a a))) := rfl

section AdmissibleAPI
variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}

/-- For admissible $N$ and $\alpha_a \ge 0$, `(classCard α N a : ℚ) = α a * N`. -/
theorem IsAdmissibleN.classCard_cast (hN : IsAdmissibleN k α N) {a : Fin n} (hα : 0 ≤ α a) :
    (classCard α N a : ℚ) = α a * N := by
  have hnonneg : 0 ≤ (α a * N).num := Rat.num_nonneg.mpr (mul_nonneg hα (Nat.cast_nonneg N))
  rw [classCard_def, ← Rat.num_div_den (α a * N), hN.2.1 a, Nat.cast_one, div_one]
  exact_mod_cast Int.toNat_of_nonneg hnonneg

/-- Real-valued cast `(classCard α N a : ℝ) = (α a : ℝ) * N`. -/
theorem IsAdmissibleN.classCard_cast_real (hN : IsAdmissibleN k α N) {a : Fin n} (hα : 0 ≤ α a) :
    (classCard α N a : ℝ) = (α a : ℝ) * N := by exact_mod_cast hN.classCard_cast hα

/-- Every vertex class is nonempty for admissible $N$ when $\alpha_a > 0$. -/
theorem IsAdmissibleN.classCard_pos (hN : IsAdmissibleN k α N) (hα : ∀ a, 0 < α a) (a : Fin n) :
    0 < classCard α N a := by
  have hq : (0 : ℚ) < (classCard α N a : ℚ) := by
    rw [hN.classCard_cast (hα a).le]; exact mul_pos (hα a) (Nat.cast_pos.mpr hN.1)
  exact Nat.cast_pos.mp hq

/-- Class cardinalities sum to $N$ whenever $\alpha_a \ge 0$ and $\sum_a \alpha_a = 1$. -/
theorem IsAdmissibleN.sum_classCard (hN : IsAdmissibleN k α N) (hα0 : ∀ a, 0 ≤ α a)
    (hα1 : ∑ a : Fin n, α a = 1) : ∑ a : Fin n, classCard α N a = N := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sum]; simp_rw [hN.classCard_cast (hα0 _)]; rw [← Finset.sum_mul, hα1, one_mul]

/-- Detailed balance on finite class cardinalities: $N_a k_{ab} = N_b k_{ba}$. -/
theorem IsAdmissibleN.balance (hN : IsAdmissibleN k α N) (hα0 : ∀ a, 0 ≤ α a)
    (hbal : ∀ a b, α a * k a b = α b * k b a) (a b : Fin n) :
    classCard α N a * k a b = classCard α N b * k b a := by
  apply Nat.cast_injective (R := ℚ)
  push_cast; rw [hN.classCard_cast (hα0 a), hN.classCard_cast (hα0 b)]
  linear_combination (N : ℚ) * hbal a b

end AdmissibleAPI

/-- Filter of admissible system sizes tending to infinity. -/
def admissibleFilter {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N | IsAdmissibleN k α N}
theorem admissibleFilter_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) :
    admissibleFilter k α = Filter.atTop ⊓ Filter.principal {N | IsAdmissibleN k α N} := rfl

/-- Along `admissibleFilter k α`, system sizes eventually satisfy `IsAdmissibleN k α N`. -/
theorem eventually_admissibleFilter {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) :
    ∀ᶠ N in admissibleFilter k α, IsAdmissibleN k α N :=
  Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)

/-- `admissibleFilter k α` refines `Filter.atTop`. -/
theorem admissibleFilter_le_atTop {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) :
    admissibleFilter k α ≤ Filter.atTop := inf_le_left

/-- Arbitrarily large admissible sizes $N$ exist for every feasible multiregular specification. -/
theorem IsFeasibleMultiregular.admissibleFilter_neBot {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (h : IsFeasibleMultiregular k α) : (admissibleFilter k α).NeBot := by
  rw [admissibleFilter_def, Filter.inf_principal_neBot_iff]
  intro s hs; obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  let D : ℕ := 2 * ∏ a : Fin n, (α a).den
  have hDpos : 0 < D := mul_pos two_pos (Finset.prod_pos fun a _ ↦ (α a).den_pos)
  let N : ℕ := (M + 1) * D
  have hMN : M ≤ N := (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ hDpos)
  have hmul_int : ∀ a : Fin n, ∃ m : ℕ, α a * (N : ℚ) = ((2 * m : ℕ) : ℚ) := fun a ↦ by
    let q : ℕ := ∏ b ∈ Finset.univ.erase a, (α b).den
    have hprod : (∏ b : Fin n, (α b).den) = (α a).den * q :=
      (Finset.mul_prod_erase Finset.univ (fun b ↦ (α b).den) (Finset.mem_univ a)).symm
    have hN_eq : N = (α a).den * (2 * ((M + 1) * q)) := by
      change (M + 1) * (2 * ∏ b : Fin n, (α b).den) = _; rw [hprod]; ring
    have hnum_pos : 0 < (α a).num := Rat.num_pos.mpr (h.alpha_pos a)
    have hden_ne : ((α a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (α a).den_nz
    have htoNat : ((α a).num.toNat : ℚ) = ((α a).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    refine ⟨(α a).num.toNat * ((M + 1) * q), ?_⟩
    conv_lhs => rw [← Rat.num_div_den (α a), hN_eq]
    push_cast; rw [htoNat]; field_simp [hden_ne]
  refine ⟨N, hM N hMN, mul_pos (Nat.succ_pos M) hDpos, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hmul_int a; rw [hm, Rat.den_natCast]
  · obtain ⟨m, hm⟩ := hmul_int a
    have hcard : classCard α N a = 2 * m := by
      rw [classCard_def, hm, Rat.num_natCast, Int.toNat_natCast]
    rw [hcard, mul_assoc]; exact ⟨m * k a a, by ring⟩

/-- Partitioned vertex set $V_N = \bigsqcup_{a=1}^n V_N^{(a)}$ with $|V_N^{(a)}| = N_a$. -/
abbrev VertexSet {n : ℕ} (α : Fin n → ℚ) (N : ℕ) := Σ a : Fin n, Fin (classCard α N a)

/-- The cardinality of `VertexSet α N` equals $N$ for admissible $N$. -/
theorem card_vertexSet {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    (hN : IsAdmissibleN k α N) (hα0 : ∀ a, 0 ≤ α a) (hα1 : ∑ a : Fin n, α a = 1) :
    Fintype.card (VertexSet α N) = N := by
  simp only [Fintype.card_sigma, Fintype.card_fin]; exact hN.sum_classCard hα0 hα1

/-- A simple graph $G$ on $V_N$ is $\mathbf{k}$-regular if every vertex of class $a$ has exactly
$k_{ab}$ neighbors of class $b$ for all $a, b$. -/
def IsKRegularGraph {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ)
    (G : SimpleGraph (VertexSet α N)) : Prop :=
  ∀ (v : VertexSet α N) (b : Fin n),
    Set.ncard {w : VertexSet α N | w.1 = b ∧ G.Adj v w} = k v.1 b
theorem isKRegularGraph_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ)
    (G : SimpleGraph (VertexSet α N)) :
    IsKRegularGraph k α N G = ∀ (v : VertexSet α N) (b : Fin n),
      Set.ncard {w : VertexSet α N | w.1 = b ∧ G.Adj v w} = k v.1 b := rfl

/-- `Finset.card` characterization of `IsKRegularGraph` when adjacency is decidable. -/
theorem isKRegularGraph_iff_card {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj] :
    IsKRegularGraph k α N G ↔ ∀ (v : VertexSet α N) (b : Fin n),
      (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ G.Adj v w).card = k v.1 b := by
  have hset : ∀ (v : VertexSet α N) (b : Fin n),
      ({w : VertexSet α N | w.1 = b ∧ G.Adj v w} : Set (VertexSet α N)) =
        ↑(Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ G.Adj v w) := fun _ _ ↦ by
    ext w; simp
  simp_rw [isKRegularGraph_def, hset, Set.ncard_coe_finset]

/-- In a $\mathbf{k}$-regular graph, every vertex $v$ has total degree `classDeg k v.1`. -/
theorem IsKRegularGraph.degree_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj]
    (hG : IsKRegularGraph k α N G) (v : VertexSet α N) : G.degree v = classDeg k v.1 := by
  rw [classDeg_def, SimpleGraph.degree]
  have hpart : G.neighborFinset v = Finset.univ.biUnion fun b : Fin n ↦
      Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ G.Adj v w := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ ↦ isKRegularGraph_iff_card.mp hG v b
  · intro b₁ _ b₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hw₁).2.1.symm.trans (Finset.mem_filter.mp hw₂).2.1

private lemma isKRegularGraph_of_iso {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G₁ G₂ : SimpleGraph (VertexSet α N)} (e : G₁ ≃g G₂) (hcls : ∀ v, (e v).1 = v.1)
    (h : IsKRegularGraph k α N G₁) : IsKRegularGraph k α N G₂ := by
  classical
  rw [isKRegularGraph_iff_card] at h ⊢; intro v b
  have hbij : (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ G₂.Adj v w).card =
      (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ G₁.Adj (e.symm v) w).card := by
    refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_)
      (fun _ _ _ _ heq ↦ e.symm.injective heq) (fun w hw ↦ ?_)
    · obtain ⟨_, hwb, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, e.symm.map_adj_iff.mpr hadj⟩
      have := hcls (e.symm w); simpa [hwb] using this.symm
    · obtain ⟨_, hwb, hadj⟩ := Finset.mem_filter.mp hw
      exact ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcls, hwb],
        by simpa using e.map_adj_iff.mpr hadj⟩, e.symm_apply_apply w⟩
  rw [hbij, h (e.symm v) b]; congr 1; have := hcls (e.symm v); simpa using this.symm

/-- `IsKRegularGraph` is invariant under class-preserving graph isomorphisms. -/
theorem isKRegularGraph_iff_of_iso {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G₁ G₂ : SimpleGraph (VertexSet α N)} (e : G₁ ≃g G₂) (hcls : ∀ v, (e v).1 = v.1) :
    IsKRegularGraph k α N G₁ ↔ IsKRegularGraph k α N G₂ :=
  ⟨isKRegularGraph_of_iso e hcls,
    isKRegularGraph_of_iso e.symm fun v ↦ by have := hcls (e.symm v); simpa using this.symm⟩

/-- Finite set of all $\mathbf{k}$-regular simple graphs on `VertexSet α N`. -/
noncomputable def kRegularGraphs {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ) :
    Finset (SimpleGraph (VertexSet α N)) := by
  classical
  let _ : Fintype (SimpleGraph (VertexSet α N)) := Fintype.ofFinite _
  exact Finset.univ.filter (IsKRegularGraph k α N)

@[simp] theorem mem_kRegularGraphs {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G : SimpleGraph (VertexSet α N)} : G ∈ kRegularGraphs k α N ↔ IsKRegularGraph k α N G := by
  classical simp [kRegularGraphs]

/-- Uniform probability measure (zero when $S = \emptyset$) on a finite subset $S \subseteq \Omega$
with the discrete $\sigma$-algebra `⊤`. -/
noncomputable def uniformFinsetMeasure {Ω : Type*} (S : Finset Ω) : @MeasureTheory.Measure Ω ⊤ :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, @MeasureTheory.Measure.dirac Ω ⊤ x
theorem uniformFinsetMeasure_def {Ω : Type*} (S : Finset Ω) :
    uniformFinsetMeasure S = (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, @MeasureTheory.Measure.dirac Ω ⊤ x := rfl

/-- `uniformFinsetMeasure S` is a probability measure whenever $S$ is nonempty. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {Ω : Type*} {S : Finset Ω} (hS : S.Nonempty) :
    IsProbabilityMeasure (uniformFinsetMeasure S) := by
  let _ : MeasurableSpace Ω := ⊤
  refine ⟨?_⟩
  simp only [uniformFinsetMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, Finset.sum_const,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Evaluation of `uniformFinsetMeasure S` on a set $A \subseteq \Omega$. -/
theorem uniformFinsetMeasure_apply {Ω : Type*} (S : Finset Ω) (A : Set Ω) [DecidablePred (· ∈ A)] :
    uniformFinsetMeasure S A = ((S.filter (· ∈ A)).card : ℝ≥0∞) / S.card := by
  let _ : MeasurableSpace Ω := ⊤
  rw [uniformFinsetMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    ENNReal.div_eq_inv_mul]
  congr 1
  simp only [Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top : MeasurableSet A)]
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Bochner integral of a real function against `uniformFinsetMeasure S`. -/
theorem integral_uniformFinsetMeasure {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂uniformFinsetMeasure S = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  let _ : MeasurableSpace Ω := ⊤; have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  by_cases hS : S = ∅
  · subst hS; simp [uniformFinsetMeasure_def]
  · rw [uniformFinsetMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, integral_finsetSum_measure (fun x _ ↦ integrable_dirac (by simp))]
    exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ integral_dirac f x)

/-- Exact $L^r$ norm formula for a real function under `uniformFinsetMeasure S` ($r \ge 1$). -/
theorem eLpNorm_uniformFinsetMeasure_eq {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {r : ℝ}
    (hr : 1 ≤ r) :
    (eLpNorm f (ENNReal.ofReal r) (uniformFinsetMeasure S)).toReal =
      ((S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| ^ r) ^ (1 / r) := by
  let _ : MeasurableSpace Ω := ⊤; have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hrpos).ne'
  have hmeas : AEStronglyMeasurable f (uniformFinsetMeasure S) :=
    (show Measurable f from fun _ _ ↦ trivial).stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hrpos.le]
  by_cases hS : S = ∅
  · subst hS
    simp [uniformFinsetMeasure_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hrpos),
      Real.zero_rpow (inv_pos.mpr hrpos).ne']
  · have hnn : 0 ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| ^ r :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hlint : ∫⁻ x, ‖f x‖ₑ ^ r ∂uniformFinsetMeasure S =
        ENNReal.ofReal ((S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| ^ r) := by
      rw [uniformFinsetMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
      have hsum : (∑ x ∈ S, ∫⁻ y, ‖f y‖ₑ ^ r ∂Measure.dirac x) =
          ENNReal.ofReal (∑ x ∈ S, |f x| ^ r) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lintegral_dirac' _ (by fun_prop), Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hrpos.le]
      rw [hsum, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hS).card_pos), ENNReal.ofReal_natCast, smul_eq_mul]
    rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnn]

/-- Uniform probability measure $\mathbb{P}$ on all $\mathbf{k}$-regular graphs on `VertexSet α N`.
-/
noncomputable def randomKRegularMeasure {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) : @MeasureTheory.Measure (SimpleGraph (VertexSet α N)) ⊤ :=
  uniformFinsetMeasure (kRegularGraphs k α N)
theorem randomKRegularMeasure_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ) :
    randomKRegularMeasure k α N = uniformFinsetMeasure (kRegularGraphs k α N) := rfl

/-- Finite set of all $\mathbf{k}$-regular graphs on `VertexSet α N` containing the edge `{u, v}`.
-/
noncomputable def kRegularGraphsWithEdge {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) (u v : VertexSet α N) : Finset (SimpleGraph (VertexSet α N)) := by
  classical exact (kRegularGraphs k α N).filter fun G ↦ G.Adj u v

@[simp] theorem mem_kRegularGraphsWithEdge {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {N : ℕ} {u v : VertexSet α N} {G : SimpleGraph (VertexSet α N)} :
    G ∈ kRegularGraphsWithEdge k α N u v ↔ IsKRegularGraph k α N G ∧ G.Adj u v := by
  classical simp [kRegularGraphsWithEdge]

/-- Conditional uniform probability measure on $\mathbf{k}$-regular graphs containing `{u, v}`. -/
noncomputable def randomKRegularEdgeMeasure {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) (u v : VertexSet α N) : @MeasureTheory.Measure (SimpleGraph (VertexSet α N)) ⊤ :=
  uniformFinsetMeasure (kRegularGraphsWithEdge k α N u v)
theorem randomKRegularEdgeMeasure_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) (u v : VertexSet α N) :
    randomKRegularEdgeMeasure k α N u v =
      uniformFinsetMeasure (kRegularGraphsWithEdge k α N u v) := rfl

end MultiregularParams

/-! ### 2. Ising Model on Class-Labeled Graphs -/

section GraphIsingModel

/-- Ferromagnetic coupling matrix predicate: symmetric, nonnegative everywhere, and strictly
positive on every active class edge $(a, b) \in \mathcal{E}$. -/
def IsFerromagneticCoupling {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ a b, β a b = β b a) ∧ (∀ a b, k a b ≠ 0 → 0 < β a b) ∧ (∀ a b, 0 ≤ β a b)
theorem isFerromagneticCoupling_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) :
    IsFerromagneticCoupling k β =
      ((∀ a b, β a b = β b a) ∧ (∀ a b, k a b ≠ 0 → 0 < β a b) ∧ (∀ a b, 0 ≤ β a b)) := rfl

theorem IsFerromagneticCoupling.symm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (h : IsFerromagneticCoupling k β) (a b : Fin n) :
    β a b = β b a := h.1 a b
theorem IsFerromagneticCoupling.pos_of_ne_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (h : IsFerromagneticCoupling k β) {a b : Fin n}
    (hab : k a b ≠ 0) : 0 < β a b := h.2.1 a b hab
theorem IsFerromagneticCoupling.nonneg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (h : IsFerromagneticCoupling k β) (a b : Fin n) :
    0 ≤ β a b := h.2.2 a b

/-- Vertex-level coupling matrix $J_{uv} = \beta_{\mathrm{cls}(u), \mathrm{cls}(v)}
\mathbf{1}_{u \sim v}$ on a class-labeled simple graph $(G, \mathrm{cls})$. -/
noncomputable def graphCouplingMatrix {n : ℕ} {V : Type*} (cls : V → Fin n) (G : SimpleGraph V)
    (β : Matrix (Fin n) (Fin n) ℝ) : Matrix V V ℝ :=
  fun u v ↦ by classical exact if G.Adj u v then β (cls u) (cls v) else 0

section CouplingAPI
variable {n : ℕ} {V : Type*} (cls : V → Fin n) (G : SimpleGraph V) (β : Matrix (Fin n) (Fin n) ℝ)

theorem graphCouplingMatrix_of_adj {u v : V} (h : G.Adj u v) :
    graphCouplingMatrix cls G β u v = β (cls u) (cls v) := by
  classical simp [graphCouplingMatrix, h]

theorem graphCouplingMatrix_of_not_adj {u v : V} (h : ¬ G.Adj u v) :
    graphCouplingMatrix cls G β u v = 0 := by
  classical simp [graphCouplingMatrix, h]

theorem graphCouplingMatrix_def [DecidableRel G.Adj] (u v : V) :
    graphCouplingMatrix cls G β u v = if G.Adj u v then β (cls u) (cls v) else 0 := by
  by_cases h : G.Adj u v
  · simp [graphCouplingMatrix_of_adj cls G β h, h]
  · simp [graphCouplingMatrix_of_not_adj cls G β h, h]

@[simp] theorem graphCouplingMatrix_diag (u : V) : graphCouplingMatrix cls G β u u = 0 :=
  graphCouplingMatrix_of_not_adj cls G β (G.loopless.irrefl u)

/-- Symmetry of `graphCouplingMatrix` under symmetric class couplings. -/
theorem graphCouplingMatrix_symm {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, β a b = β b a)
    (u v : V) : graphCouplingMatrix cls G β u v = graphCouplingMatrix cls G β v u := by
  by_cases h : G.Adj u v
  · rw [graphCouplingMatrix_of_adj cls G β h, graphCouplingMatrix_of_adj cls G β h.symm, hβ]
  · rw [graphCouplingMatrix_of_not_adj cls G β h,
      graphCouplingMatrix_of_not_adj cls G β (fun h' ↦ h h'.symm)]

/-- Nonnegative class couplings induce a ferromagnetic coupling matrix on every simple graph. -/
theorem isFerromagnetic_graphCouplingMatrix {β : Matrix (Fin n) (Fin n) ℝ}
    (hβ : ∀ a b, 0 ≤ β a b) : IsFerromagnetic (graphCouplingMatrix cls G β) := fun u v _ ↦ by
  by_cases h : G.Adj u v
  · rw [graphCouplingMatrix_of_adj cls G β h]; exact hβ _ _
  · rw [graphCouplingMatrix_of_not_adj cls G β h]

/-- Bridge between `graphCouplingMatrix` and `ProbabilityTheory.edgeCouplingMatrix`. -/
theorem graphCouplingMatrix_eq_edgeCouplingMatrix [Fintype G.edgeSet]
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, β a b = β b a) :
    graphCouplingMatrix cls G β =
      edgeCouplingMatrix (E := G.edgeFinset) (fun e ↦ (e : Sym2 V))
        (fun e ↦ Sym2.lift ⟨fun u v ↦ β (cls u) (cls v), fun u v ↦ hβ (cls u) (cls v)⟩ e.1) := by
  classical
  ext u v; rw [edgeCouplingMatrix_def]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    by_cases hadj : G.Adj u v
    · rw [graphCouplingMatrix_of_adj cls G β hadj]
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [Finset.sum_eq_single (⟨s(u, v), hmem⟩ : G.edgeFinset)]
      · simp
      · intro e _ hne; exact ite_eq_right fun heq ↦ hne (Subtype.ext heq)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [graphCouplingMatrix_of_not_adj cls G β hadj]
      refine (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun heq ↦ hadj ?_).symm
      have hmem : s(u, v) ∈ G.edgeSet := by rw [← heq]; exact SimpleGraph.mem_edgeFinset.mp e.2
      exact hmem

/-- Exact match of `isingHamiltonian (graphCouplingMatrix cls G β)` with the paper's edge-sum
Hamiltonian (Eq. `Hamiltonian`). -/
theorem isingHamiltonian_graphCouplingMatrix [Fintype V] [Fintype G.edgeSet]
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, β a b = β b a) (h : Fin n → ℝ) (σ : V → Bool) :
    isingHamiltonian (graphCouplingMatrix cls G β) (fun v ↦ h (cls v)) σ =
      -(∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ β (cls u) (cls v) * isingSpin (σ u) * isingSpin (σ v),
            fun u v ↦ by dsimp only; rw [hβ (cls u) (cls v)]; ring⟩ e) -
        ∑ v : V, h (cls v) * isingSpin (σ v) := by
  classical
  rw [graphCouplingMatrix_eq_edgeCouplingMatrix cls G hβ, isingHamiltonian_edgeCouplingMatrix]
  congr 2
  have hfilter : (Finset.univ.filter fun e : G.edgeFinset ↦ ¬ (e : Sym2 V).IsDiag) = Finset.univ :=
    Finset.filter_eq_self.mpr fun e _ ↦ G.not_isDiag_of_mem_edgeFinset e.2
  rw [hfilter, ← Finset.sum_attach G.edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction he : e.1 using Sym2.ind with
  | _ u v => simp [edgeSpinProd_mk, mul_assoc]

end CouplingAPI

section Observables
variable {n : ℕ} {V : Type*} [Fintype V] (cls : V → Fin n) (G : SimpleGraph V)
  (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)

/-- Single-site magnetization $\langle \sigma_i \rangle_{G, \boldsymbol{\beta}, \boldsymbol{h}}$. -/
noncomputable def graphMagnetization (i : V) : ℝ :=
  isingExpect 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v)) (isingSpinProd {i})
theorem graphMagnetization_def (i : V) : graphMagnetization cls G β h i =
    isingExpect 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v)) (isingSpinProd {i}) := rfl

/-- Two-point spin correlation $\langle \sigma_i \sigma_j \rangle_{G}$. -/
noncomputable def graphTwoPointCorr (i j : V) : ℝ :=
  isingExpect 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v))
    (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))
theorem graphTwoPointCorr_def (i j : V) : graphTwoPointCorr cls G β h i j =
    isingExpect 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v))
      (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) := rfl

/-- Partition function $Z_G(\boldsymbol{\beta}, \boldsymbol{h})$ on a class-labeled simple graph. -/
noncomputable def graphPartition : ℝ :=
  isingPartition 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v))
theorem graphPartition_def :
    graphPartition cls G β h = isingPartition 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v)) :=
  rfl

/-- Strict positivity of `graphPartition`. -/
theorem graphPartition_pos : 0 < graphPartition cls G β h :=
  isingPartition_pos 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v))

/-- Pressure per vertex $p_G = |V|^{-1} \log Z_G$ on a class-labeled simple graph. -/
noncomputable def graphPressure : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * isingPressure 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v))
theorem graphPressure_def : graphPressure cls G β h =
    (Fintype.card V : ℝ)⁻¹ * isingPressure 1 (graphCouplingMatrix cls G β) (fun v ↦ h (cls v)) :=
  rfl

private lemma abs_isingExpect_le_one (β₀ : ℝ) (J : Matrix V V ℝ) (h₀ : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) : |isingExpect β₀ J h₀ f| ≤ 1 := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [isingExpect_eq_sum, abs_div, abs_of_pos (isingPartition_pos β₀ J h₀)]
  refine (div_le_one (isingPartition_pos β₀ J h₀)).mpr ?_
  calc |∑ σ : V → Bool, isingBoltzmannWeight β₀ J h₀ σ * f σ|
      ≤ ∑ σ : V → Bool, |isingBoltzmannWeight β₀ J h₀ σ * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : V → Bool, isingBoltzmannWeight β₀ J h₀ σ := Finset.sum_le_sum fun σ _ ↦ by
        rw [abs_mul, abs_of_pos (isingBoltzmannWeight_pos β₀ J h₀ σ)]
        exact mul_le_of_le_one_right (isingBoltzmannWeight_pos β₀ J h₀ σ).le (hf σ)
    _ = isingPartition β₀ J h₀ := (isingPartition_def β₀ J h₀).symm

/-- Every single-site magnetization satisfies $|\langle \sigma_i \rangle_G| \le 1$. -/
theorem abs_graphMagnetization_le_one (i : V) : |graphMagnetization cls G β h i| ≤ 1 :=
  abs_isingExpect_le_one _ _ _ fun σ ↦ (abs_isingSpinProd {i} σ).le

/-- Every two-point spin correlation satisfies $|\langle \sigma_i \sigma_j \rangle_G| \le 1$. -/
theorem abs_graphTwoPointCorr_le_one (i j : V) : |graphTwoPointCorr cls G β h i j| ≤ 1 :=
  abs_isingExpect_le_one _ _ _ fun σ ↦ by rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]

/-- Two-point spin correlation is symmetric in its two site arguments. -/
theorem graphTwoPointCorr_symm (i j : V) :
    graphTwoPointCorr cls G β h i j = graphTwoPointCorr cls G β h j i := by
  simp only [graphTwoPointCorr_def]; congr 1; ext σ; exact mul_comm _ _

end Observables

section GraphIsoInvariance
variable {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {cls₁ : V₁ → Fin n} {cls₂ : V₂ → Fin n} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Invariance of the Ising Hamiltonian under a class-preserving graph isomorphism. -/
theorem isingHamiltonian_graphCouplingMatrix_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (σ : V₂ → Bool) :
    isingHamiltonian (graphCouplingMatrix cls₁ G₁ β) (fun v ↦ h (cls₁ v)) (σ ∘ e) =
      isingHamiltonian (graphCouplingMatrix cls₂ G₂ β) (fun v ↦ h (cls₂ v)) σ := by
  have hJ : ∀ u v : V₁, graphCouplingMatrix cls₁ G₁ β u v =
      graphCouplingMatrix cls₂ G₂ β (e u) (e v) := fun u v ↦ by
    by_cases hadj : G₁.Adj u v
    · rw [graphCouplingMatrix_of_adj cls₁ G₁ β hadj,
        graphCouplingMatrix_of_adj cls₂ G₂ β (e.map_adj_iff.mpr hadj), hcls, hcls]
    · rw [graphCouplingMatrix_of_not_adj cls₁ G₁ β hadj,
        graphCouplingMatrix_of_not_adj cls₂ G₂ β (mt e.map_adj_iff.mp hadj)]
  simp only [isingHamiltonian_def, Function.comp_apply]
  congr 1
  · congr 1; rw [← Equiv.sum_comp e.toEquiv]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp e.toEquiv]
    exact Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [RelIso.coe_fn_toEquiv]; rw [hJ u v]
  · rw [← Equiv.sum_comp e.toEquiv]
    exact Finset.sum_congr rfl fun u _ ↦ by
      dsimp only [RelIso.coe_fn_toEquiv]; rw [hcls u]

/-- Partition function invariance under class-preserving graph isomorphisms. -/
theorem graphPartition_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    graphPartition cls₁ G₁ β h = graphPartition cls₂ G₂ β h := by
  rw [graphPartition_def, graphPartition_def, isingPartition_eq_tsum, isingPartition_eq_tsum]
  let φ : (V₂ → Bool) ≃ (V₁ → Bool) := Equiv.arrowCongr e.toEquiv.symm (Equiv.refl Bool)
  rw [← Equiv.tsum_eq φ]
  refine tsum_congr fun σ ↦ ?_
  have hcomp : φ σ = σ ∘ e := rfl
  rw [hcomp, isingBoltzmannWeight_def, isingBoltzmannWeight_def,
    isingHamiltonian_graphCouplingMatrix_iso e hcls β h σ]

/-- Pressure invariance under class-preserving graph isomorphisms. -/
theorem graphPressure_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    graphPressure cls₁ G₁ β h = graphPressure cls₂ G₂ β h := by
  simp only [graphPressure_def, isingPressure_def, Fintype.card_congr e.toEquiv]
  rw [← graphPartition_def, ← graphPartition_def, graphPartition_iso e hcls β h]

private lemma isingExpect_graph_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (f : (V₂ → Bool) → ℝ) :
    isingExpect 1 (graphCouplingMatrix cls₁ G₁ β) (fun v ↦ h (cls₁ v)) (fun σ ↦ f (σ ∘ e.symm)) =
      isingExpect 1 (graphCouplingMatrix cls₂ G₂ β) (fun v ↦ h (cls₂ v)) f := by
  rw [isingExpect_eq_tsum, isingExpect_eq_tsum, ← graphPartition_def, ← graphPartition_def,
    graphPartition_iso e hcls β h]
  congr 1
  let φ : (V₂ → Bool) ≃ (V₁ → Bool) := Equiv.arrowCongr e.toEquiv.symm (Equiv.refl Bool)
  rw [← Equiv.tsum_eq φ]; refine tsum_congr fun σ ↦ ?_
  have hcomp : φ σ = σ ∘ e := rfl
  have hinv : (σ ∘ e) ∘ e.symm = σ := by ext v; simp
  rw [hcomp, hinv, isingBoltzmannWeight_def, isingBoltzmannWeight_def,
    isingHamiltonian_graphCouplingMatrix_iso e hcls β h σ]

/-- Single-site magnetization invariance under class-preserving graph isomorphisms. -/
theorem graphMagnetization_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (i : V₁) :
    graphMagnetization cls₁ G₁ β h i = graphMagnetization cls₂ G₂ β h (e i) := by
  rw [graphMagnetization_def, graphMagnetization_def,
    ← isingExpect_graph_iso e hcls β h (isingSpinProd {e i})]
  congr 1; ext σ; simp [Function.comp_apply]

/-- Two-point spin correlation invariance under class-preserving graph isomorphisms. -/
theorem graphTwoPointCorr_iso (e : G₁ ≃g G₂) (hcls : ∀ v, cls₂ (e v) = cls₁ v)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (i j : V₁) :
    graphTwoPointCorr cls₁ G₁ β h i j = graphTwoPointCorr cls₂ G₂ β h (e i) (e j) := by
  rw [graphTwoPointCorr_def, graphTwoPointCorr_def,
    ← isingExpect_graph_iso e hcls β h (fun σ ↦ isingSpin (σ (e i)) * isingSpin (σ (e j)))]
  congr 1; ext σ; simp [Function.comp_apply]

end GraphIsoInvariance

end GraphIsingModel

/-! ### 3. Cavity Function, BP Recursion, and Bethe Free Entropy -/

section CavityAndBP

/-- Cavity propagation function $F_\beta(x) = \mathrm{artanh}(\tanh \beta \tanh x)$. -/
noncomputable def cavityF (β x : ℝ) : ℝ := Real.artanh (Real.tanh β * Real.tanh x)
theorem cavityF_def (β x : ℝ) : cavityF β x = Real.artanh (Real.tanh β * Real.tanh x) := rfl

@[simp] theorem cavityF_zero_right (β : ℝ) : cavityF β 0 = 0 := by simp [cavityF_def]
@[simp] theorem cavityF_zero_left (x : ℝ) : cavityF 0 x = 0 := by simp [cavityF_def]
@[simp] theorem cavityF_neg_right (β x : ℝ) : cavityF β (-x) = -cavityF β x := by
  simp [cavityF_def, Real.tanh_neg, Real.artanh_neg_eq_neg_artanh]

/-- Strict bound $|\tanh x| < 1$ for every real $x$. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

/-- The product $\tanh \beta \tanh x$ always lies strictly inside $(-1, 1)$. -/
theorem tanh_mul_tanh_mem_Ioo (β x : ℝ) : Real.tanh β * Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine abs_lt.mp ?_; rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_tanh_lt_one x).le (abs_nonneg _)).trans_lt
    (by simpa using abs_tanh_lt_one β)

@[simp] theorem tanh_cavityF (β x : ℝ) : Real.tanh (cavityF β x) = Real.tanh β * Real.tanh x :=
  Real.tanh_artanh (tanh_mul_tanh_mem_Ioo β x)

/-- Uniform bound $|F_\beta(x)| \le \beta$ for $\beta \ge 0$ and all $x \in \mathbb{R}$. -/
theorem abs_cavityF_le {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : |cavityF β x| ≤ β := by
  rw [cavityF_def, ← Real.artanh_abs]
  have h1 : |Real.tanh β * Real.tanh x| ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [abs_nonneg (Real.tanh β * Real.tanh x)], abs_lt.mpr (tanh_mul_tanh_mem_Ioo β x)⟩
  have h2 : Real.tanh β ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh β, Real.tanh_lt_one β⟩
  have hle : |Real.tanh β * Real.tanh x| ≤ Real.tanh β := by
    rw [abs_mul, abs_of_nonneg (Real.tanh_nonneg hβ)]
    exact mul_le_of_le_one_right (Real.tanh_nonneg hβ) (abs_tanh_lt_one x).le
  simpa only [Real.artanh_tanh] using (Real.artanh_le_artanh_iff h1 h2).mpr hle

/-- Nonnegativity of $F_\beta(x)$ for $\beta \ge 0$ and $x \ge 0$. -/
theorem cavityF_nonneg {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : 0 ≤ cavityF β x :=
  Real.artanh_nonneg (mul_nonneg (Real.tanh_nonneg hβ) (Real.tanh_nonneg hx))

/-- Strict positivity of $F_\beta(x)$ for $\beta > 0$ and $x > 0$. -/
theorem cavityF_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) : 0 < cavityF β x := by
  rw [← Real.tanh_lt_tanh_iff, Real.tanh_zero, tanh_cavityF]
  exact mul_pos (by simpa using Real.tanh_strictMono hβ) (by simpa using Real.tanh_strictMono hx)

/-- Exact first derivative $F'_\beta(x) = \sinh(2\beta) / (\cosh(2\beta) + \cosh(2x))$. -/
theorem hasDerivAt_cavityF (β x : ℝ) :
    HasDerivAt (cavityF β) (Real.sinh (2 * β) / (Real.cosh (2 * β) + Real.cosh (2 * x))) x := by
  have hg : HasDerivAt (fun y ↦ Real.tanh β * Real.tanh y)
      (Real.tanh β * (1 / Real.cosh x ^ 2)) x := (Real.hasDerivAt_tanh x).const_mul (Real.tanh β)
  refine (hg.artanh (tanh_mul_tanh_mem_Ioo β x)).congr_deriv ?_
  have hcb : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hidb := Real.cosh_sq_sub_sinh_sq β
  have hidx := Real.cosh_sq_sub_sinh_sq x
  have hden2 : Real.cosh β ^ 2 * Real.cosh x ^ 2 - Real.sinh β ^ 2 * Real.sinh x ^ 2 ≠ 0 := by
    have hsq : Real.cosh β ^ 2 * Real.cosh x ^ 2 - Real.sinh β ^ 2 * Real.sinh x ^ 2 =
        1 + Real.sinh β ^ 2 + Real.sinh x ^ 2 := by
      linear_combination Real.cosh x ^ 2 * hidb + Real.sinh β ^ 2 * hidx + hidx
    have hpos : 0 < Real.cosh β ^ 2 * Real.cosh x ^ 2 - Real.sinh β ^ 2 * Real.sinh x ^ 2 := by
      nlinarith [sq_nonneg (Real.sinh β), sq_nonneg (Real.sinh x)]
    exact hpos.ne'
  have hkey : Real.cosh β ^ 2 + Real.sinh β ^ 2 + (Real.cosh x ^ 2 + Real.sinh x ^ 2) =
      2 * (Real.cosh β ^ 2 * Real.cosh x ^ 2 - Real.sinh β ^ 2 * Real.sinh x ^ 2) := by
    linear_combination -(Real.cosh x ^ 2 + Real.sinh x ^ 2) * hidb -
      (Real.cosh β ^ 2 + Real.sinh β ^ 2) * hidx
  have h1 : 1 - (Real.sinh β / Real.cosh β * (Real.sinh x / Real.cosh x)) ^ 2 =
      (Real.cosh β ^ 2 * Real.cosh x ^ 2 - Real.sinh β ^ 2 * Real.sinh x ^ 2) /
        (Real.cosh β ^ 2 * Real.cosh x ^ 2) := by
    field_simp [hcb, hcx]
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
    Real.cosh_two_mul, Real.cosh_two_mul, hkey, h1]
  field_simp [hcb, hcx, hden2]

/-- Closed-form `deriv` expression for `cavityF β`. -/
theorem deriv_cavityF_eq (β x : ℝ) :
    deriv (cavityF β) x = Real.sinh (2 * β) / (Real.cosh (2 * β) + Real.cosh (2 * x)) :=
  (hasDerivAt_cavityF β x).deriv

/-- Nonnegativity of $F'_\beta(x)$ for $\beta \ge 0$. -/
theorem deriv_cavityF_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : 0 ≤ deriv (cavityF β) x := by
  rw [deriv_cavityF_eq]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith))
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).le

/-- Uniform Lipschitz bound $F'_\beta(x) \le \tanh \beta$ for $\beta \ge 0$. -/
theorem deriv_cavityF_le_tanh {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    deriv (cavityF β) x ≤ Real.tanh β := by
  rw [deriv_cavityF_eq]
  have hpos1 : 0 < Real.cosh (2 * β) + 1 := by linarith [Real.cosh_pos (2 * β)]
  calc Real.sinh (2 * β) / (Real.cosh (2 * β) + Real.cosh (2 * x))
      ≤ Real.sinh (2 * β) / (Real.cosh (2 * β) + 1) :=
        div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (by linarith)) hpos1
          (add_le_add_right (Real.one_le_cosh (2 * x)) _)
    _ = Real.tanh β := by
        have h2 : Real.cosh (2 * β) + 1 = 2 * Real.cosh β ^ 2 := by
          rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq β]
        rw [Real.sinh_two_mul, h2, Real.tanh_eq_sinh_div_cosh]
        have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'; field_simp [hc]

/-- Exact second derivative of `cavityF β`. -/
theorem hasDerivAt_deriv_cavityF (β x : ℝ) :
    HasDerivAt (deriv (cavityF β)) (-(2 * Real.sinh (2 * β) * Real.sinh (2 * x)) /
      (Real.cosh (2 * β) + Real.cosh (2 * x)) ^ 2) x := by
  rw [funext (deriv_cavityF_eq β)]
  have hden : HasDerivAt (fun y ↦ Real.cosh (2 * β) + Real.cosh (2 * y))
      (Real.sinh (2 * x) * 2) x := by
    simpa [mul_comm] using
      (((hasDerivAt_id x).const_mul (2 : ℝ)).cosh).const_add (Real.cosh (2 * β))
  have hne : Real.cosh (2 * β) + Real.cosh (2 * x) ≠ 0 :=
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  exact ((hasDerivAt_const x (Real.sinh (2 * β))).div hden hne).congr_deriv (by ring)

/-- Concavity of $F_\beta$ on $[0, \infty)$: $F''_\beta(x) \le 0$ for $\beta \ge 0$, $x \ge 0$. -/
theorem secondDeriv_cavityF_nonpos {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    deriv (deriv (cavityF β)) x ≤ 0 := by
  rw [(hasDerivAt_deriv_cavityF β x).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h1 : 0 ≤ Real.sinh (2 * β) := Real.sinh_nonneg_iff.mpr (by linarith)
  have h2 : 0 ≤ Real.sinh (2 * x) := Real.sinh_nonneg_iff.mpr (by linarith)
  nlinarith

/-- Monotonicity of $F_\beta$ for $\beta \ge 0$. -/
theorem mono_cavityF {β : ℝ} (hβ : 0 ≤ β) : Monotone (cavityF β) := fun x₁ x₂ hle ↦ by
  rw [cavityF_def, cavityF_def]
  exact (Real.artanh_le_artanh_iff (tanh_mul_tanh_mem_Ioo β x₁)
    (tanh_mul_tanh_mem_Ioo β x₂)).mpr
    (mul_le_mul_of_nonneg_left (Real.tanh_strictMono.monotone hle) (Real.tanh_nonneg hβ))

/-- Strict monotonicity of $F_\beta$ for $\beta > 0$. -/
theorem strictMono_cavityF {β : ℝ} (hβ : 0 < β) : StrictMono (cavityF β) := fun x₁ x₂ hlt ↦ by
  rw [cavityF_def, cavityF_def]
  exact (Real.artanh_lt_artanh_iff (tanh_mul_tanh_mem_Ioo β x₁)
    (tanh_mul_tanh_mem_Ioo β x₂)).mpr
    (mul_lt_mul_of_pos_left (Real.tanh_strictMono hlt) (by simpa using Real.tanh_strictMono hβ))

/-- Linearization upper bound $F_\beta(x_2) - F_\beta(x_1) \le \tanh(\beta)(x_2 - x_1)$. -/
theorem cavityF_sub_le_tanh_mul {β x₁ x₂ : ℝ} (hβ : 0 ≤ β) (hle : x₁ ≤ x₂) :
    cavityF β x₂ - cavityF β x₁ ≤ Real.tanh β * (x₂ - x₁) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cavityF β) (deriv (cavityF β)) hlt
      (fun y _ ↦ (hasDerivAt_cavityF β y).continuousAt.continuousWithinAt)
      (fun y _ ↦ by rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF β y)
    have hdiff : cavityF β x₂ - cavityF β x₁ = deriv (cavityF β) c * (x₂ - x₁) :=
      ((eq_div_iff (sub_pos.mpr hlt).ne').mp hc).symm
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right (deriv_cavityF_le_tanh hβ c) (sub_nonneg.mpr hlt.le)

/-- Strict concavity inequality $F'_\beta(x) \cdot x < F_\beta(x)$ for $\beta > 0$ and $x > 0$. -/
theorem deriv_cavityF_mul_lt {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    deriv (cavityF β) x * x < cavityF β x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cavityF β) (deriv (cavityF β)) hx
    (fun y _ ↦ (hasDerivAt_cavityF β y).continuousAt.continuousWithinAt)
    (fun y _ ↦ by rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF β y)
  have hval : cavityF β x = deriv (cavityF β) c * x := by
    have h := ((eq_div_iff (sub_pos.mpr hx).ne').mp hslope).symm
    simpa [cavityF_zero_right] using h
  rw [hval]; refine mul_lt_mul_of_pos_right ?_ hx
  rw [deriv_cavityF_eq, deriv_cavityF_eq]
  have hmono : StrictMonoOn Real.cosh (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun y hy ↦ by
      rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr (by simpa [interior_Ici] using hy)
  have hcosh_lt : Real.cosh (2 * c) < Real.cosh (2 * x) :=
    hmono (Set.mem_Ici.mpr (by linarith [hc.1])) (Set.mem_Ici.mpr (by linarith))
      (by linarith [hc.2])
  exact div_lt_div_of_pos_left (Real.sinh_pos_iff.mpr (by linarith))
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)) (add_lt_add_right hcosh_lt _)

/-- Continuity of $x \mapsto F_\beta(x)$ for every $\beta \in \mathbb{R}$. -/
theorem continuous_cavityF (β : ℝ) : Continuous (cavityF β) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cavityF β x).continuousAt

/-- Joint continuity of $(\beta, x) \mapsto F_\beta(x)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_cavityF_uncurry : Continuous (Function.uncurry cavityF) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.tanh q.1 * Real.tanh q.2) p :=
    ((Real.continuous_tanh.comp continuous_fst).mul
      (Real.continuous_tanh.comp continuous_snd)).continuousAt
  exact ContinuousAt.comp (g := Real.artanh)
    (Real.continuousAt_artanh (tanh_mul_tanh_mem_Ioo p.1 p.2)) h1

/-- Limit $\lim_{x \to +\infty} F_\beta(x) = \beta$. -/
theorem tendsto_cavityF_atTop (β : ℝ) : Filter.Tendsto (cavityF β) Filter.atTop (nhds β) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.tanh β * Real.tanh x) Filter.atTop
      (nhds (Real.tanh β)) := by
    simpa only [mul_one] using Real.tendsto_tanh_atTop.const_mul (Real.tanh β)
  have h2 := (Real.continuousAt_artanh ⟨Real.neg_one_lt_tanh β, Real.tanh_lt_one β⟩).tendsto.comp h1
  rw [Real.artanh_tanh] at h2; exact h2

/-- Limit $\lim_{x \to -\infty} F_\beta(x) = -\beta$. -/
theorem tendsto_cavityF_atBot (β : ℝ) : Filter.Tendsto (cavityF β) Filter.atBot (nhds (-β)) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.tanh β * Real.tanh x) Filter.atBot
      (nhds (Real.tanh (-β))) := by
    simpa only [Real.tanh_neg, mul_neg_one] using Real.tendsto_tanh_atBot.const_mul (Real.tanh β)
  have h2 := (Real.continuousAt_artanh
    ⟨Real.neg_one_lt_tanh (-β), Real.tanh_lt_one (-β)⟩).tendsto.comp h1
  rw [Real.artanh_tanh] at h2; exact h2

/-- Extension of $F_\beta$ to extended reals $[-\infty, +\infty]$ sending
$\pm\infty \mapsto \pm\beta$. -/
noncomputable def cavityFEReal (β : ℝ) : EReal → ℝ
  | ⊤ => β
  | ⊥ => -β
  | (x : ℝ) => cavityF β x

@[simp] theorem cavityFEReal_coe (β x : ℝ) : cavityFEReal β (x : EReal) = cavityF β x := rfl
@[simp] theorem cavityFEReal_top (β : ℝ) : cavityFEReal β ⊤ = β := rfl
@[simp] theorem cavityFEReal_bot (β : ℝ) : cavityFEReal β ⊥ = -β := rfl

/-- Uniform bound $|F_\beta(x)| \le \beta$ on `EReal` for $\beta \ge 0$. -/
theorem abs_cavityFEReal_le {β : ℝ} (hβ : 0 ≤ β) (x : EReal) : |cavityFEReal β x| ≤ β := by
  induction x using EReal.rec with
  | bot => simp [abs_of_nonneg hβ]
  | top => simp [abs_of_nonneg hβ]
  | coe r => exact abs_cavityF_le hβ r

/-- Monotonicity of `cavityFEReal β` on `EReal` for $\beta \ge 0$. -/
theorem mono_cavityFEReal {β : ℝ} (hβ : 0 ≤ β) : Monotone (cavityFEReal β) := fun x y hxy ↦ by
  induction x using EReal.rec with
  | bot => simpa using neg_le_of_abs_le (abs_cavityFEReal_le hβ y)
  | top => rw [top_unique hxy]
  | coe r =>
    induction y using EReal.rec with
    | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe r))
    | top => exact (le_abs_self _).trans (abs_cavityF_le hβ r)
    | coe s => exact mono_cavityF hβ (EReal.coe_le_coe_iff.mp hxy)

@[simp] theorem cavityFEReal_neg (β : ℝ) (x : EReal) :
    cavityFEReal β (-x) = -cavityFEReal β x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => exact cavityF_neg_right β r

section BPRecursion
variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)

/-- One step of the belief-propagation recursion on real cavity messages
$z \in \mathbb{R}^{\mathcal{E}}$. -/
noncomputable def bpStep (z : EdgeIdx k → ℝ) (e : EdgeIdx k) : ℝ :=
  h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
    ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩)
  else 0
theorem bpStep_def (z : EdgeIdx k → ℝ) (e : EdgeIdx k) :
    bpStep k β h z e = h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩)
    else 0 := rfl

/-- Monotonicity of `bpStep` in $z$ for nonnegative couplings. -/
theorem mono_bpStep {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) :
    Monotone (bpStep k β h) := fun z₁ z₂ hle e ↦ by
  rw [bpStep_def, bpStep_def]; refine add_le_add_right (Finset.sum_le_sum fun c _ ↦ ?_) _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (mono_cavityF (hβ _ _) (hle _)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (mono_cavityF (hβ _ _) (hle _)) (Nat.cast_nonneg _)
  · exact le_refl (0 : ℝ)

/-- Oddness of `bpStep` under simultaneous negation of $(h, z)$. -/
theorem bpStep_neg (z : EdgeIdx k → ℝ) : bpStep k β (-h) (-z) = -bpStep k β h z := by
  ext e; simp only [bpStep_def, Pi.neg_apply, cavityF_neg_right, mul_neg, neg_add]; congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp

/-- One step of the belief-propagation recursion on extended-real messages
$z \in [-\infty, +\infty]^{\mathcal{E}}$. -/
noncomputable def bpStepEReal (z : EdgeIdx k → EReal) (e : EdgeIdx k) : ℝ :=
  h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
    ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
      cavityFEReal (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩)
  else 0
theorem bpStepEReal_def (z : EdgeIdx k → EReal) (e : EdgeIdx k) :
    bpStepEReal k β h z e = h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
        cavityFEReal (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩)
    else 0 := rfl

@[simp] theorem bpStepEReal_coe (z : EdgeIdx k → ℝ) :
    bpStepEReal k β h (fun e ↦ (z e : EReal)) = bpStep k β h z := rfl

/-- Monotonicity of `bpStepEReal` in the extended-real message vector for nonnegative couplings. -/
theorem mono_bpStepEReal {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) :
    Monotone (bpStepEReal k β h) := fun z₁ z₂ hle e ↦ by
  rw [bpStepEReal_def, bpStepEReal_def]; refine add_le_add_right (Finset.sum_le_sum fun c _ ↦ ?_) _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (mono_cavityFEReal (hβ _ _) (hle _)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (mono_cavityFEReal (hβ _ _) (hle _)) (Nat.cast_nonneg _)
  · exact le_refl (0 : ℝ)

/-- Iterates $\boldsymbol{z}(s, \boldsymbol{h}_*)$ of the tree BP recursion with extended-real
boundary fields $\boldsymbol{h}_* \in [-\infty, +\infty]^{\mathcal{E}}$. -/
noncomputable def bpIter (hStar : EdgeIdx k → EReal) : ℕ → EdgeIdx k → EReal
  | 0, e => (h e.1.1 : EReal) + hStar e
  | 1, e => (bpStepEReal k β h (fun e' ↦ (h e'.1.1 : EReal) + hStar e') e : EReal)
  | s + 2, e => (bpStep k β h (fun e' ↦ (bpIter hStar (s + 1) e').toReal) e : EReal)

/-- Real-valued projection of `bpIter` (exact for all $s \ge 1$). -/
noncomputable def bpIterReal (hStar : EdgeIdx k → EReal) (s : ℕ) (e : EdgeIdx k) : ℝ :=
  (bpIter k β h hStar s e).toReal
theorem bpIterReal_def (hStar : EdgeIdx k → EReal) (s : ℕ) (e : EdgeIdx k) :
    bpIterReal k β h hStar s e = (bpIter k β h hStar s e).toReal := rfl

@[simp] theorem bpIter_zero (hStar : EdgeIdx k → EReal) (e : EdgeIdx k) :
    bpIter k β h hStar 0 e = (h e.1.1 : EReal) + hStar e := rfl

/-- For every $s \ge 1$, `bpIter` takes finite real values matching `bpIterReal`. -/
theorem bpIter_succ_eq_coe_bpIterReal (hStar : EdgeIdx k → EReal) (s : ℕ) (e : EdgeIdx k) :
    bpIter k β h hStar (s + 1) e = (bpIterReal k β h hStar (s + 1) e : EReal) := by
  cases s <;> simp [bpIter, bpIterReal]

/-- Uniform step equation for `bpIter` at all $s \ge 0$. -/
theorem bpIter_succ (hStar : EdgeIdx k → EReal) (s : ℕ) (e : EdgeIdx k) :
    bpIter k β h hStar (s + 1) e = (bpStepEReal k β h (bpIter k β h hStar s) e : EReal) := by
  cases s with
  | zero => rfl
  | succ m =>
    have hfun : bpIter k β h hStar (m + 1) =
        fun e' ↦ (bpIterReal k β h hStar (m + 1) e' : EReal) :=
      funext (bpIter_succ_eq_coe_bpIterReal k β h hStar m)
    rw [hfun, bpStepEReal_coe]; rfl

/-- First-step real value `bpIterReal k β h hStar 1`. -/
theorem bpIterReal_one (hStar : EdgeIdx k → EReal) :
    bpIterReal k β h hStar 1 = bpStepEReal k β h (bpIter k β h hStar 0) := by
  ext e; simp [bpIterReal, bpIter]

/-- Step equation for `bpIterReal` at $s + 2$ ($s \ge 0$). -/
theorem bpIterReal_succ_succ (hStar : EdgeIdx k → EReal) (s : ℕ) :
    bpIterReal k β h hStar (s + 2) = bpStep k β h (bpIterReal k β h hStar (s + 1)) := by
  ext e; simp only [bpIterReal, bpIter, EReal.toReal_coe]; rfl

/-- Initial value of `bpIterReal` for finite real boundary fields. -/
theorem bpIterReal_coe_zero (hStar : EdgeIdx k → ℝ) (e : EdgeIdx k) :
    bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) 0 e = h e.1.1 + hStar e := by
  simp [bpIterReal, bpIter, ← EReal.coe_add]

/-- Step equation of `bpIterReal` at all $s \ge 0$ for finite real boundary fields. -/
theorem bpIterReal_coe_succ (hStar : EdgeIdx k → ℝ) (s : ℕ) :
    bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) (s + 1) =
      bpStep k β h (bpIterReal k β h (fun e' ↦ (hStar e' : EReal)) s) := by
  cases s with
  | zero =>
    ext e; rw [bpIterReal_one]
    have h0 : bpIter k β h (fun e' ↦ (hStar e' : EReal)) 0 =
        fun e' ↦ (bpIterReal k β h (fun e'' ↦ (hStar e'' : EReal)) 0 e' : EReal) := by
      ext e'; rw [bpIter_zero, bpIterReal_coe_zero, EReal.coe_add]
    rw [h0, bpStepEReal_coe]
  | succ m => exact bpIterReal_succ_succ k β h _ m

/-- Monotonicity of `bpIter` with respect to the boundary field $\boldsymbol{h}_*$. -/
theorem mono_bpIter {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) (s : ℕ) :
    Monotone (fun hStar : EdgeIdx k → EReal ↦ bpIter k β h hStar s) := by
  induction s with
  | zero => intro h₁ h₂ hle e; exact add_le_add_right (hle e) _
  | succ m ih =>
    intro h₁ h₂ hle e; dsimp only; rw [bpIter_succ, bpIter_succ]
    exact EReal.coe_le_coe_iff.mpr (mono_bpStepEReal k h hβ (ih hle) e)

/-- Predicate stating that $z \in \mathbb{R}^{\mathcal{E}}$ is a fixed point of `bpStep k β h`. -/
def IsBPFixedPoint (z : EdgeIdx k → ℝ) : Prop := bpStep k β h z = z
theorem isBPFixedPoint_def (z : EdgeIdx k → ℝ) : IsBPFixedPoint k β h z = (bpStep k β h z = z) :=
  rfl
theorem isBPFixedPoint_iff {z : EdgeIdx k → ℝ} :
    IsBPFixedPoint k β h z ↔ ∀ e : EdgeIdx k, bpStep k β h z e = z e := funext_iff

/-- Effective root cavity field $z_a = h_a + \sum_{c \in \mathcal{E}_a} k_{ac}
F_{\beta_{ac}}(z_c^{(a)})$. -/
noncomputable def rootCavity (z : EdgeIdx k → ℝ) (a : Fin n) : ℝ :=
  h a + ∑ c : Fin n, if hc : k c a ≠ 0 then (k a c : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0
theorem rootCavity_def (z : EdgeIdx k → ℝ) (a : Fin n) :
    rootCavity k β h z a = h a + ∑ c : Fin n,
      if hc : k c a ≠ 0 then (k a c : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0 := rfl

/-- Limiting spin magnetization $\tanh(z_a)$ of class $a$. -/
noncomputable def rootMagnetization (z : EdgeIdx k → ℝ) (a : Fin n) : ℝ :=
  Real.tanh (rootCavity k β h z a)
theorem rootMagnetization_def (z : EdgeIdx k → ℝ) (a : Fin n) :
    rootMagnetization k β h z a = Real.tanh (rootCavity k β h z a) := rfl

end BPRecursion

/-- Limiting nearest-neighbor spin-spin correlation along an edge between classes $a$ and $b$. -/
noncomputable def edgeCorrelationLimit {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a b : Fin n)
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) : ℝ :=
  Real.tanh (β a b + Real.artanh (Real.tanh (z ⟨(a, b), hab⟩) * Real.tanh (z ⟨(b, a), hba⟩)))
theorem edgeCorrelationLimit_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a b : Fin n)
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    edgeCorrelationLimit k β z a b hab hba = Real.tanh (β a b +
      Real.artanh (Real.tanh (z ⟨(a, b), hab⟩) * Real.tanh (z ⟨(b, a), hba⟩))) := rfl

/-- Rational hyperbolic-tangent form of `edgeCorrelationLimit`. -/
theorem edgeCorrelationLimit_eq_div {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a b : Fin n)
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    edgeCorrelationLimit k β z a b hab hba =
      (Real.tanh (β a b) + Real.tanh (z ⟨(a, b), hab⟩) * Real.tanh (z ⟨(b, a), hba⟩)) /
        (1 + Real.tanh (β a b) *
          (Real.tanh (z ⟨(a, b), hab⟩) * Real.tanh (z ⟨(b, a), hba⟩))) := by
  rw [edgeCorrelationLimit_def, Real.tanh_add, Real.tanh_artanh (tanh_mul_tanh_mem_Ioo _ _)]

/-- Bethe free entropy (limiting pressure) $p(\boldsymbol{\beta}, \boldsymbol{h})$ evaluated at
cavity messages $z \in \mathbb{R}^{\mathcal{E}}$ (Eq. `free_energy`). -/
noncomputable def bethePressure {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
      (if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (k a b : ℝ) * (Real.log (1 - Real.tanh (β a b) ^ 2) / 2 +
          Real.log (1 + Real.tanh (β a b) *
            Real.tanh (z ⟨(a, b), hab.1⟩) * Real.tanh (z ⟨(b, a), hab.2⟩)))
      else 0) +
    ∑ a : Fin n, (α a : ℝ) * Real.log (
      Real.exp (h a) * ∏ b : Fin n,
        (if hb : k b a ≠ 0 then (1 + Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
         else 1) +
      Real.exp (-h a) * ∏ b : Fin n,
        (if hb : k b a ≠ 0 then (1 - Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
         else 1))

theorem bethePressure_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) :
    bethePressure k α β h z =
      -(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
          (if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (k a b : ℝ) * (Real.log (1 - Real.tanh (β a b) ^ 2) / 2 +
              Real.log (1 + Real.tanh (β a b) *
                Real.tanh (z ⟨(a, b), hab.1⟩) * Real.tanh (z ⟨(b, a), hab.2⟩)))
          else 0) +
        ∑ a : Fin n, (α a : ℝ) * Real.log (
          Real.exp (h a) * ∏ b : Fin n,
            (if hb : k b a ≠ 0 then (1 + Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
             else 1) +
          Real.exp (-h a) * ∏ b : Fin n,
            (if hb : k b a ≠ 0 then (1 - Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
             else 1)) := rfl

end CavityAndBP

/-! ### 4. Weighted Non-Backtracking Matrix and Simply Cyclic Predicate -/

section NonBacktrackingAndCyclic
variable {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)

/-- Weighted non-backtracking matrix $\boldsymbol{M}$ indexed by $\mathcal{E} \times \mathcal{E}$.
-/
noncomputable def nonBacktrackingMatrix (β : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (EdgeIdx k) (EdgeIdx k) ℝ :=
  fun e₁ e₂ ↦ if e₁.1.1 = e₂.1.2 then
    Real.tanh (β e₁.1.1 e₂.1.1) * ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ)
  else 0
theorem nonBacktrackingMatrix_def (β : Matrix (Fin n) (Fin n) ℝ) (e₁ e₂ : EdgeIdx k) :
    nonBacktrackingMatrix k β e₁ e₂ = if e₁.1.1 = e₂.1.2 then
      Real.tanh (β e₁.1.1 e₂.1.1) * ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ)
    else 0 := rfl

/-- Entrywise nonnegativity of `nonBacktrackingMatrix` for nonnegative couplings. -/
theorem nonBacktrackingMatrix_nonneg {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b)
    (e₁ e₂ : EdgeIdx k) : 0 ≤ nonBacktrackingMatrix k β e₁ e₂ := by
  rw [nonBacktrackingMatrix_def]
  by_cases h : e₁.1.1 = e₂.1.2
  · simp only [h, ↓reduceIte]; exact mul_nonneg (Real.tanh_nonneg (hβ _ _)) (Nat.cast_nonneg _)
  · simp [h]

/-- Matrix-vector product `(nonBacktrackingMatrix k β).mulVec v` written as a sum over classes. -/
theorem nonBacktrackingMatrix_mulVec (β : Matrix (Fin n) (Fin n) ℝ) (v : EdgeIdx k → ℝ)
    (e : EdgeIdx k) :
    (nonBacktrackingMatrix k β).mulVec v e =
      ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        Real.tanh (β e.1.1 c) * ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          v ⟨(c, e.1.1), hc⟩
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, nonBacktrackingMatrix_def, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun e₂ _ _ ↦ e₂.1.1) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun e₂ h₂ _ e₂' h₂' _ hfst ↦ Subtype.ext (Prod.ext hfst
      ((Finset.mem_filter.mp h₂).2.symm.trans (Finset.mem_filter.mp h₂').2)))
    (fun c _ hne ↦ ?_) (fun e₂ h₂ _ ↦ ?_)
  · have hc : k c e.1.1 ≠ 0 := by by_contra h0; exact hne (by simp [h0])
    exact ⟨⟨(c, e.1.1), hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simpa [hc] using hne, rfl⟩
  · have hd₂ : e.1.1 = e₂.1.2 := (Finset.mem_filter.mp h₂).2
    have hc : k e₂.1.1 e.1.1 ≠ 0 := hd₂.symm ▸ e₂.2
    have heq : ∀ h : k e₂.1.1 e.1.1 ≠ 0, (⟨(e₂.1.1, e.1.1), h⟩ : EdgeIdx k) = e₂ :=
      fun _ ↦ Subtype.ext (Prod.ext rfl hd₂)
    simp_rw [heq]; simp [hc]

/-- Unweighted non-backtracking matrix $\bar{\boldsymbol{M}}$ indexed by
$\mathcal{E} \times \mathcal{E}$. -/
def unweightedNonBacktrackingMatrix : Matrix (EdgeIdx k) (EdgeIdx k) ℝ :=
  fun e₁ e₂ ↦ if e₁.1.1 = e₂.1.2 then
    ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ)
  else 0
theorem unweightedNonBacktrackingMatrix_def (e₁ e₂ : EdgeIdx k) :
    unweightedNonBacktrackingMatrix k e₁ e₂ = if e₁.1.1 = e₂.1.2 then
      ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ)
    else 0 := rfl

/-- Entrywise nonnegativity of `unweightedNonBacktrackingMatrix`. -/
theorem unweightedNonBacktrackingMatrix_nonneg (e₁ e₂ : EdgeIdx k) :
    0 ≤ unweightedNonBacktrackingMatrix k e₁ e₂ := by
  rw [unweightedNonBacktrackingMatrix_def]
  by_cases h : e₁.1.1 = e₂.1.2
  · simp only [h, ↓reduceIte]; exact Nat.cast_nonneg _
  · simp [h]

/-- For homogeneous couplings $\beta_{ab} \equiv \beta_0$,
$\boldsymbol{M} = \tanh(\beta_0) \bar{\boldsymbol{M}}$. -/
theorem nonBacktrackingMatrix_const_coupling (β₀ : ℝ) :
    nonBacktrackingMatrix k (Matrix.of fun _ _ ↦ β₀) =
      Real.tanh β₀ • unweightedNonBacktrackingMatrix k := by
  ext e₁ e₂
  simp only [nonBacktrackingMatrix_def, unweightedNonBacktrackingMatrix_def, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Real spectral radius $\rho(\boldsymbol{M})$ of `nonBacktrackingMatrix k β` over $\mathbb{C}$. -/
noncomputable def nonBacktrackingSpectralRadius (β : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ ((nonBacktrackingMatrix k β).map (Complex.ofReal : ℝ → ℂ))).toReal
theorem nonBacktrackingSpectralRadius_def (β : Matrix (Fin n) (Fin n) ℝ) :
    nonBacktrackingSpectralRadius k β =
      (spectralRadius ℂ ((nonBacktrackingMatrix k β).map (Complex.ofReal : ℝ → ℂ))).toReal := rfl
theorem nonBacktrackingSpectralRadius_nonneg (β : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nonBacktrackingSpectralRadius k β := ENNReal.toReal_nonneg

/-- Real spectral radius $\rho(\bar{\boldsymbol{M}})$ of `unweightedNonBacktrackingMatrix k`. -/
noncomputable def unweightedSpectralRadius : ℝ :=
  (spectralRadius ℂ ((unweightedNonBacktrackingMatrix k).map (Complex.ofReal : ℝ → ℂ))).toReal
theorem unweightedSpectralRadius_def : unweightedSpectralRadius k =
    (spectralRadius ℂ ((unweightedNonBacktrackingMatrix k).map (Complex.ofReal : ℝ → ℂ))).toReal :=
  rfl
theorem unweightedSpectralRadius_nonneg : 0 ≤ unweightedSpectralRadius k := ENNReal.toReal_nonneg

/-- Forward cyclic adjacency $(a + 1) \equiv b \pmod n$. -/
def IsPlusAdj (a b : Fin n) : Prop := (a.1 + 1) % n = b.1
theorem isPlusAdj_def (a b : Fin n) : IsPlusAdj a b = ((a.1 + 1) % n = b.1) := rfl

/-- Backward cyclic adjacency $(b + 1) \equiv a \pmod n$. -/
def IsMinusAdj (a b : Fin n) : Prop := (b.1 + 1) % n = a.1
theorem isMinusAdj_def (a b : Fin n) : IsMinusAdj a b = ((b.1 + 1) % n = a.1) := rfl
theorem isMinusAdj_iff_isPlusAdj_swap (a b : Fin n) : IsMinusAdj a b ↔ IsPlusAdj b a := Iff.rfl

/-- Literal (unrelabeled) simply cyclic predicate matching the compiled text of
Definition `def: non-cyclic `. -/
def IsSimplyCyclicLiteral : Prop :=
  (∀ a b, 0 < k a b ↔ IsPlusAdj a b ∨ IsMinusAdj a b) ∧
    ¬ ∃ a b c d : Fin n, IsPlusAdj a b ∧ IsMinusAdj c d ∧ 2 ≤ k a b ∧ 2 ≤ k c d
theorem isSimplyCyclicLiteral_def : IsSimplyCyclicLiteral k =
    ((∀ a b, 0 < k a b ↔ IsPlusAdj a b ∨ IsMinusAdj a b) ∧
      ¬ ∃ a b c d : Fin n, IsPlusAdj a b ∧ IsMinusAdj c d ∧ 2 ≤ k a b ∧ 2 ≤ k c d) := rfl

/-- Relabeling-invariant simply cyclic predicate: there exists a permutation $\sigma$ making
the relabeled class graph literally simply cyclic. -/
def IsSimplyCyclic : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsSimplyCyclicLiteral (fun a b ↦ k (σ a) (σ b))
theorem isSimplyCyclic_def : IsSimplyCyclic k =
    (∃ σ : Equiv.Perm (Fin n), IsSimplyCyclicLiteral (fun a b ↦ k (σ a) (σ b))) := rfl

/-- Every literally simply cyclic matrix is simply cyclic (via the identity permutation). -/
theorem IsSimplyCyclicLiteral.to_isSimplyCyclic {k : Matrix (Fin n) (Fin n) ℕ}
    (h : IsSimplyCyclicLiteral k) : IsSimplyCyclic k := ⟨Equiv.refl (Fin n), h⟩

end NonBacktrackingAndCyclic

end Papers.arxiv_2403_14307
