module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2403_19471.RobustAssignment

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust Assignment Problem: K-Adaptability Reformulation and Errata 4b

This module formalizes Electronic Companion Section EC.3.3 (`\label{appsub:RAP_Kadapt}`,
`main.tex` lines 1295–1337) of Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow
Models for Robust Binary Optimization with Selective Adaptability*, `arXiv:2403.19471v1`, under
standard Lean axioms:

1. **$K$-adaptability inner value and repaired McCormick/LP dual (`main.tex` lines 1300–1336)**:
   `rapKAdaptInnerVal`, `rapUnitSimplex`, `RAPKAdaptDualFeasible` (with `0 ≤ μ` restored),
   `rapKAdaptDualObjVal`, `rapKAdaptDualOptVal`, `RAPKAdaptFeasible`, `rapKAdaptObjSet`, and
   `rapKAdaptMinOptVal`.
2. **Exact minimax/LP duality and primal-bound comparison**:
   `rapKAdaptInnerVal_eq_rapKAdaptDualOptVal` via Sion's minimax theorem on `rapUnitSimplex K ×ˢ
   rapUncertaintySet ξ₀` and `forall_mem_rapUncertaintySet_neg_dotProduct_le_iff`, plus the
   primal upper/lower bounds `rapMinMaxMinOptVal_le_rapKAdaptMinOptVal` and
   `neg_rapKAdaptMinOptVal_le_rapMaxMinMaxOptVal`.
3. **Errata 4b disproofs & unconditional concrete counterexample**:
   In `main.tex` lines 1315 & 1335, the authors write `\bmu \in \mathbb{R}^K` instead of
   `\bmu \in \mathbb{R}^K_+` (`0 ≤ μ`). Without `0 ≤ μ`, we prove:
   - `errata4b_rapKAdapt_infeasible_of_mu_neg`: for `n ≥ 1`, any `μ k < 0` is incompatible with
     `0 ≤ q k` (`main.tex` line 1335) and `q k i ≤ μ k` (`main.tex` line 1331), collapsing the
     bilinear-linearized MILP when `μ` is unrestricted in sign.
   - `errata4b_rapKAdapt_dual_unbounded_without_mu_nonneg`: for the unlinearized inner dual
     `RAPKAdaptUnrestrictedMuDualFeasible` (`main.tex` lines 1311–1316 verbatim), whenever some
     pair `(k₀, k₁)` and index `i₀` satisfy `y k₁ ≤ y k₀`, `0 ≤ y k₁`, `y k₁ i₀ < y k₀ i₀` and
     `0 < ξ₀ i₀`, the dual is nonempty and unbounded below (`-∞`).
   - `errata4b_rapKAdapt_concrete_dual_unbounded`: an unconditional concrete `n = 1, L = 1, M = 1,
     K = 2` genuine bipartite assignment witness showing `RAPKAdaptUnrestrictedMuDual` is unbounded
     below while the repaired dual equals `rapKAdaptInnerVal` and is bounded below by `-3`.

## Source correspondence & errata

Corresponds to `main.tex` (Section EC.3.3 lines 1295–1337) of
`arXiv:2403.19471v1`. Errata 4b (`0 ≤ μ` omitted in lines 1315 & 1335) is formalized and repaired
here.
-/

public section

namespace Papers.arxiv_2403_19471

open Optimization

section KAdaptabilityFormulation

/-- Standard probability simplex `{μ : Fin K → ℝ | 0 ≤ μ ∧ ∑ k, μ k = 1}`. -/
def rapUnitSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  {μ | 0 ≤ μ ∧ (∑ k : Fin K, μ k) = 1}

@[simp, grind =] lemma mem_rapUnitSimplex_iff {K : ℕ} {μ : Fin K → ℝ} :
    μ ∈ rapUnitSimplex K ↔ 0 ≤ μ ∧ (∑ k : Fin K, μ k) = 1 := Iff.rfl

private lemma convex_rapUnitSimplex (K : ℕ) : Convex ℝ (rapUnitSimplex K) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (h₁.1 k)) (mul_nonneg hb (h₂.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁.2, h₂.2, mul_one, hab]

private lemma nonempty_rapUnitSimplex {K : ℕ} (hK : 1 ≤ K) : (rapUnitSimplex K).Nonempty := by
  let k₀ : Fin K := ⟨0, hK⟩
  refine ⟨Pi.single k₀ (1 : ℝ), fun k ↦ ?_, by simp⟩
  by_cases h : k = k₀ <;> simp [h]

private lemma isCompact_rapUnitSimplex (K : ℕ) : IsCompact (rapUnitSimplex K) := by
  refine (isCompact_univ_pi fun _ : Fin K ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have heq : rapUnitSimplex K =
        (⋂ k : Fin K, {μ : Fin K → ℝ | 0 ≤ μ k}) ∩
          {μ : Fin K → ℝ | (∑ k : Fin K, μ k) = 1} := by
      ext μ; simp [rapUnitSimplex, Pi.le_def]
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
      (isClosed_eq (by fun_prop) continuous_const)
  · intro μ hμ k _
    refine ⟨hμ.1 k, ?_⟩
    rw [← hμ.2]
    exact Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ k)

/-- Inner adversarial value of $K$-adaptability (`main.tex` lines 1300–1306):
`max_{ξ ∈ Ξ} min_{k ∈ Fin K} -(ξ ⬝ᵥ y k)`. -/
noncomputable def rapKAdaptInnerVal {n K : ℕ} (ξ₀ : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) : ℝ :=
  sSup ((fun ξ : Fin n → ℝ ↦ sInf ((fun k : Fin K ↦ -(ξ ⬝ᵥ y k)) '' Set.univ)) ''
    rapUncertaintySet ξ₀)

lemma rapKAdaptInnerVal_def {n K : ℕ} (ξ₀ : Fin n → ℝ) (y : Fin K → Fin n → ℝ) :
    rapKAdaptInnerVal ξ₀ y =
      sSup ((fun ξ : Fin n → ℝ ↦ sInf ((fun k : Fin K ↦ -(ξ ⬝ᵥ y k)) '' Set.univ)) ''
        rapUncertaintySet ξ₀) := (rfl)

/-- Repaired inner LP/McCormick dual feasibility (`main.tex` lines 1311–1322 & 1327–1335, with
the missing nonnegativity `0 ≤ μ` restored). -/
def RAPKAdaptDualFeasible {n K : ℕ} (ξ₀ : Fin n → ℝ) (y : Fin K → Fin n → ℝ)
    (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ) (q : Fin K → Fin n → ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧ (0 ≤ μ ∧ (∑ k : Fin K, μ k) = 1) ∧
    (∀ k : Fin K, 0 ≤ q k) ∧
    (∀ (k : Fin K) (i : Fin n), q k i ≤ y k i ∧ q k i ≤ μ k ∧ μ k + y k i - 1 ≤ q k i) ∧
    (∀ i : Fin n, lam1 i - lam2 i = -∑ k : Fin K, ξ₀ i * q k i) ∧
    (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0)

@[simp, grind =] lemma rapKAdaptDualFeasible_iff {n K : ℕ} {ξ₀ : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {lam1 lam2 π : Fin n → ℝ} {μ : Fin K → ℝ} {α : ℝ}
    {q : Fin K → Fin n → ℝ} :
    RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧ (0 ≤ μ ∧ (∑ k : Fin K, μ k) = 1) ∧
        (∀ k : Fin K, 0 ≤ q k) ∧
        (∀ (k : Fin K) (i : Fin n), q k i ≤ y k i ∧ q k i ≤ μ k ∧ μ k + y k i - 1 ≤ q k i) ∧
        (∀ i : Fin n, lam1 i - lam2 i = -∑ k : Fin K, ξ₀ i * q k i) ∧
        (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0) := Iff.rfl

/-- Set of repaired inner $K$-adaptability dual objective values for fixed `y`. -/
def rapKAdaptDualObjSet {n K : ℕ} (ξ₀ : Fin n → ℝ) (y : Fin K → Fin n → ℝ) : Set ℝ :=
  {val | ∃ (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ) (q : Fin K → Fin n → ℝ),
    RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}

@[simp, grind =] lemma mem_rapKAdaptDualObjSet_iff {n K : ℕ} {ξ₀ : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {val : ℝ} :
    val ∈ rapKAdaptDualObjSet ξ₀ y ↔
      ∃ (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ) (q : Fin K → Fin n → ℝ),
        RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val := Iff.rfl

/-- Repaired inner $K$-adaptability dual optimal value `sInf (rapKAdaptDualObjSet ξ₀ y)`. -/
noncomputable def rapKAdaptDualOptVal {n K : ℕ} (ξ₀ : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) : ℝ := sInf (rapKAdaptDualObjSet ξ₀ y)

lemma rapKAdaptDualOptVal_def {n K : ℕ} (ξ₀ : Fin n → ℝ) (y : Fin K → Fin n → ℝ) :
    rapKAdaptDualOptVal ξ₀ y = sInf (rapKAdaptDualObjSet ξ₀ y) := (rfl)

/-- Full repaired $K$-adaptability MILP feasibility (`main.tex` lines 1327–1336). -/
def RAPKAdaptFeasible {n L M K : ℕ} (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ)
    (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ)
    (q : Fin K → Fin n → ℝ) : Prop :=
  x ∈ rapFirstStageSet β_card ∧
    (∀ k : Fin K, y k ∈ rapAssignmentSet links a bCap ∧ y k ≤ x) ∧
    RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q

@[simp, grind =] lemma rapKAdaptFeasible_iff {n L M K : ℕ} {links : Fin n → Fin L × Fin M}
    {a : Fin L → ℝ} {bCap : Fin M → ℝ} {β_card : ℝ} {ξ₀ : Fin n → ℝ} {x : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {lam1 lam2 π : Fin n → ℝ} {μ : Fin K → ℝ} {α : ℝ}
    {q : Fin K → Fin n → ℝ} :
    RAPKAdaptFeasible links a bCap β_card ξ₀ x y lam1 lam2 π μ α q ↔
      x ∈ rapFirstStageSet β_card ∧
        (∀ k : Fin K, y k ∈ rapAssignmentSet links a bCap ∧ y k ≤ x) ∧
        RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q := Iff.rfl

/-- Set of objective values for the full repaired $K$-adaptability MILP. -/
def rapKAdaptObjSet {n L M K : ℕ} (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ)
    (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) : Set ℝ :=
  {val | ∃ (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ)
    (μ : Fin K → ℝ) (α : ℝ) (q : Fin K → Fin n → ℝ),
    RAPKAdaptFeasible links a bCap β_card ξ₀ x y lam1 lam2 π μ α q ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}

@[simp, grind =] lemma mem_rapKAdaptObjSet_iff {n L M K : ℕ} {links : Fin n → Fin L × Fin M}
    {a : Fin L → ℝ} {bCap : Fin M → ℝ} {β_card : ℝ} {ξ₀ : Fin n → ℝ} {val : ℝ} :
    val ∈ rapKAdaptObjSet (K := K) links a bCap β_card ξ₀ ↔
      ∃ (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ)
        (μ : Fin K → ℝ) (α : ℝ) (q : Fin K → Fin n → ℝ),
        RAPKAdaptFeasible links a bCap β_card ξ₀ x y lam1 lam2 π μ α q ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val := Iff.rfl

/-- Repaired $K$-adaptability MILP minimization optimal value (`main.tex` line 1327). -/
noncomputable def rapKAdaptMinOptVal {n L M K : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) : ℝ :=
  sInf (rapKAdaptObjSet (K := K) links a bCap β_card ξ₀)

lemma rapKAdaptMinOptVal_def {n L M K : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) :
    rapKAdaptMinOptVal (K := K) links a bCap β_card ξ₀ =
      sInf (rapKAdaptObjSet (K := K) links a bCap β_card ξ₀) := (rfl)

private lemma mccormick_eq_mul_of_isBinary {q y μ : ℝ} (h0 : 0 ≤ q)
    (hy : IsBinary y) (hqy : q ≤ y) (hqμ : q ≤ μ) (hlb : μ + y - 1 ≤ q) :
    q = μ * y := by
  rcases (isBinary_iff y).mp hy with rfl | rfl <;> linarith

private lemma rapKAdaptDualFeasible_iff_conv_adversarial {n K : ℕ} {ξ₀ : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} (hy : ∀ k : Fin K, IsBinaryVec (y k))
    {lam1 lam2 π : Fin n → ℝ} {μ : Fin K → ℝ} {α : ℝ} :
    (∃ q : Fin K → Fin n → ℝ, RAPKAdaptDualFeasible ξ₀ y lam1 lam2 π μ α q) ↔
      μ ∈ rapUnitSimplex K ∧
        RAPAdversarialDualFeasible ξ₀ (fun i : Fin n ↦ ∑ k : Fin K, μ k * y k i)
          lam1 lam2 π α := by
  constructor
  · rintro ⟨q, hfeas⟩
    rw [rapKAdaptDualFeasible_iff] at hfeas
    rcases hfeas with ⟨h1, h2, hπ, hα, hμ, hq0, hmc, heq1, heq2⟩
    have hq_eq : ∀ (k : Fin K) (i : Fin n), q k i = μ k * y k i := fun k i ↦
      mccormick_eq_mul_of_isBinary (hq0 k i) (hy k i)
        (hmc k i).1 (hmc k i).2.1 (hmc k i).2.2
    rw [rapAdversarialDualFeasible_iff]
    refine ⟨hμ, h1, h2, hπ, hα, fun i ↦ ?_, heq2⟩
    rw [heq1 i]
    simp only [hq_eq, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rintro ⟨hμ, hadv⟩
    rw [rapAdversarialDualFeasible_iff] at hadv
    rcases hadv with ⟨h1, h2, hπ, hα, heq1, heq2⟩
    refine ⟨fun k i ↦ μ k * y k i, h1, h2, hπ, hα, hμ, ?_, ?_, fun i ↦ ?_, heq2⟩
    · intro k i; exact mul_nonneg (hμ.1 k) (hy k i).nonneg
    · intro k i
      have hμ1 : μ k ≤ 1 := hμ.2 ▸ Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ k)
      dsimp only
      rcases (isBinary_iff (y k i)).mp (hy k i) with hy0 | hy1
      · rw [hy0, mul_zero, add_zero]; exact ⟨le_rfl, hμ.1 k, by linarith⟩
      · rw [hy1, mul_one]; exact ⟨hμ1, le_rfl, by linarith⟩
    · rw [heq1 i]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma bilinear_kernel_eq_dot {n K : ℕ} (y : Fin K → Fin n → ℝ)
    (μ : Fin K → ℝ) (ξ : Fin n → ℝ) :
    (∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k)) = -(ξ ⬝ᵥ fun i : Fin n ↦ ∑ k : Fin K, μ k * y k i) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sInf_simplex_bilinear_eq_sInf_univ {n K : ℕ} (hK : 1 ≤ K)
    (y : Fin K → Fin n → ℝ) (ξ : Fin n → ℝ) :
    sInf ((fun μ : Fin K → ℝ ↦ ∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k)) '' rapUnitSimplex K) =
      sInf ((fun k : Fin K ↦ -(ξ ⬝ᵥ y k)) '' Set.univ) := by
  have hk_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let m0 : ℝ := Finset.univ.inf' hk_ne fun k : Fin K ↦ -(ξ ⬝ᵥ y k)
  obtain ⟨k0, _, hk0_eq⟩ := Finset.exists_mem_eq_inf' hk_ne fun k : Fin K ↦ -(ξ ⬝ᵥ y k)
  have hm0_le : ∀ k : Fin K, m0 ≤ -(ξ ⬝ᵥ y k) := fun k ↦
    Finset.inf'_le (f := fun j : Fin K ↦ -(ξ ⬝ᵥ y j)) (Finset.mem_univ k)
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨m0, ?_⟩ ⟨fun k ↦ if k = k0 then 1 else 0, ?_, ?_⟩
    · rintro _ ⟨μ, hμ, rfl⟩
      calc m0 = (∑ k : Fin K, μ k) * m0 := by rw [hμ.2, one_mul]
        _ = ∑ k : Fin K, μ k * m0 := by rw [Finset.sum_mul]
        _ ≤ ∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hm0_le k) (hμ.1 k)
    · exact ⟨fun k ↦ by by_cases h : k = k0 <;> simp [h], by simp⟩
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← hk0_eq]
      exact le_antisymm
        (le_csInf ⟨_, k0, Set.mem_univ k0, rfl⟩ fun _ ⟨k, _, hk⟩ ↦ hk ▸ hm0_le k)
        (csInf_le ⟨m0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hm0_le k⟩
          ⟨k0, Set.mem_univ k0, hk0_eq.symm⟩)
  · refine le_csInf ((nonempty_rapUnitSimplex hK).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hinf_le : sInf ((fun k : Fin K ↦ -(ξ ⬝ᵥ y k)) '' Set.univ) ≤ m0 := by
      have hm_le : -(ξ ⬝ᵥ y k0) = m0 := hk0_eq.symm
      rw [← hm_le]
      exact csInf_le ⟨m0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hm0_le k⟩ ⟨k0, Set.mem_univ k0, rfl⟩
    refine hinf_le.trans ?_
    calc m0 = ∑ k : Fin K, μ k * m0 := by rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hm0_le k) (hμ.1 k)

/-- **Exact $K$-Adaptability Inner Minimax & LP Duality (`main.tex` lines 1300–1322)**:
when `1 ≤ K`, `∀ i, 0 < ξ₀ i`, and `∀ k, IsBinaryVec (y k)`, `rapKAdaptInnerVal ξ₀ y` equals
`rapKAdaptDualOptVal ξ₀ y`. -/
theorem rapKAdaptInnerVal_eq_rapKAdaptDualOptVal {n K : ℕ} (hK : 1 ≤ K) {ξ₀ : Fin n → ℝ}
    (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) {y : Fin K → Fin n → ℝ} (hy : ∀ k : Fin K, IsBinaryVec (y k)) :
    rapKAdaptInnerVal ξ₀ y = rapKAdaptDualOptVal ξ₀ y := by
  let X : Set (Fin K → ℝ) := rapUnitSimplex K
  let Y : Set (Fin n → ℝ) := rapUncertaintySet ξ₀
  let L : (Fin K → ℝ) → (Fin n → ℝ) → ℝ := fun μ ξ ↦ ∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k)
  have hX_ne : X.Nonempty := nonempty_rapUnitSimplex hK
  have hY_ne : Y.Nonempty := nonempty_rapUncertaintySet hξ₀
  have hY_comp : IsCompact Y := isCompact_rapUncertaintySet hξ₀
  have hcont_x : ∀ ξ ∈ Y, ContinuousOn (fun μ : Fin K → ℝ ↦ L μ ξ) X := fun ξ _ ↦ by
    change ContinuousOn (fun μ : Fin K → ℝ ↦ ∑ k : Fin K, μ k * -(ξ ⬝ᵥ y k)) X
    fun_prop
  have hconv_x : ∀ ξ ∈ Y, ConvexOn ℝ X (fun μ : Fin K → ℝ ↦ L μ ξ) := fun ξ _ ↦ by
    refine ⟨convex_rapUnitSimplex K, fun μ₁ _ μ₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcont_y : ∀ μ ∈ X, ContinuousOn (fun ξ : Fin n → ℝ ↦ L μ ξ) Y := fun μ _ ↦ by
    have hL : (fun ξ : Fin n → ℝ ↦ L μ ξ) = fun ξ ↦ -∑ i : Fin n, ξ i * ∑ k : Fin K, μ k * y k i :=
      funext fun ξ ↦ bilinear_kernel_eq_dot y μ ξ
    rw [hL]
    fun_prop
  have hconc_y : ∀ μ ∈ X, ConcaveOn ℝ Y (fun ξ : Fin n → ℝ ↦ L μ ξ) := fun μ _ ↦ by
    refine ⟨convex_rapUncertaintySet ξ₀, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    have hL : ∀ ξ : Fin n → ℝ, L μ ξ = -(ξ ⬝ᵥ fun i : Fin n ↦ ∑ k : Fin K, μ k * y k i) :=
      fun ξ ↦ bilinear_kernel_eq_dot y μ ξ
    simp only [hL, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hbdd_below : ∀ ξ ∈ Y, BddBelow ((fun μ ↦ L μ ξ) '' X) := fun ξ hξ ↦
    ((isCompact_rapUnitSimplex K).image_of_continuousOn (hcont_x ξ hξ)).bddBelow
  have hsion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hX_ne hY_ne hY_comp hbdd_below hcont_x hconv_x hcont_y hconc_y
  have hmaximin : GameTheory.maximinValue X Y L = rapKAdaptInnerVal ξ₀ y := by
    rw [GameTheory.maximinValue_def, rapKAdaptInnerVal_def]
    exact congrArg sSup (Set.image_congr fun ξ _ ↦ sInf_simplex_bilinear_eq_sInf_univ hK y ξ)
  have hminimax_eq : GameTheory.minimaxValue X Y L = rapKAdaptDualOptVal ξ₀ y := by
    rw [GameTheory.minimaxValue_def, rapKAdaptDualOptVal_def]
    let S₁ : Set ℝ := (fun μ ↦ sSup ((fun ξ ↦ L μ ξ) '' Y)) '' X
    have hS₁_ne : S₁.Nonempty := hX_ne.image _
    have hS₁_bdd : BddBelow S₁ := by
      rcases hY_ne with ⟨ξ₁, hξ₁⟩
      refine ⟨sInf ((fun μ ↦ L μ ξ₁) '' X), ?_⟩
      rintro _ ⟨μ, hμ, rfl⟩
      have hbdd_sup : BddAbove ((fun ξ ↦ L μ ξ) '' Y) :=
        (hY_comp.image_of_continuousOn (hcont_y μ hμ)).bddAbove
      exact (csInf_le (hbdd_below ξ₁ hξ₁) ⟨μ, hμ, rfl⟩).trans (le_csSup hbdd_sup ⟨ξ₁, hξ₁, rfl⟩)
    have hdual_ne : (rapKAdaptDualObjSet ξ₀ y).Nonempty := by
      rcases hX_ne with ⟨μ₀, hμ₀⟩
      rcases exists_rapAdversarialDualFeasible ξ₀ (fun i ↦ ∑ k, μ₀ k * y k i) with
        ⟨l1, l2, π, α, hadv⟩
      rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy).mpr ⟨hμ₀, hadv⟩ with ⟨q, hfeas⟩
      exact ⟨rapAdversarialDualObjVal l1 l2 π α, l1, l2, π, μ₀, α, q, hfeas, rfl⟩
    have hdual_bdd : BddBelow (rapKAdaptDualObjSet ξ₀ y) := by
      refine ⟨-(∑ i : Fin n, ξ₀ i), ?_⟩
      rintro _ ⟨l1, l2, π, μ, α, q, hfeas, rfl⟩
      rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy).mp ⟨q, hfeas⟩ with ⟨hμ, hadv⟩
      have hle1 : -(∑ i : Fin n, ξ₀ i) ≤ -(ξ₀ ⬝ᵥ fun i ↦ ∑ k, μ k * y k i) := by
        simp only [dotProduct, neg_le_neg_iff]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsum_le1 : (∑ k : Fin K, μ k * y k i) ≤ 1 := calc
          ∑ k : Fin K, μ k * y k i ≤ ∑ k : Fin K, μ k * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy k i).le_one (hμ.1 k)
          _ = 1 := by simp [hμ.2]
        exact (mul_le_mul_of_nonneg_left hsum_le1 (hξ₀ i).le).trans_eq (mul_one _)
      exact hle1.trans (neg_dotProduct_le_rapAdversarialDualObjVal hξ₀
        (mem_rapUncertaintySet_self hξ₀) hadv)
    refine le_antisymm (le_csInf hdual_ne ?_) (le_csInf hS₁_ne ?_)
    · rintro _ ⟨l1, l2, π, μ, α, q, hfeas, rfl⟩
      rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy).mp ⟨q, hfeas⟩ with ⟨hμ, hadv⟩
      have hsup_le : sSup ((fun ξ ↦ L μ ξ) '' Y) ≤ rapAdversarialDualObjVal l1 l2 π α := by
        refine csSup_le (hY_ne.image _) ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        change L μ ξ ≤ rapAdversarialDualObjVal l1 l2 π α
        rw [show L μ ξ = -(ξ ⬝ᵥ fun i : Fin n ↦ ∑ k : Fin K, μ k * y k i) from
          bilinear_kernel_eq_dot y μ ξ]
        exact neg_dotProduct_le_rapAdversarialDualObjVal hξ₀ hξ hadv
      exact (csInf_le hS₁_bdd ⟨μ, hμ, rfl⟩).trans hsup_le
    · rintro _ ⟨μ, hμ, rfl⟩
      let v : ℝ := sSup ((fun ξ ↦ L μ ξ) '' Y)
      have hbdd_sup : BddAbove ((fun ξ ↦ L μ ξ) '' Y) :=
        (hY_comp.image_of_continuousOn (hcont_y μ hμ)).bddAbove
      have hrob : ∀ ξ ∈ rapUncertaintySet ξ₀, -(ξ ⬝ᵥ fun i ↦ ∑ k, μ k * y k i) ≤ v :=
        fun ξ hξ ↦ by
          rw [← bilinear_kernel_eq_dot]
          exact le_csSup hbdd_sup ⟨ξ, hξ, rfl⟩
      rcases (forall_mem_rapUncertaintySet_neg_dotProduct_le_iff hξ₀ _ v).mp hrob with
        ⟨l1, l2, π, α, hadv, hle⟩
      rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy).mpr ⟨hμ, hadv⟩ with ⟨q, hfeas⟩
      exact (csInf_le hdual_bdd ⟨l1, l2, π, μ, α, q, hfeas, rfl⟩).trans hle
  rw [← hmaximin, ← hminimax_eq, hsion]

/-- **Primal Bound of $K$-Adaptability (`main.tex` lines 1295–1336)**:
`rapMinMaxMinOptVal links a bCap β_card ξ₀ ≤ rapKAdaptMinOptVal links a bCap β_card ξ₀`. -/
theorem rapMinMaxMinOptVal_le_rapKAdaptMinOptVal {n L M K : ℕ} (hK : 1 ≤ K)
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap)
    {β_card : ℝ} (hβ : 0 ≤ β_card) {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    rapMinMaxMinOptVal links a bCap β_card ξ₀ ≤
      rapKAdaptMinOptVal (K := K) links a bCap β_card ξ₀ := by
  have hk0 : Fin K := ⟨0, hK⟩
  have hobj_ne : (rapKAdaptObjSet (K := K) links a bCap β_card ξ₀).Nonempty := by
    rcases nonempty_rapUnitSimplex hK with ⟨μ₀, hμ₀⟩
    rcases exists_rapAdversarialDualFeasible ξ₀ 0 with ⟨l1, l2, π, α, hadv⟩
    have hy0 : ∀ k : Fin K, IsBinaryVec (0 : Fin n → ℝ) := fun _ ↦ isBinaryVec_zero
    have hadv' : RAPAdversarialDualFeasible ξ₀
        (fun i : Fin n ↦ ∑ k : Fin K, μ₀ k * (0 : Fin n → ℝ) i) l1 l2 π α := by
      simpa using hadv
    rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy0).mpr ⟨hμ₀, hadv'⟩ with ⟨q, hq⟩
    exact ⟨_, 0, fun _ ↦ 0, l1, l2, π, μ₀, α, q,
      ⟨zero_mem_rapFirstStageSet hβ, fun _ ↦ ⟨zero_mem_rapAssignmentSet links a hb, le_rfl⟩, hq⟩,
      rfl⟩
  rw [rapKAdaptMinOptVal_def, rapMinMaxMinOptVal_def]
  let Xf := {x ∈ rapFirstStageSet β_card |
    (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty}
  have hXf_bdd : BddBelow ((fun x ↦ sSup ((fun ξ ↦ sInf ((fun y ↦ -(ξ ⬝ᵥ y)) ''
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) '' Xf) :=
    (((finite_setOf_isBinaryVec (Fin n)).subset fun _ hx ↦
      (mem_rapFirstStageSet_iff.mp (Set.mem_sep_iff.mp hx).1).1).image _).bddBelow
  refine le_csInf hobj_ne ?_
  rintro _ ⟨x, y, l1, l2, π, μ, α, q, ⟨hx, hy_ass, hdual⟩, rfl⟩
  have hy_bin : ∀ k : Fin K, IsBinaryVec (y k) := fun k ↦
    (mem_rapAssignmentSet_iff.mp (hy_ass k).1).1
  have hyk_mem : y hk0 ∈ rapAssignmentSet links a bCap ∩ rapLinkingSet n x :=
    ⟨(hy_ass hk0).1, mem_rapLinkingSet_iff.mpr (hy_ass hk0).2⟩
  have hx_mem : x ∈ Xf := ⟨hx, ⟨y hk0, hyk_mem⟩⟩
  have hinner_le : sSup ((fun ξ ↦ sInf ((fun w ↦ -(ξ ⬝ᵥ w)) ''
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀) ≤
      rapKAdaptInnerVal ξ₀ y := by
    rw [rapKAdaptInnerVal_def]
    refine csSup_le ((nonempty_rapUncertaintySet hξ₀).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hrec_le :
        sInf ((fun w ↦ -(ξ ⬝ᵥ w)) '' (rapAssignmentSet links a bCap ∩ rapLinkingSet n x)) ≤
        sInf ((fun k : Fin K ↦ -(ξ ⬝ᵥ y k)) '' Set.univ) := by
      refine le_csInf (Set.Nonempty.image _ ⟨hk0, Set.mem_univ hk0⟩) ?_
      rintro _ ⟨k, _, rfl⟩
      have hbdd_w : BddBelow ((fun w ↦ -(ξ ⬝ᵥ w)) ''
          (rapAssignmentSet links a bCap ∩ rapLinkingSet n x)) :=
        (((finite_setOf_isBinaryVec (Fin n)).subset fun w
            (hw : w ∈ rapAssignmentSet links a bCap ∩ rapLinkingSet n x) ↦
          (mem_rapAssignmentSet_iff.mp hw.1).1).image _).bddBelow
      exact csInf_le hbdd_w ⟨y k, ⟨(hy_ass k).1, mem_rapLinkingSet_iff.mpr (hy_ass k).2⟩, rfl⟩
    have hcont_k : Continuous fun ξ' : Fin n → ℝ ↦
        sInf ((fun k : Fin K ↦ -(ξ' ⬝ᵥ y k)) '' Set.univ) := by
      have heq : (fun ξ' : Fin n → ℝ ↦ sInf ((fun k : Fin K ↦ -(ξ' ⬝ᵥ y k)) '' Set.univ)) =
          fun ξ' ↦ Finset.univ.inf' ⟨hk0, Finset.mem_univ hk0⟩ fun k ↦ -(ξ' ⬝ᵥ y k) := by
        ext ξ'
        have hm_le : ∀ k : Fin K,
            (Finset.univ.inf' ⟨hk0, Finset.mem_univ hk0⟩ fun j ↦ -(ξ' ⬝ᵥ y j)) ≤ -(ξ' ⬝ᵥ y k) :=
          fun k ↦ Finset.inf'_le (f := fun j ↦ -(ξ' ⬝ᵥ y j)) (Finset.mem_univ k)
        obtain ⟨k1, _, hk1⟩ := Finset.exists_mem_eq_inf' ⟨hk0, Finset.mem_univ hk0⟩
          fun j ↦ -(ξ' ⬝ᵥ y j)
        refine le_antisymm ?_ ?_
        · rw [hk1]
          exact csInf_le ⟨Finset.univ.inf' ⟨hk0, Finset.mem_univ hk0⟩ fun j ↦ -(ξ' ⬝ᵥ y j),
            fun _ ⟨k, _, hk⟩ ↦ hk ▸ hm_le k⟩ ⟨k1, Set.mem_univ k1, rfl⟩
        · exact le_csInf ⟨_, hk0, Set.mem_univ hk0, rfl⟩ fun _ ⟨k, _, hk⟩ ↦ hk ▸ hm_le k
      rw [heq]
      refine Continuous.finset_inf'_apply _ fun k _ ↦ ?_
      change Continuous fun ξ' : Fin n → ℝ ↦ -∑ i, ξ' i * y k i; fun_prop
    exact hrec_le.trans (le_csSup ((isCompact_rapUncertaintySet hξ₀).image hcont_k).bddAbove
      ⟨ξ, hξ, rfl⟩)
  have hdual_le : rapKAdaptInnerVal ξ₀ y ≤ rapAdversarialDualObjVal l1 l2 π α := by
    rw [rapKAdaptInnerVal_eq_rapKAdaptDualOptVal hK hξ₀ hy_bin, rapKAdaptDualOptVal_def]
    have hdual_bdd : BddBelow (rapKAdaptDualObjSet ξ₀ y) := by
      refine ⟨-(∑ i : Fin n, ξ₀ i), ?_⟩
      rintro _ ⟨l1', l2', π', μ', α', q', hfeas', rfl⟩
      rcases (rapKAdaptDualFeasible_iff_conv_adversarial hy_bin).mp ⟨q', hfeas'⟩ with ⟨hμ', hadv'⟩
      have hle1 : -(∑ i : Fin n, ξ₀ i) ≤ -(ξ₀ ⬝ᵥ fun i ↦ ∑ k, μ' k * y k i) := by
        simp only [dotProduct, neg_le_neg_iff]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsum_le1 : (∑ k : Fin K, μ' k * y k i) ≤ 1 := calc
          ∑ k : Fin K, μ' k * y k i ≤ ∑ k : Fin K, μ' k * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy_bin k i).le_one (hμ'.1 k)
          _ = 1 := by simp [hμ'.2]
        exact (mul_le_mul_of_nonneg_left hsum_le1 (hξ₀ i).le).trans_eq (mul_one _)
      exact hle1.trans (neg_dotProduct_le_rapAdversarialDualObjVal hξ₀
        (mem_rapUncertaintySet_self hξ₀) hadv')
    exact csInf_le hdual_bdd ⟨l1, l2, π, μ, α, q, hdual, rfl⟩
  exact ((csInf_le hXf_bdd ⟨x, hx_mem, rfl⟩).trans hinner_le).trans hdual_le

/-- Reward-formulation lower bound from $K$-adaptability: `-rapKAdaptMinOptVal ≤
rapMaxMinMaxOptVal` (`main.tex` lines 1295–1336). -/
theorem neg_rapKAdaptMinOptVal_le_rapMaxMinMaxOptVal {n L M K : ℕ} (hK : 1 ≤ K)
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap)
    {β_card : ℝ} (hβ : 0 ≤ β_card) {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    -rapKAdaptMinOptVal (K := K) links a bCap β_card ξ₀ ≤
      rapMaxMinMaxOptVal links a bCap β_card ξ₀ := by
  rw [rapMaxMinMaxOptVal_eq_neg_rapMinMaxMinOptVal]
  exact neg_le_neg (rapMinMaxMinOptVal_le_rapKAdaptMinOptVal hK links a hb hβ hξ₀)

end KAdaptabilityFormulation

section Errata4b

/-- **Errata 4b (Linearized MILP collapse)**: in `main.tex` line 1335, `μ` is declared as
`μ ∈ ℝ^K` without `0 ≤ μ`. Whenever `n ≥ 1` and `μ k < 0`, no `q` can satisfy both `0 ≤ q k`
(`main.tex` line 1335) and `q k i ≤ μ k` (`main.tex` line 1331). -/
theorem errata4b_rapKAdapt_infeasible_of_mu_neg {n K : ℕ} (hn : 1 ≤ n)
    {μ : Fin K → ℝ} {k : Fin K} (hμ : μ k < 0) (q : Fin K → Fin n → ℝ) :
    ¬ ((0 ≤ q k) ∧ (∀ i : Fin n, q k i ≤ μ k)) := by
  rintro ⟨hq0, hqμ⟩
  have h0 : 0 ≤ q k ⟨0, hn⟩ := hq0 ⟨0, hn⟩
  have h1 : q k ⟨0, hn⟩ ≤ μ k := hqμ ⟨0, hn⟩
  linarith

/-- Unrepaired inner dual feasibility from `main.tex` lines 1311–1316 verbatim, with
`μ : Fin K → ℝ` unrestricted in sign (missing `0 ≤ μ`). -/
def RAPKAdaptUnrestrictedMuDualFeasible {n K : ℕ} (ξ₀ : Fin n → ℝ) (y : Fin K → Fin n → ℝ)
    (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧ (∑ k : Fin K, μ k) = 1 ∧
    (∀ i : Fin n, lam1 i - lam2 i = -∑ k : Fin K, ξ₀ i * μ k * y k i) ∧
    (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0)

@[simp, grind =] lemma rapKAdaptUnrestrictedMuDualFeasible_iff {n K : ℕ} {ξ₀ : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {lam1 lam2 π : Fin n → ℝ} {μ : Fin K → ℝ} {α : ℝ} :
    RAPKAdaptUnrestrictedMuDualFeasible ξ₀ y lam1 lam2 π μ α ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧ (∑ k : Fin K, μ k) = 1 ∧
        (∀ i : Fin n, lam1 i - lam2 i = -∑ k : Fin K, ξ₀ i * μ k * y k i) ∧
        (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0) := Iff.rfl

/-- Objective value set of the unrepaired `μ ∈ ℝ^K` dual (`main.tex` lines 1311–1316). -/
def rapKAdaptUnrestrictedMuDualObjSet {n K : ℕ} (ξ₀ : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) : Set ℝ :=
  {val | ∃ (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ),
    RAPKAdaptUnrestrictedMuDualFeasible ξ₀ y lam1 lam2 π μ α ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}

@[simp, grind =] lemma mem_rapKAdaptUnrestrictedMuDualObjSet_iff {n K : ℕ} {ξ₀ : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {val : ℝ} :
    val ∈ rapKAdaptUnrestrictedMuDualObjSet ξ₀ y ↔
      ∃ (lam1 lam2 π : Fin n → ℝ) (μ : Fin K → ℝ) (α : ℝ),
        RAPKAdaptUnrestrictedMuDualFeasible ξ₀ y lam1 lam2 π μ α ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val := Iff.rfl

/-- **Errata 4b (Unbounded dual without `0 ≤ μ`)**: under `0 < ξ₀ i₀`, if two recourse vectors
satisfy `0 ≤ y k₁`, `y k₁ ≤ y k₀`, and `y k₁ i₀ < y k₀ i₀` (e.g. a nonempty assignment `y k₀` vs.
`y k₁ = 0`, or vectors differing in one positive coordinate), then taking
`μ(t) = (1 + t) e_{k₀} - t e_{k₁}` (`t ≥ 0`) drives `rapAdversarialDualObjVal → -∞`, so
`rapKAdaptUnrestrictedMuDualObjSet ξ₀ y` is nonempty and NOT bounded below. -/
theorem errata4b_rapKAdapt_dual_unbounded_without_mu_nonneg {n K : ℕ}
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i)
    {y : Fin K → Fin n → ℝ} {k₀ k₁ : Fin K} {i₀ : Fin n}
    (hy₁_nn : 0 ≤ y k₁) (hy_le : y k₁ ≤ y k₀) (hlt : y k₁ i₀ < y k₀ i₀) :
    (rapKAdaptUnrestrictedMuDualObjSet ξ₀ y).Nonempty ∧
      ¬ BddBelow (rapKAdaptUnrestrictedMuDualObjSet ξ₀ y) := by
  have hk_ne : k₀ ≠ k₁ := fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)
  have hray : ∀ t : ℝ, 0 ≤ t → ∃ val ∈ rapKAdaptUnrestrictedMuDualObjSet ξ₀ y,
      val ≤ (-(∑ i : Fin n, ξ₀ i * y k₁ i) / 2) -
        ((ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2) * t := by
    intro t ht
    let μ : Fin K → ℝ := fun k ↦ if k = k₀ then 1 + t else if k = k₁ then -t else 0
    let w : Fin n → ℝ := fun i ↦ ξ₀ i * ((1 + t) * y k₀ i - t * y k₁ i)
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by
      have h1 : 0 ≤ (1 + t) * y k₀ i - t * y k₁ i := calc
        (1 + t) * y k₀ i - t * y k₁ i = y k₀ i + t * (y k₀ i - y k₁ i) := by ring
        _ ≥ 0 := add_nonneg ((hy₁_nn i).trans (hy_le i))
          (mul_nonneg ht (sub_nonneg.mpr (hy_le i)))
      exact mul_nonneg (hξ₀ i).le h1
    let l1 : Fin n → ℝ := 0
    let l2 : Fin n → ℝ := w
    let π : Fin n → ℝ := w
    have hμ_sum : (∑ k : Fin K, μ k) = 1 := by
      have hsplit : ∀ k : Fin K, μ k =
          (if k = k₀ then 1 + t else 0) + (if k = k₁ then -t else 0) := fun k ↦ by
        by_cases h0 : k = k₀
        · subst h0; simp [μ, hk_ne]
        · by_cases h1 : k = k₁
          · subst h1; simp [μ, hk_ne.symm]
          · simp [μ, h0, h1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have heq_μ : ∀ i : Fin n, (∑ k : Fin K, ξ₀ i * μ k * y k i) = w i := fun i ↦ by
      have hsplit : ∀ k : Fin K, ξ₀ i * μ k * y k i =
          (if k = k₀ then ξ₀ i * (1 + t) * y k₀ i else 0) +
            (if k = k₁ then ξ₀ i * (-t) * y k₁ i else 0) := fun k ↦ by
        by_cases h0 : k = k₀
        · subst h0; simp [μ, hk_ne]
        · by_cases h1 : k = k₁
          · subst h1; simp [μ, hk_ne.symm]
          · simp [μ, h0, h1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [w]; ring
    have hfeas : RAPKAdaptUnrestrictedMuDualFeasible ξ₀ y l1 l2 π μ 0 := by
      refine ⟨le_rfl, hw_nn, hw_nn, le_rfl, hμ_sum, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp [l1, l2, heq_μ i]
      · simp [l1, l2, π]
    have hobj_val : rapAdversarialDualObjVal l1 l2 π 0 = -(∑ i : Fin n, w i) / 2 := by
      rw [rapAdversarialDualObjVal_apply]
      simp only [l1, l2, π, Pi.zero_apply, zero_sub, mul_zero, zero_add]
      have hsum : (∑ i : Fin n, (-w i + (1 / 2 : ℝ) * w i)) = -(∑ i : Fin n, w i) / 2 := by
        have hterm : ∀ i : Fin n, (-w i + (1 / 2 : ℝ) * w i) = -(w i / 2) := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      rw [hsum]
    have hterm_i0 : ξ₀ i₀ * y k₁ i₀ + ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀) * t ≤ w i₀ := by
      dsimp [w]
      have hle_diff : ξ₀ i₀ * y k₁ i₀ ≤ ξ₀ i₀ * y k₀ i₀ :=
        mul_le_mul_of_nonneg_left (hy_le i₀) (hξ₀ i₀).le
      linarith [show ξ₀ i₀ * ((1 + t) * y k₀ i₀ - t * y k₁ i₀) =
        ξ₀ i₀ * y k₀ i₀ + ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀) * t by ring]
    have hterm_other : ∀ i : Fin n, ξ₀ i * y k₁ i ≤ w i := fun i ↦ by
      dsimp [w]
      have h1 : 0 ≤ t * (y k₀ i - y k₁ i) := mul_nonneg ht (sub_nonneg.mpr (hy_le i))
      have h2 : y k₁ i ≤ (1 + t) * y k₀ i - t * y k₁ i := by linarith [hy_le i]
      exact mul_le_mul_of_nonneg_left h2 (hξ₀ i).le
    have hsum_w : (∑ i : Fin n, ξ₀ i * y k₁ i) + ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀) * t ≤
        ∑ i : Fin n, w i := by
      have hsub : (∑ i : Fin n, (ξ₀ i * y k₁ i +
          if i = i₀ then ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀) * t else 0)) ≤ ∑ i : Fin n, w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [hterm_i0]
        · simp [hi, hterm_other i]
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsub
    refine ⟨rapAdversarialDualObjVal l1 l2 π 0, ⟨l1, l2, π, μ, 0, hfeas, rfl⟩, ?_⟩
    rw [hobj_val]
    linarith
  refine ⟨⟨_, (hray 0 le_rfl).choose_spec.1⟩, ?_⟩
  rintro ⟨B, hB⟩
  have hpos : 0 < (ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2 :=
    div_pos (mul_pos (hξ₀ i₀) (sub_pos.mpr hlt)) two_pos
  let C : ℝ := -(∑ i : Fin n, ξ₀ i * y k₁ i) / 2
  let t : ℝ := max 0 ((C - B + 1) / ((ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2))
  have ht0 : 0 ≤ t := le_max_left _ _
  rcases hray t ht0 with ⟨val, hval_mem, hval_le⟩
  have hval_ge : B ≤ val := hB hval_mem
  have hmul : ((ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2) * t ≥ C - B + 1 := by
    have ht1 : (C - B + 1) / ((ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2) ≤ t := le_max_right _ _
    have := mul_le_mul_of_nonneg_left ht1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  linarith [show val ≤ C - ((ξ₀ i₀ * (y k₀ i₀ - y k₁ i₀)) / 2) * t from hval_le]

/-- **Errata 4b Unconditional Concrete Counterexample** (`n = 1, L = 1, M = 1, K = 2`,
`ξ₀ = ![2]`, `y = ![![1], ![0]]`): both recourse vectors are genuine bipartite assignments in
`rapAssignmentSet`, the un-repaired dual from `main.tex` lines 1311–1316 is nonempty and unbounded
below (`-∞`), while the repaired dual (`0 ≤ μ`) matches `rapKAdaptInnerVal` and is finite
(`≥ -3`). -/
theorem errata4b_rapKAdapt_concrete_dual_unbounded :
    let links : Fin 1 → Fin 1 × Fin 1 := fun _ ↦ (0, 0)
    let a : Fin 1 → ℝ := ![1]
    let bCap : Fin 1 → ℝ := ![1]
    let ξ₀ : Fin 1 → ℝ := ![2]
    let y : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
    (∀ k : Fin 2, y k ∈ rapAssignmentSet links a bCap) ∧
      ((rapKAdaptUnrestrictedMuDualObjSet ξ₀ y).Nonempty ∧
        ¬ BddBelow (rapKAdaptUnrestrictedMuDualObjSet ξ₀ y)) ∧
      (rapKAdaptDualOptVal ξ₀ y = rapKAdaptInnerVal ξ₀ y ∧ -3 ≤ rapKAdaptInnerVal ξ₀ y) := by
  dsimp only
  let links : Fin 1 → Fin 1 × Fin 1 := fun _ ↦ (0, 0)
  let a : Fin 1 → ℝ := ![1]
  let bCap : Fin 1 → ℝ := ![1]
  let ξ₀ : Fin 1 → ℝ := ![2]
  let y : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
  have hξ₀ : ∀ i : Fin 1, 0 < ξ₀ i := fun i ↦ by fin_cases i; norm_num [ξ₀]
  have hy_ass : ∀ k : Fin 2, y k ∈ rapAssignmentSet links a bCap := by
    intro k; rw [mem_rapAssignmentSet_iff]; fin_cases k
    · refine ⟨fun i ↦ by fin_cases i; simp [y, isBinary_iff], fun m ↦ ?_, fun ℓ ↦ ?_⟩
      · fin_cases m; simp [links, a, bCap, y]
      · fin_cases ℓ; simp [links, y]
    · refine ⟨fun i ↦ by fin_cases i; simp [y, isBinary_iff], fun m ↦ ?_, fun ℓ ↦ ?_⟩
      · fin_cases m; simp [links, a, bCap, y]
      · fin_cases ℓ; simp [links, y]
  have hy_bin : ∀ k : Fin 2, IsBinaryVec (y k) := fun k ↦
    (mem_rapAssignmentSet_iff.mp (hy_ass k)).1
  have hunbdd := errata4b_rapKAdapt_dual_unbounded_without_mu_nonneg hξ₀ (k₀ := 0) (k₁ := 1)
    (i₀ := 0) (y := y) (fun i ↦ by fin_cases i; norm_num [y])
    (fun i ↦ by fin_cases i; norm_num [y]) (by norm_num [y])
  have heq_dual : rapKAdaptDualOptVal ξ₀ y = rapKAdaptInnerVal ξ₀ y :=
    (rapKAdaptInnerVal_eq_rapKAdaptDualOptVal (by norm_num) hξ₀ hy_bin).symm
  have hinner_ge : -3 ≤ rapKAdaptInnerVal ξ₀ y := by
    rw [rapKAdaptInnerVal_def]
    have hcont_k : Continuous fun ξ : Fin 1 → ℝ ↦
        sInf ((fun k : Fin 2 ↦ -(ξ ⬝ᵥ y k)) '' Set.univ) := by
      have heq : (fun ξ : Fin 1 → ℝ ↦ sInf ((fun k : Fin 2 ↦ -(ξ ⬝ᵥ y k)) '' Set.univ)) =
          fun ξ ↦ min (-(ξ ⬝ᵥ y 0)) (-(ξ ⬝ᵥ y 1)) := by
        ext ξ
        refine le_antisymm ?_ (le_csInf ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_)
        · rcases min_choice (-(ξ ⬝ᵥ y 0)) (-(ξ ⬝ᵥ y 1)) with h | h <;> rw [h]
          · exact csInf_le ⟨min (-(ξ ⬝ᵥ y 0)) (-(ξ ⬝ᵥ y 1)), by
              rintro _ ⟨k, _, rfl⟩; fin_cases k <;> simp⟩ ⟨0, Set.mem_univ 0, rfl⟩
          · exact csInf_le ⟨min (-(ξ ⬝ᵥ y 0)) (-(ξ ⬝ᵥ y 1)), by
              rintro _ ⟨k, _, rfl⟩; fin_cases k <;> simp⟩ ⟨1, Set.mem_univ 1, rfl⟩
        · rintro _ ⟨k, _, rfl⟩; fin_cases k <;> simp
      rw [heq]
      refine Continuous.min ?_ ?_
      · change Continuous fun ξ : Fin 1 → ℝ ↦ -∑ i : Fin 1, ξ i * y 0 i; fun_prop
      · change Continuous fun ξ : Fin 1 → ℝ ↦ -∑ i : Fin 1, ξ i * y 1 i; fun_prop
    have hbdd_sup : BddAbove ((fun ξ : Fin 1 → ℝ ↦
        sInf ((fun k : Fin 2 ↦ -(ξ ⬝ᵥ y k)) '' Set.univ)) '' rapUncertaintySet ξ₀) :=
      ((isCompact_rapUncertaintySet hξ₀).image hcont_k).bddAbove
    have hinf_nom : -3 ≤ sInf ((fun k : Fin 2 ↦ -(ξ₀ ⬝ᵥ y k)) '' Set.univ) := by
      refine le_csInf ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
      rintro _ ⟨k, _, rfl⟩
      fin_cases k
      · simp [ξ₀, y, dotProduct]; norm_num
      · simp [ξ₀, y, dotProduct]
    exact hinf_nom.trans (le_csSup hbdd_sup ⟨ξ₀, mem_rapUncertaintySet_self hξ₀, rfl⟩)
  exact ⟨hy_ass, hunbdd, heq_dual, hinner_ge⟩

end Errata4b

end Papers.arxiv_2403_19471
