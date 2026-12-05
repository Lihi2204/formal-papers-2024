module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.SmoothSaddle
public import Papers.arxiv_2405_07056.P2Energy
public import Papers.arxiv_2405_07056.MorseIndex

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# First $p$-Laplacian Energy, Node-Weight Critical Point, and Min-Max Saddle Point

Formalizes Section 4.3 (`Main.tex:1244-1430`) of Deidda–Segala–Putti (`arXiv:2405.07056`).

## Main declarations

- `lyapNode`, `lyapNode_eq_energyFunctional`, `lyapNode_zero`: single-variable node energy
  `\mathcal{L}_{1,V}(\nu)` (`Main.tex:1247-1262`).
- `optNodeWeight`, `isPosNodeWeight_optNodeWeight`, `optNodeWeight_mem_validNodeWeights`,
  `firstP2Eigenpair_optNodeWeight`, `lyapNode_le_and_lt_of_ne`, `lyapNode_critical_iff`,
  `thm_1st_pp_characterization_as_crtcl_point`:
  Theorem `\label{Thm_1st_pp_characterization_as_crtcl_point}` (`Main.tex:1284-1304`).

## Formalization Notes

At `Main.tex:1299` in Theorem `\label{Thm_1st_pp_characterization_as_crtcl_point}`, the optimal
value prints `\lambda_{[p,p],1}^{2/p}` instead of `\lambda_{[p,p],1}^{-2/p}` (formalized and
disproved in `SaddleErrata.lean` on `K_2` with `p = 3`, `ω = 2`).
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology

/-! ### 1. Single-Variable Node Energy Functional `\mathcal{L}_{1,V}` (`Main.tex:1247-1262`) -/

section NodeEnergyFunctional
variable {V : Type*}

/-- Single-variable node energy functional `\mathcal{L}_{1,V}(ν)` (`Main.tex:1247-1262`), extended
by `lyapNode ... 0 = 0` at `ν = 0` (`Main.tex:1262`). -/
noncomputable def lyapNode [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) : ℝ := by
  classical exact if ν = 0 then 0 else
    ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) - nodeMass B p ν

lemma lyapNode_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) :
    lyapNode G B ω p ν = by
      classical exact if ν = 0 then 0 else
        ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) - nodeMass B p ν := by
  rfl

@[simp] lemma lyapNode_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) : lyapNode G B ω p 0 = 0 := by
  classical simp [lyapNode_def]

lemma lyapNode_eq_of_ne_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ) {ν : InternalNode B → ℝ} (hν_ne : ν ≠ 0) :
    lyapNode G B ω p ν =
      ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p ν) ^ (-1 / (p - 1)) - nodeMass B p ν := by
  classical simp [lyapNode_def, hν_ne]

lemma nodeMass_of_isNonnegNodeWeight [Fintype V] (B : Set V) [Fintype (InternalNode B)] (p : ℝ)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) :
    nodeMass B p ν = ((p - 2) / p) * ∑ u : InternalNode B, (ν u) ^ (p / (p - 2)) := by
  rw [nodeMass_eq_sum]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [abs_of_nonneg ((isNonnegNodeWeight_iff B ν).mp hν u)]

lemma nodeMass_zero [Fintype V] (B : Set V) {p : ℝ} (hp : 2 < p) :
    nodeMass B p 0 = 0 := by
  have hp_ne : p / (p - 2) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  classical simp [nodeMass_def, Real.zero_rpow hp_ne]

/-- Identity `\mathcal{L}_{1,V}(ν) = \mathcal{L}_{1,E}(μ̄_ν) - M_{V,p}(ν) = ℰ_{p,1}(μ̄_ν, ν)`
for `ν ∈ validNodeWeights B` (`Main.tex:1255-1260`). -/
theorem lyapNode_eq_energyFunctional [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) (hbd : HasBoundaryEdge G B) {p : ℝ} (hp : 2 < p)
    {ν : InternalNode B → ℝ} (hν : ν ∈ validNodeWeights B) :
    lyapNode G B ω p ν = lyapEdge G B ω p ν (optP2EdgeMeasure G B ω p ν) - nodeMass B p ν ∧
    lyapNode G B ω p ν =
      energyFunctional G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν := by
  have hν' : IsNonnegNodeWeight B ν ∧ ν ≠ 0 := (validNodeWeights_iff B ν).mp hν
  rw [lyapNode_eq_of_ne_zero G B ω p hν'.2,
    ← lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp]
  exact ⟨rfl, by simp [lyapEdge_def, energyFunctional_def]⟩

end NodeEnergyFunctional

/-! ### 2. Optimal Node Weight & Theorem `\label{Thm_1st_pp_characterization_as_crtcl_point}` -/

section OptimalNodeWeightAndCriticalPoint
variable {V : Type*}

private lemma weighted_geom_eq_arith_iff {w₁ w₂ a b : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw : w₁ + w₂ = 1) (ha : 0 < a) (hb : 0 < b) :
    a ^ w₁ * b ^ w₂ = w₁ * a + w₂ * b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h; rw [← Real.rpow_add ha, hw, Real.rpow_one, ← add_mul, hw, one_mul]⟩
  by_contra hne
  have hconc := strictConcaveOn_log_Ioi.2 ha hb hne hw₁ hw₂ hw
  simp only [smul_eq_mul] at hconc
  have hlog : Real.log (w₁ * a + w₂ * b) = Real.log (a ^ w₁ * b ^ w₂) := congrArg Real.log heq.symm
  rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb] at hlog
  linarith

/-- Candidate optimal node weight
`ν*(u) = λ_{[p,p],1}^{-(2(p-2))/p^2} |f_{[p,p],1}(u)|^{p-2}` (`Main.tex:1389-1394`, normalized by
`‖f_{[p,p],1}‖_p = 1`). -/
noncomputable def optNodeWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) : InternalNode B → ℝ :=
  fun u ↦ (firstPLaplacianEigenvalue G B ω p) ^ (-(2 * (p - 2)) / p ^ 2) *
    |firstPLaplacianEigenfunction G B ω p u| ^ (p - 2)

lemma optNodeWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) :
    optNodeWeight G B ω p = fun u ↦ (firstPLaplacianEigenvalue G B ω p) ^ (-(2 * (p - 2)) / p ^ 2) *
      |firstPLaplacianEigenfunction G B ω p u| ^ (p - 2) := by rfl

@[simp, grind =] lemma optNodeWeight_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (u : InternalNode B) :
    optNodeWeight G B ω p u = (firstPLaplacianEigenvalue G B ω p) ^ (-(2 * (p - 2)) / p ^ 2) *
      |firstPLaplacianEigenfunction G B ω p u| ^ (p - 2) := by rfl

section Theorem1stPP
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
  {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
  (hconn : IsDirichletConnected G B) (hbd : HasBoundaryEdge G B) {p : ℝ} (hp : 2 < p)
include hω hconn hbd hp

/-- Strict interior positivity `optNodeWeight G B ω p ∈ Int(ℳ⁺(V \ B))` (`Main.tex:1289`). -/
theorem isPosNodeWeight_optNodeWeight : IsPosNodeWeight B (optNodeWeight G B ω p) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨heig₁, hpos₁, _, _, _⟩ := firstPLaplacianEigenpair_spec G B hω hconn hp1
  have hlam₁ : 0 < firstPLaplacianEigenvalue G B ω p :=
    first_pLaplacianEigenvalue_pos hω hconn hbd hp1 heig₁
  exact (isPosNodeWeight_iff B _).mpr fun u ↦
    mul_pos (Real.rpow_pos_of_pos hlam₁ _) (Real.rpow_pos_of_pos (abs_pos.mpr (hpos₁ u).ne') _)

theorem optNodeWeight_mem_validNodeWeights : optNodeWeight G B ω p ∈ validNodeWeights B := by
  have hpos := isPosNodeWeight_optNodeWeight G B hω hconn hbd hp
  obtain ⟨u₀⟩ := hconn.nonempty
  exact (validNodeWeights_iff B _).mpr
    ⟨hpos.isNonnegNodeWeight, fun h0 ↦ ((isPosNodeWeight_iff B _).mp hpos u₀).ne' (congrFun h0 u₀)⟩

variable [Fintype (InternalNode B)]

/-- Exact relation between the first `[p,2]`-eigenpair at `optNodeWeight` and the first
`[p,p]`-eigenpair (`Main.tex:1293-1295`): `λ_{[p,2,ν*],1}^{p / (2(p-1))} = λ_{[p,p],1}`,
`f_{[p,2,ν*],1} = λ_{[p,p],1}^{(p-2)/p^2} • f_{[p,p],1}`, and
`ℒ_{1,V}(ν*) = λ_{[p,p],1}^{-2/p}`. -/
theorem firstP2Eigenpair_optNodeWeight :
    (firstP2Eigenvalue G B ω p (optNodeWeight G B ω p)) ^ (p / (2 * (p - 1))) =
      firstPLaplacianEigenvalue G B ω p ∧
    firstP2Eigenfunction G B ω p (optNodeWeight G B ω p) =
      ((firstPLaplacianEigenvalue G B ω p) ^ ((p - 2) / p ^ 2)) •
        firstPLaplacianEigenfunction G B ω p ∧
    lyapNode G B ω p (optNodeWeight G B ω p) = (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp_sub1 : 0 < p - 1 := by linarith
  obtain ⟨heig₁, hpos₁, hnorm₁, _, _⟩ := firstPLaplacianEigenpair_spec G B hω hconn hp1
  have hlam₁_pos : 0 < firstPLaplacianEigenvalue G B ω p :=
    first_pLaplacianEigenvalue_pos hω hconn hbd hp1 heig₁
  set lam₁ := firstPLaplacianEigenvalue G B ω p
  set f₁ := firstPLaplacianEigenfunction G B ω p
  let ν_star := optNodeWeight G B ω p
  let c : ℝ := lam₁ ^ ((p - 2) / p ^ 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam₁_pos _
  let f₂ : InternalNode B → ℝ := c • f₁
  have hf₂_pos : ∀ u, 0 < f₂ u := fun u ↦ mul_pos hc_pos (hpos₁ u)
  have hS_f1 : weightedNodeNormSq B ν_star f₁ = lam₁ ^ (-(2 * (p - 2)) / p ^ 2) := by
    rw [weightedNodeNormSq_eq_sum]
    have hterm : ∀ u : InternalNode B, ν_star u * (f₁ u) ^ 2 =
        lam₁ ^ (-(2 * (p - 2)) / p ^ 2) * |f₁ u| ^ p := fun u ↦ by
      dsimp only [ν_star]; rw [optNodeWeight_apply, mul_assoc]; congr 1
      have hfu := abs_pos.mpr (hpos₁ u).ne'
      rw [← sq_abs (f₁ u), ← Real.rpow_two |f₁ u|, ← Real.rpow_add hfu, show p - 2 + 2 = p by ring]
    simp_rw [hterm, ← Finset.mul_sum, ← nodeLpNormPow_eq_sum, hnorm₁, mul_one]
  have hS_f2 : weightedNodeNormSq B ν_star f₂ = 1 := by
    rw [weightedNodeNormSq_smul, hS_f1]; dsimp [c]
    rw [← Real.rpow_two, ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_add hlam₁_pos]
    norm_num [show (p - 2) / p ^ 2 * 2 + -(2 * (p - 2)) / p ^ 2 = 0 by ring]
  let mu₂ : ℝ := lam₁ ^ (2 * (p - 1) / p)
  have hmu₂_pos : 0 < mu₂ := Real.rpow_pos_of_pos hlam₁_pos _
  have hf₂_eig : IsP2LaplacianEigenpair G B ω p ν_star mu₂ f₂ := by
    refine (isP2LaplacianEigenpair_iff G B ω p ν_star mu₂ f₂).mpr ⟨hS_f2 ▸ zero_lt_one, fun u ↦ ?_⟩
    rw [hS_f2, Real.one_rpow, mul_one, pLaplacian_smul, heig₁.eq u]
    rw [WeightedGraph.signedPow_of_nonneg (sub_pos.mpr hp1) (hpos₁ u).le,
      WeightedGraph.signedPow_of_nonneg (sub_pos.mpr hp1) hc_pos.le]
    have hexp : mu₂ * lam₁ ^ (-(2 * (p - 2)) / p ^ 2) * c = c ^ (p - 1) * lam₁ := by
      dsimp only [mu₂, c]
      rw [← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_add hlam₁_pos, ← Real.rpow_add hlam₁_pos,
        ← Real.rpow_add_one hlam₁_pos.ne']
      congr 1; field_simp [hp0.ne']; ring
    have hfu_eq : f₁ u ^ (p - 1) = |f₁ u| ^ (p - 2) * f₁ u := by
      rw [abs_of_pos (hpos₁ u), ← Real.rpow_add_one (hpos₁ u).ne']; congr 1; ring
    change c ^ (p - 1) * (lam₁ * f₁ u ^ (p - 1)) = mu₂ * ν_star u * (c * f₁ u)
    dsimp only [ν_star]; rw [optNodeWeight_apply, show firstPLaplacianEigenvalue G B ω p = lam₁
      from rfl, show firstPLaplacianEigenfunction G B ω p = f₁ from rfl, hfu_eq]
    rw [show c ^ (p - 1) * (lam₁ * (|f₁ u| ^ (p - 2) * f₁ u)) =
        (|f₁ u| ^ (p - 2) * f₁ u) * (c ^ (p - 1) * lam₁) by ring,
      ← hexp]; ring
  have hν_mem :=
    (validNodeWeights_iff B _).mp (optNodeWeight_mem_validNodeWeights G B hω hconn hbd hp)
  have huniq := firstP2Eigenfunction_unique_of_pos_norm G B hω hconn hp.le hν_mem.1 hν_mem.2
    hf₂_eig hf₂_pos hS_f2
  have hlam2_eq : firstP2Eigenvalue G B ω p ν_star = mu₂ := huniq.1.symm
  have hf2_eq : firstP2Eigenfunction G B ω p ν_star = f₂ := huniq.2.symm
  have hlam_pow : (firstP2Eigenvalue G B ω p ν_star) ^ (p / (2 * (p - 1))) = lam₁ := by
    rw [hlam2_eq]; dsimp [mu₂]; rw [← Real.rpow_mul hlam₁_pos.le,
      show 2 * (p - 1) / p * (p / (2 * (p - 1))) = 1 by field_simp [hp0.ne', hp_sub1.ne'],
      Real.rpow_one]
  have hmass : nodeMass B p ν_star = ((p - 2) / p) * lam₁ ^ (-2 / p) := by
    rw [nodeMass_of_isNonnegNodeWeight B p hν_mem.1]
    have hterm : ∀ u : InternalNode B, (optNodeWeight G B ω p u) ^ (p / (p - 2)) =
        lam₁ ^ (-2 / p) * |f₁ u| ^ p := fun u ↦ by
      rw [optNodeWeight_apply, show firstPLaplacianEigenvalue G B ω p = lam₁ from rfl,
        show firstPLaplacianEigenfunction G B ω p = f₁ from rfl,
        Real.mul_rpow (Real.rpow_nonneg hlam₁_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_mul (abs_nonneg _),
        show -(2 * (p - 2)) / p ^ 2 * (p / (p - 2)) = -2 / p by field_simp [hp0.ne', hp2.ne'],
        show (p - 2) * (p / (p - 2)) = p by field_simp [hp2.ne']]
    change ((p - 2) / p) * ∑ u : InternalNode B, (optNodeWeight G B ω p u) ^ (p / (p - 2)) = _
    simp_rw [hterm]; rw [← Finset.mul_sum, ← nodeLpNormPow_eq_sum, hnorm₁, mul_one]
  have hlyap : lyapNode G B ω p ν_star = lam₁ ^ (-2 / p) := by
    rw [lyapNode_eq_of_ne_zero G B ω p hν_mem.2, hlam2_eq, hmass]
    have hmu_pow : mu₂ ^ (-1 / (p - 1)) = lam₁ ^ (-2 / p) := by
      dsimp [mu₂]; rw [← Real.rpow_mul hlam₁_pos.le]
      congr 1; field_simp [hp0.ne', hp_sub1.ne']
    rw [hmu_pow]; field_simp [hp0.ne']; ring
  exact ⟨hlam_pow, hf2_eq, hlyap⟩

/-- Global inequality and strict uniqueness for `\mathcal{L}_{1,V}` over all `ν ∈ ℳ⁺(V \ B)`
(`Main.tex:1286-1299, 1306-1399`): `lyapNode ν ≤ λ_{[p,p],1}^{-2/p}` with strict inequality
for all `ν ≠ optNodeWeight`. -/
theorem lyapNode_le_and_lt_of_ne {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) :
    lyapNode G B ω p ν ≤ (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) ∧
    (ν ≠ optNodeWeight G B ω p →
      lyapNode G B ω p ν < (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p)) := by
  classical
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have h2pm2 : 0 < 2 * (p - 1) := by linarith
  obtain ⟨heig₁, _, _, hf₁_min, _⟩ := firstPLaplacianEigenpair_spec G B hω hconn hp1
  have hlam₁_pos : 0 < firstPLaplacianEigenvalue G B ω p :=
    first_pLaplacianEigenvalue_pos hω hconn hbd hp1 heig₁
  set lam₁ := firstPLaplacianEigenvalue G B ω p
  have hopt_pos : 0 < lam₁ ^ (-2 / p) := Real.rpow_pos_of_pos hlam₁_pos _
  by_cases hν0 : ν = 0
  · subst hν0; rw [lyapNode_zero]
    exact ⟨hopt_pos.le, fun _ ↦ hopt_pos⟩
  obtain ⟨hf2_eig, hf2_pos, hf2_norm, _, hf2_ray⟩ :=
    firstP2Eigenpair_spec G B hω hconn hp.le hν hν0
  set mu := firstP2Eigenvalue G B ω p ν
  set f := firstP2Eigenfunction G B ω p ν
  have hmu_pos : 0 < mu := firstP2Eigenvalue_pos G B hω hconn hp.le hbd hν hν0
  have hν_nn : ∀ u, 0 ≤ ν u := (isNonnegNodeWeight_iff B ν).mp hν
  have hf_ne : f ≠ 0 := hf2_eig.ne_zero
  have hf_p_pos : 0 < nodeLpNormPow B p f := (nodeLpNormPow_pos_iff hp0).mpr hf_ne
  have hconj : (p / (p - 2)).HolderConjugate (p / 2) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hp2).mpr (by linarith), by
      field_simp [hp0.ne', hp2.ne']; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := ν) (g := fun u : InternalNode B ↦ (f u) ^ 2) hconj
    (fun u _ ↦ hν_nn u) (fun _ _ ↦ sq_nonneg _)
  have hinner_one : (∑ u : InternalNode B, ν u * (f u) ^ 2) = 1 := by
    simpa [weightedNodeNormSq_eq_sum] using hf2_norm
  have hLq : (∑ u : InternalNode B, ((f u) ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) =
      (nodeLpNormPow B p f) ^ (2 / p) := by
    rw [nodeLpNormPow_eq_sum, show 1 / (p / 2) = 2 / p by field_simp [hp0.ne']]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sq_abs (f u), ← Real.rpow_two |f u|, ← Real.rpow_mul (abs_nonneg (f u))]
    congr 1; ring
  set N := ∑ u : InternalNode B, (ν u) ^ (p / (p - 2))
  have hN_pos : 0 < N := by
    obtain ⟨u₀, hu₀⟩ : ∃ u, ν u ≠ 0 := by
      by_contra! hall; exact hν0 (funext hall)
    exact Finset.sum_pos' (fun u _ ↦ Real.rpow_nonneg (hν_nn u) _)
      ⟨u₀, Finset.mem_univ u₀,
        Real.rpow_pos_of_pos (lt_of_le_of_ne (hν_nn u₀) (Ne.symm hu₀)) _⟩
  rw [hinner_one, show 1 / (p / (p - 2)) = (p - 2) / p by field_simp [hp0.ne', hp2.ne'], hLq]
    at hhold
  have hlam_ge : lam₁ ≤ gradLpNormPow G B ω p f / nodeLpNormPow B p f := by
    simpa [pRayleigh_def] using hf₁_min f hf_ne
  rw [show gradLpNormPow G B ω p f = mu by
    simpa [p2Rayleigh_def, hf2_norm] using hf2_ray, le_div_iff₀ hf_p_pos] at hlam_ge
  have hfg_le : (nodeLpNormPow B p f) ^ (2 / p) ≤ (mu / lam₁) ^ (2 / p) :=
    Real.rpow_le_rpow hf_p_pos.le ((le_div_iff₀' hlam₁_pos).mpr hlam_ge) (by positivity)
  have hprod_ge : 1 ≤ N ^ ((p - 2) / p) * (mu / lam₁) ^ (2 / p) :=
    hhold.trans (mul_le_mul_of_nonneg_left hfg_le (Real.rpow_nonneg hN_pos.le _))
  let z : ℝ := lam₁ ^ (2 / p) * mu ^ (-1 / (p - 1))
  let y : ℝ := lam₁ ^ (2 / p) * N
  have hz_pos : 0 < z := mul_pos (Real.rpow_pos_of_pos hlam₁_pos _) (Real.rpow_pos_of_pos hmu_pos _)
  have hy_pos : 0 < y := mul_pos (Real.rpow_pos_of_pos hlam₁_pos _) hN_pos
  let w₁ : ℝ := p / (2 * (p - 1))
  let w₂ : ℝ := (p - 2) / (2 * (p - 1))
  have hw₁_pos : 0 < w₁ := div_pos hp0 h2pm2
  have hw₂_pos : 0 < w₂ := div_pos hp2 h2pm2
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [h2pm2.ne']; ring
  have hz_le_y : z ≤ y ^ w₂ := by
    have hpow := Real.rpow_le_rpow zero_le_one hprod_ge hw₁_pos.le
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (by positivity),
      ← Real.rpow_mul hN_pos.le, Real.div_rpow hmu_pos.le hlam₁_pos.le,
      Real.div_rpow (Real.rpow_nonneg hmu_pos.le _) (Real.rpow_nonneg hlam₁_pos.le _),
      ← Real.rpow_mul hmu_pos.le, ← Real.rpow_mul hlam₁_pos.le,
      show (p - 2) / p * w₁ = w₂ by dsimp [w₁, w₂]; field_simp [hp0.ne', h2pm2.ne'],
      show (2 / p) * w₁ = 1 / (p - 1) by dsimp [w₁]; field_simp [hp0.ne', hpm1.ne', h2pm2.ne'],
      mul_div_assoc', one_le_div (Real.rpow_pos_of_pos hlam₁_pos _)] at hpow
    have hdiv : lam₁ ^ (1 / (p - 1)) / mu ^ (1 / (p - 1)) ≤ N ^ w₂ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hmu_pos _)).mpr hpow
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_pos_of_pos hlam₁_pos ((2 / p) * w₂)).le
    have hlhs : lam₁ ^ ((2 / p) * w₂) * (lam₁ ^ (1 / (p - 1)) / mu ^ (1 / (p - 1))) = z := by
      dsimp [z]
      rw [mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg hmu_pos.le,
        ← Real.rpow_add hlam₁_pos]
      have he1 : 2 / p * w₂ + 1 / (p - 1) = 2 / p := by
        dsimp [w₂]; field_simp [hp0.ne', hpm1.ne', h2pm2.ne']; ring
      have he2 : -(1 / (p - 1)) = -1 / (p - 1) := by ring
      rw [he1, he2]
    have hrhs : lam₁ ^ ((2 / p) * w₂) * N ^ w₂ = y ^ w₂ := by
      dsimp [y]; rw [Real.mul_rpow (Real.rpow_nonneg hlam₁_pos.le _) hN_pos.le,
        ← Real.rpow_mul hlam₁_pos.le]
    linarith [hlhs, hrhs]
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le zero_le_one hy_pos.le
    hw_sum
  rw [Real.one_rpow, one_mul, mul_one] at hamgm
  have hzy_le : z ≤ w₁ + w₂ * y := hz_le_y.trans hamgm
  have hscaled_le : ((2 * p - 2) / p) * z - ((p - 2) / p) * y ≤ 1 := by
    have hmul :=
      mul_le_mul_of_nonneg_left hzy_le (div_nonneg (show 0 ≤ 2 * p - 2 by linarith) hp0.le)
    rw [show (2 * p - 2) / p * (w₁ + w₂ * y) = 1 + ((p - 2) / p) * y by
      dsimp [w₁, w₂]; field_simp [hp0.ne', h2pm2.ne']] at hmul
    linarith
  have hlyap_eq :
      lyapNode G B ω p ν = lam₁ ^ (-2 / p) * (((2 * p - 2) / p) * z - ((p - 2) / p) * y) := by
    rw [lyapNode_eq_of_ne_zero G B ω p hν0, nodeMass_of_isNonnegNodeWeight B p hν]
    change ((2 * p - 2) / p) * mu ^ (-1 / (p - 1)) - ((p - 2) / p) * N = _
    dsimp [z, y]
    have hlam_inv : lam₁ ^ (-2 / p) * lam₁ ^ (2 / p) = 1 := by
      rw [← Real.rpow_add hlam₁_pos, show -2 / p + 2 / p = 0 by ring, Real.rpow_zero]
    rw [mul_sub, mul_left_comm (lam₁ ^ (-2 / p)) ((2 * p - 2) / p),
      mul_left_comm (lam₁ ^ (-2 / p)) ((p - 2) / p), ← mul_assoc (lam₁ ^ (-2 / p)) (lam₁ ^ (2 / p)),
      ← mul_assoc (lam₁ ^ (-2 / p)) (lam₁ ^ (2 / p)), hlam_inv, one_mul, one_mul]
  have hmain_le : lyapNode G B ω p ν ≤ lam₁ ^ (-2 / p) := by
    rw [hlyap_eq]; simpa using mul_le_mul_of_nonneg_left hscaled_le hopt_pos.le
  refine ⟨hmain_le, fun hν_ne ↦ lt_of_le_of_ne hmain_le fun heq ↦ hν_ne ?_⟩
  rw [hlyap_eq, eq_comm] at heq
  have hscaled_eq : ((2 * p - 2) / p) * z - ((p - 2) / p) * y = 1 :=
    mul_left_cancel₀ hopt_pos.ne' (by simpa [mul_one] using heq.symm)
  have hzy_eq : z = w₁ + w₂ * y := by
    dsimp [w₁, w₂]
    have h1 : ((2 * p - 2) / p)⁻¹ * (((2 * p - 2) / p) * z - ((p - 2) / p) * y) =
        ((2 * p - 2) / p)⁻¹ * 1 := congrArg (((2 * p - 2) / p)⁻¹ * ·) hscaled_eq
    have hpos2 : (2 * p - 2) / p ≠ 0 := div_ne_zero (by linarith) hp0.ne'
    field_simp [hp0.ne', h2pm2.ne'] at h1 ⊢; linarith
  have hyw_eq : (1 : ℝ) ^ w₁ * y ^ w₂ = w₁ * 1 + w₂ * y := by
    rw [Real.one_rpow, one_mul, mul_one]; exact le_antisymm hamgm (hzy_eq ▸ hz_le_y)
  have hy_one : y = 1 := ((weighted_geom_eq_arith_iff hw₁_pos hw₂_pos hw_sum zero_lt_one
    hy_pos).mp hyw_eq).symm
  have hz_one : z = 1 := by rw [hzy_eq, hy_one, mul_one, hw_sum]
  have hN_eq : N = lam₁ ^ (-2 / p) := by
    have h1 := congrArg (lam₁ ^ (-2 / p) * ·) hy_one
    dsimp [y] at h1
    rw [← mul_assoc, ← Real.rpow_add hlam₁_pos, show -2 / p + 2 / p = 0 by ring, Real.rpow_zero,
      one_mul, mul_one] at h1
    exact h1
  have hmu_eq : mu = lam₁ ^ (2 * (p - 1) / p) := by
    have h1 := congrArg (· ^ (-(p - 1))) hz_one
    dsimp [z] at h1
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hlam₁_pos.le _)
        (Real.rpow_nonneg hmu_pos.le _),
      ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_mul hmu_pos.le,
      show (-1 / (p - 1)) * -(p - 1) = 1 by field_simp [hpm1.ne'], Real.rpow_one,
      show (2 / p) * -(p - 1) = -(2 * (p - 1) / p) by ring] at h1
    have h2 := congrArg (lam₁ ^ (2 * (p - 1) / p) * ·) h1
    rw [← mul_assoc, ← Real.rpow_add hlam₁_pos, add_neg_cancel, Real.rpow_zero, one_mul, mul_one]
      at h2
    exact h2
  have hfg_eq : (nodeLpNormPow B p f) ^ (2 / p) = (mu / lam₁) ^ (2 / p) := by
    refine le_antisymm hfg_le ?_
    by_contra hlt; push Not at hlt
    have hmul_lt := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hN_pos ((p - 2) / p))
    have hprod_lt : 1 < 1 := by
      have h1 := hhold.trans_lt hmul_lt
      have hr : N ^ ((p - 2) / p) * (mu / lam₁) ^ (2 / p) = 1 := by
        rw [hN_eq, hmu_eq, ← Real.rpow_sub_one hlam₁_pos.ne',
          ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_mul hlam₁_pos.le,
          ← Real.rpow_add hlam₁_pos,
          show (-2 / p) * ((p - 2) / p) + (2 * (p - 1) / p - 1) * (2 / p) = 0 by
            field_simp [hp0.ne']; ring,
          Real.rpow_zero]
      linarith
    exact lt_irrefl 1 hprod_lt
  have hf_p_eq : nodeLpNormPow B p f = mu / lam₁ :=
    (Real.rpow_left_inj hf_p_pos.le (div_pos hmu_pos hlam₁_pos).le (div_pos two_pos hp0).ne').mp
      hfg_eq
  have hf_ray_p : pRayleigh G B ω p f = lam₁ := by
    rw [pRayleigh_def, show gradLpNormPow G B ω p f = mu by
      simpa [p2Rayleigh_def, hf2_norm] using hf2_ray, hf_p_eq]
    field_simp [hlam₁_pos.ne']
  let g : InternalNode B → ℝ := (nodeLpNormPow B p f) ^ (-(1 / p)) • f
  have hg_pos : ∀ u, 0 < g u := fun u ↦ mul_pos (Real.rpow_pos_of_pos hf_p_pos _) (hf2_pos u)
  have hg_norm : nodeLpNormPow B p g = 1 := by
    dsimp [g]; rw [nodeLpNormPow_smul, abs_of_pos (Real.rpow_pos_of_pos hf_p_pos _),
      ← Real.rpow_mul hf_p_pos.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hf_p_pos.ne']
  have hg_ray : pRayleigh G B ω p g = lam₁ := by
    simpa [g, pRayleigh_smul G B ω p (Real.rpow_pos_of_pos hf_p_pos _).ne' f] using hf_ray_p
  have hlocal_min : IsLocalMin (pRayleigh G B ω p) g :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds fun h0 ↦ by
      rw [h0, nodeLpNormPow_zero B hp0.ne'] at hg_norm; norm_num at hg_norm) fun h hh ↦
      hg_ray ▸ hf₁_min h hh
  have hg_fd0 := (hlocal_min.hasFDerivAt_eq_zero (hasFDerivAt_pRayleigh G B hω.symm hp1
    (fun h0 ↦ (hg_pos (hconn.nonempty.some)).ne' (congrFun h0 _)))) ▸
    hasFDerivAt_pRayleigh G B hω.symm hp1
      (fun h0 ↦ (hg_pos (hconn.nonempty.some)).ne' (congrFun h0 _))
  have hg_eig : IsPLaplacianEigenpair G B ω p lam₁ g := by
    rw [← hg_ray]
    exact (pRayleigh_critical_iff_isPLaplacianEigenpair G B hω.symm hp1
      (fun h0 ↦ (hg_pos (hconn.nonempty.some)).ne' (congrFun h0 _))).mp hg_fd0
  have hg_eq_f1 : g = firstPLaplacianEigenfunction G B ω p :=
    (firstPLaplacianEigenfunction_unique_of_pos_norm G B hω hconn hp1 hg_eig hg_pos hg_norm).2
  have hf_eq : f = ((lam₁ ^ ((p - 2) / p ^ 2))) • firstPLaplacianEigenfunction G B ω p := by
    have hpow_g : (nodeLpNormPow B p f) ^ (1 / p) • g = f := by
      dsimp [g]; rw [smul_smul, ← Real.rpow_add hf_p_pos, add_neg_cancel, Real.rpow_zero, one_smul]
    rw [← hpow_g, hg_eq_f1, hf_p_eq, hmu_eq, ← Real.rpow_sub_one hlam₁_pos.ne',
      ← Real.rpow_mul hlam₁_pos.le]
    congr 2; field_simp [hp0.ne']; ring
  let w (u : InternalNode B) : ℝ := |f u| ^ p / nodeLpNormPow B p f
  let X (u : InternalNode B) : ℝ := ν u / |f u| ^ (p - 2)
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hf_p_pos.le
  have hw_pos : ∀ u, 0 < w u := fun u ↦
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hf2_pos u).ne') _) hf_p_pos
  have hw_one : ∑ u : InternalNode B, w u = 1 := by
    dsimp [w]; rw [← Finset.sum_div, ← nodeLpNormPow_eq_sum, div_self hf_p_pos.ne']
  have hX_nn : ∀ u, 0 ≤ X u := fun u ↦ div_nonneg (hν_nn u) (Real.rpow_nonneg (abs_nonneg _) _)
  have hX_avg : ∑ u : InternalNode B, w u * X u = (nodeLpNormPow B p f)⁻¹ := by
    have hterm : ∀ u, w u * X u = (ν u * (f u) ^ 2) / nodeLpNormPow B p f := fun u ↦ by
      dsimp [w, X]
      have hfu := abs_pos.mpr (hf2_pos u).ne'
      have hp2_ne : |f u| ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hfu _).ne'
      have hpow : |f u| ^ p = |f u| ^ (p - 2) * (f u) ^ 2 := by
        rw [← sq_abs (f u), ← Real.rpow_two |f u|, ← Real.rpow_add hfu, show p - 2 + 2 = p by ring]
      rw [hpow]; field_simp [hf_p_pos.ne', hp2_ne]
    simp_rw [hterm, ← Finset.sum_div, hinner_one, one_div]
  have hXq_avg : ∑ u : InternalNode B, w u * (X u) ^ (p / (p - 2)) = N / nodeLpNormPow B p f := by
    have hterm : ∀ u, w u * (X u) ^ (p / (p - 2)) = (ν u) ^ (p / (p - 2)) / nodeLpNormPow B p f :=
      fun u ↦ by
        dsimp [w, X]
        have hfu := abs_pos.mpr (hf2_pos u).ne'
        rw [Real.div_rpow (hν_nn u) (Real.rpow_nonneg hfu.le _), ← Real.rpow_mul hfu.le,
          show (p - 2) * (p / (p - 2)) = p by field_simp [hp2.ne']]
        field_simp [hf_p_pos.ne', (Real.rpow_pos_of_pos hfu _).ne']
    simp_rw [hterm]; rw [← Finset.sum_div]
  let q : ℝ := p / (p - 2)
  have hq : 1 < q := (one_lt_div hp2).mpr (by linarith)
  have hXq_eq : (∑ u : InternalNode B, w u * X u) ^ q = ∑ u : InternalNode B, w u * (X u) ^ q := by
    rw [hX_avg, hXq_avg, Real.inv_rpow hf_p_pos.le, ← Real.rpow_neg hf_p_pos.le]
    have hnorm_val : nodeLpNormPow B p f = lam₁ ^ ((p - 2) / p) := by
      rw [hf_p_eq, hmu_eq, ← Real.rpow_sub_one hlam₁_pos.ne']
      congr 1; field_simp [hp0.ne']; ring
    rw [hnorm_val, hN_eq, ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_sub hlam₁_pos]
    congr 1; dsimp [q]; field_simp [hp0.ne', hp2.ne']; ring
  let c₀ : ℝ := (nodeLpNormPow B p f)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hf_p_pos
  have hX_const : ∀ u : InternalNode B, X u = c₀ := by
    have hc_pow : c₀ ^ q = c₀ ^ (q - 1) * c₀ := by
      rw [← Real.rpow_add_one hc₀_pos.ne', sub_add_cancel]
    have hsub_grad : ∀ x : ℝ, 0 ≤ x → c₀ ^ q + q * c₀ ^ (q - 1) * (x - c₀) ≤ x ^ q := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [Real.zero_rpow (by linarith : q ≠ 0)]
        have hpos1 : 0 < (q - 1) * c₀ ^ (q - 1) * c₀ :=
          mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hc₀_pos _)) hc₀_pos
        linarith [hc_pow]
      · have hw1 : 0 < 1 / q := div_pos zero_lt_one (by linarith)
        have hw2 : 0 < 1 - 1 / q := sub_pos.mpr (div_lt_one (by linarith) |>.mpr hq)
        have hw12 : 1 / q + (1 - 1 / q) = 1 := by ring
        have hq_pos : 0 < q := by linarith
        set t : ℝ := x / c₀
        have ht_pos : 0 < t := div_pos hx_pos hc₀_pos
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
          (Real.rpow_nonneg ht_pos.le q) zero_le_one hw12
        rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
          Real.one_rpow, mul_one, mul_one] at hgm
        have hmul := mul_le_mul_of_nonneg_left hgm hq_pos.le
        rw [mul_add, ← mul_assoc, mul_one_div_cancel hq_pos.ne', one_mul,
          show q * (1 - 1 / q) = q - 1 by field_simp [hq_pos.ne']] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left (show 1 + q * (t - 1) ≤ t ^ q by linarith)
          (Real.rpow_pos_of_pos hc₀_pos q).le
        have hid1 : c₀ ^ q * (1 + q * (x / c₀ - 1)) = c₀ ^ q + q * c₀ ^ (q - 1) * (x - c₀) := by
          rw [hc_pow]; field_simp [hc₀_pos.ne']
        have hid2 : c₀ ^ q * (x / c₀) ^ q = x ^ q := by
          rw [Real.div_rpow hx_pos.le hc₀_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc₀_pos q).ne']
        linarith
    have hstrict_gap : ∀ x : ℝ, 0 ≤ x → x ≠ c₀ →
        c₀ ^ q + q * c₀ ^ (q - 1) * (x - c₀) < x ^ q := by
      intro x hx hne
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [Real.zero_rpow (by linarith : q ≠ 0)]
        have hcc : c₀ ^ q = c₀ ^ (q - 1) * c₀ := by
          rw [← Real.rpow_add_one hc₀_pos.ne', sub_add_cancel]
        have hpos1 : 0 < (q - 1) * (c₀ ^ (q - 1) * c₀) :=
          mul_pos (by linarith) (mul_pos (Real.rpow_pos_of_pos hc₀_pos _) hc₀_pos)
        linarith
      · set t : ℝ := x / c₀
        have ht_pos : 0 < t := div_pos hx_pos hc₀_pos
        have ht_ne : t ^ q ≠ 1 := fun h1 ↦ hne <| by
          have := congrArg (· ^ (1 / q)) h1
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one,
            Real.one_rpow] at this
          exact (div_eq_one_iff_eq hc₀_pos.ne').mp this
        have hw1 : 0 < 1 / q := div_pos zero_lt_one (by linarith)
        have hw2 : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one (by linarith)).mpr hq)
        have hw12 : 1 / q + (1 - 1 / q) = 1 := by ring
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
          (Real.rpow_nonneg ht_pos.le q) zero_le_one hw12
        have hgm_lt : (t ^ q) ^ (1 / q) * (1 : ℝ) ^ (1 - 1 / q) <
            (1 / q) * (t ^ q) + (1 - 1 / q) * 1 := by
          refine lt_of_le_of_ne hgm fun heq ↦ ht_ne ?_
          exact (weighted_geom_eq_arith_iff hw1 hw2 hw12 (Real.rpow_pos_of_pos ht_pos q)
            zero_lt_one).mp heq
        rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one,
          Real.one_rpow, mul_one, mul_one] at hgm_lt
        have hmul := mul_lt_mul_of_pos_left hgm_lt (by linarith : 0 < q)
        rw [mul_add, ← mul_assoc, mul_one_div_cancel (by linarith : q ≠ 0), one_mul,
          show q * (1 - 1 / q) = q - 1 by field_simp [(by linarith : q ≠ 0)]] at hmul
        have hmul2 := mul_lt_mul_of_pos_left (show 1 + q * (t - 1) < t ^ q by linarith)
          (Real.rpow_pos_of_pos hc₀_pos q)
        have hid1 : c₀ ^ q * (1 + q * (x / c₀ - 1)) = c₀ ^ q + q * c₀ ^ (q - 1) * (x - c₀) := by
          rw [hc_pow]; field_simp [hc₀_pos.ne']
        have hid2 : c₀ ^ q * (x / c₀) ^ q = x ^ q := by
          rw [Real.div_rpow hx_pos.le hc₀_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc₀_pos q).ne']
        linarith
    intro u; by_contra hne
    have hsum_le : ∑ v : InternalNode B, w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀)) ≤
        ∑ v : InternalNode B, w v * (X v) ^ q :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hsub_grad (X v) (hX_nn v)) (hw_nn v)
    have hlt_u : w u * (c₀ ^ q + q * c₀ ^ (q - 1) * (X u - c₀)) < w u * (X u) ^ q :=
      mul_lt_mul_of_pos_left (hstrict_gap (X u) (hX_nn u) hne) (hw_pos u)
    have hsum_lt : ∑ v : InternalNode B, w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀)) <
        ∑ v : InternalNode B, w v * (X v) ^ q := by
      rw [← Finset.add_sum_erase _ (fun v ↦ w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀)))
          (Finset.mem_univ u),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ w v * (X v) ^ q) (Finset.mem_univ u)]
      exact add_lt_add_of_lt_of_le hlt_u (Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (hsub_grad (X v) (hX_nn v)) (hw_nn v))
    have hsum_lhs : (∑ v : InternalNode B, w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀))) =
        c₀ ^ q := by
      have h1 : (∑ v : InternalNode B, w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀))) =
          c₀ ^ q * (∑ v, w v) + q * c₀ ^ (q - 1) * ((∑ v, w v * X v) - c₀ * (∑ v, w v)) := by
        calc ∑ v : InternalNode B, w v * (c₀ ^ q + q * c₀ ^ (q - 1) * (X v - c₀))
            = ∑ v : InternalNode B, (c₀ ^ q * w v +
                (q * c₀ ^ (q - 1) * (w v * X v) - q * c₀ ^ (q - 1) * c₀ * w v)) :=
              Finset.sum_congr rfl fun v _ ↦ by ring
          _ = c₀ ^ q * (∑ v, w v) +
                q * c₀ ^ (q - 1) * ((∑ v, w v * X v) - c₀ * (∑ v, w v)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              ring
      rw [h1, hw_one, mul_one, hX_avg]
      dsimp [c₀]; ring
    rw [hsum_lhs, ← hXq_eq, hX_avg] at hsum_lt
    exact lt_irrefl (c₀ ^ q) hsum_lt
  ext u
  have hXu := hX_const u
  dsimp [X, c₀] at hXu
  have hfu := hf2_pos u
  have hp2_ne : |f u| ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hfu.ne') _).ne'
  have hνu : ν u = (nodeLpNormPow B p f)⁻¹ * |f u| ^ (p - 2) := (div_eq_iff hp2_ne).mp hXu
  have hf_val : |f u| = lam₁ ^ ((p - 2) / p ^ 2) * |firstPLaplacianEigenfunction G B ω p u| := by
    rw [hf_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam₁_pos _)]
  have hnorm_val : nodeLpNormPow B p f = lam₁ ^ ((p - 2) / p) := by
    rw [hf_p_eq, hmu_eq, ← Real.rpow_sub_one hlam₁_pos.ne']
    congr 1; field_simp [hp0.ne']; ring
  rw [hνu, hnorm_val, hf_val, Real.mul_rpow (Real.rpow_nonneg hlam₁_pos.le _) (abs_nonneg _),
    ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_neg hlam₁_pos.le, ← mul_assoc,
    ← Real.rpow_add hlam₁_pos, optNodeWeight_apply]
  congr 2; field_simp [hp0.ne']; ring

/-- Critical point uniqueness (Item (3) of `\label{Thm_1st_pp_characterization_as_crtcl_point}`,
`Main.tex:1302, 1402-1429`): for any strictly positive `ν : InternalNode B → ℝ`,
`HasFDerivAt (lyapNode G B ω p) 0 ν ↔ ν = optNodeWeight G B ω p`. -/
theorem lyapNode_critical_iff {ν : InternalNode B → ℝ} (hν : IsPosNodeWeight B ν) :
    HasFDerivAt (lyapNode G B ω p) (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) ν ↔
      ν = optNodeWeight G B ω p := by
  classical
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hopen : IsOpen {ν' : InternalNode B → ℝ | IsPosNodeWeight B ν'} :=
    (show {ν' | IsPosNodeWeight B ν'} = (Set.univ : Set (InternalNode B)).pi fun _ ↦ Set.Ioi 0 by
      ext ν'; simp [isPosNodeWeight_iff]) ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hlyap_fd : ∀ {ν' : InternalNode B → ℝ} (hν' : IsPosNodeWeight B ν'),
      let mu := firstP2Eigenvalue G B ω p ν'
      HasFDerivAt (lyapNode G B ω p)
        (((2 * p - 2) / p * ((-1 / (p - 1)) * mu ^ (-1 / (p - 1) - 1))) •
          firstP2EigenvalueGrad G B ω p ν' -
          ∑ u : InternalNode B, (|ν' u| ^ (p / (p - 2) - 2) * ν' u) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) ν' := by
    intro ν' hν'
    have hν'_ne : ν' ≠ 0 := fun h0 ↦ let ⟨u₀⟩ := hconn.nonempty
      ((isPosNodeWeight_iff B ν').mp hν' u₀).ne' (congrFun h0 u₀)
    have hmu_pos : 0 < firstP2Eigenvalue G B ω p ν' :=
      firstP2Eigenvalue_pos G B hω hconn hp.le hbd hν'.isNonnegNodeWeight hν'_ne
    have hg_ev : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / (p - 1)))
        ((-1 / (p - 1)) * (firstP2Eigenvalue G B ω p ν') ^ (-1 / (p - 1) - 1))
        (firstP2Eigenvalue G B ω p ν') := Real.hasDerivAt_rpow_const (Or.inl hmu_pos.ne')
    have hpow_fd : HasFDerivAt (fun x ↦ ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p x) ^
        (-1 / (p - 1)))
        (((2 * p - 2) / p * ((-1 / (p - 1)) * (firstP2Eigenvalue G B ω p ν') ^
          (-1 / (p - 1) - 1))) • firstP2EigenvalueGrad G B ω p ν') ν' :=
      ((hg_ev.comp_hasFDerivAt ν'
          (hasFDerivAt_firstP2Eigenvalue_of_pos G B hω hconn hp.le hν')).const_mul
        ((2 * p - 2) / p)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
          simp only [smul_apply, smul_eq_mul, mul_assoc])
    have hev_eq : (fun x ↦ ((2 * p - 2) / p) * (firstP2Eigenvalue G B ω p x) ^ (-1 / (p - 1)) -
        nodeMass B p x) =ᶠ[𝓝 ν'] lyapNode G B ω p := by
      filter_upwards [hopen.mem_nhds hν'] with x hx
      have hx_ne : x ≠ 0 := fun h0 ↦ let ⟨u₀⟩ := hconn.nonempty
        ((isPosNodeWeight_iff B x).mp hx u₀).ne' (congrFun h0 u₀)
      rw [lyapNode_eq_of_ne_zero G B ω p hx_ne]
    exact (hpow_fd.sub (hasFDerivAt_nodeMass B hp ν')).congr_of_eventuallyEq hev_eq.symm
  constructor
  · intro hcrit
    have hν_ne : ν ≠ 0 := fun h0 ↦ let ⟨u₀⟩ := hconn.nonempty
      ((isPosNodeWeight_iff B ν).mp hν u₀).ne' (congrFun h0 u₀)
    set mu := firstP2Eigenvalue G B ω p ν
    set f := firstP2Eigenfunction G B ω p ν
    obtain ⟨hf_eig, hf_pos, hf_norm, _, _⟩ :=
      firstP2Eigenpair_spec G B hω hconn hp.le hν.isNonnegNodeWeight hν_ne
    have hmu_pos : 0 < mu :=
      firstP2Eigenvalue_pos G B hω hconn hp.le hbd hν.isNonnegNodeWeight hν_ne
    have hL0 := (hlyap_fd hν).unique hcrit
    have h_eq : ∀ u : InternalNode B,
        mu ^ (-1 / (p - 1)) * (f u) ^ 2 = (ν u) ^ (2 / (p - 2)) := fun u ↦ by
      have hu := congrArg (fun L : (InternalNode B → ℝ) →L[ℝ] ℝ ↦ L (Pi.single u 1)) hL0
      have hgrad_eq := firstP2EigenvalueGrad_eq_normalized G B hω hconn hp.le
        ((validNodeWeights_iff B ν).mpr ⟨hν.isNonnegNodeWeight, hν_ne⟩)
      simp only [sub_apply, smul_apply, hgrad_eq, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_apply,
        rpow_mass_deriv_nonneg hp ((isPosNodeWeight_iff B ν).mp hν u).le] at hu
      have hcoef : (2 * p - 2) / p * (-1 / (p - 1) * mu ^ (-1 / (p - 1) - 1)) *
          (-(p / 2) * mu * |f u| ^ 2) = mu ^ (-1 / (p - 1)) * (f u) ^ 2 := by
        have h1 : mu ^ (-1 / (p - 1) - 1) * mu = mu ^ (-1 / (p - 1)) := by
          rw [← Real.rpow_add_one hmu_pos.ne', sub_add_cancel]
        have h2 : (2 * p - 2) / p * (-1 / (p - 1)) * -(p / 2) = 1 := by
          field_simp [hp0.ne', hpm1.ne']
        rw [sq_abs]
        calc (2 * p - 2) / p * (-1 / (p - 1) * mu ^ (-1 / (p - 1) - 1)) *
              (-(p / 2) * mu * f u ^ 2)
            = ((2 * p - 2) / p * (-1 / (p - 1)) * -(p / 2)) *
                (mu ^ (-1 / (p - 1) - 1) * mu) * f u ^ 2 := by ring
          _ = mu ^ (-1 / (p - 1)) * f u ^ 2 := by rw [h2, one_mul, h1]
      rw [hcoef] at hu; linarith
    have hν_expr : ∀ u : InternalNode B,
        ν u = mu ^ (-((p - 2) / (2 * (p - 1)))) * |f u| ^ (p - 2) := fun u ↦ by
      have h1 := congrArg (· ^ ((p - 2) / 2)) (h_eq u).symm
      have hν_nn := ((isPosNodeWeight_iff B ν).mp hν u).le
      rw [← Real.rpow_mul hν_nn, show 2 / (p - 2) * ((p - 2) / 2) = 1 by field_simp [hp2.ne'],
        Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg hmu_pos.le _) (sq_nonneg _),
        ← Real.rpow_mul hmu_pos.le, ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _)] at h1
      rw [show (-1 / (p - 1) : ℝ) * ((p - 2) / 2) = -((p - 2) / (2 * (p - 1))) by
          field_simp [hpm1.ne'],
        show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring] at h1
      exact h1
    have hf_p_eig : IsPLaplacianEigenpair G B ω p (mu ^ (p / (2 * (p - 1)))) f := by
      refine (isPLaplacianEigenpair_iff G B ω p _ f).mpr ⟨hf_eig.ne_zero, fun u ↦ ?_⟩
      rw [hf_eig.eq u, hf_norm, Real.one_rpow, mul_one, hν_expr u,
        WeightedGraph.signedPow_of_nonneg (sub_pos.mpr hp1) (hf_pos u).le]
      have hfu_eq : f u ^ (p - 1) = |f u| ^ (p - 2) * f u := by
        rw [abs_of_pos (hf_pos u), ← Real.rpow_add_one (hf_pos u).ne']; congr 1; ring
      rw [hfu_eq]
      have hexp : mu * mu ^ (-((p - 2) / (2 * (p - 1)))) = mu ^ (p / (2 * (p - 1))) := by
        nth_rw 1 [← Real.rpow_one mu]
        rw [← Real.rpow_add hmu_pos]; congr 1; field_simp [hpm1.ne']; ring
      linear_combination |f u| ^ (p - 2) * f u * hexp
    obtain ⟨hlam₁, c, hc_pos, hfc⟩ := eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω
      hconn hp1 (firstPLaplacianEigenpair_spec G B hω hconn hp1).1
      (firstPLaplacianEigenpair_spec G B hω hconn hp1).2.1 hf_p_eig hf_pos
    set lam₁ := firstPLaplacianEigenvalue G B ω p
    set f₁ := firstPLaplacianEigenfunction G B ω p
    have hlam₁_pos : 0 < lam₁ :=
      first_pLaplacianEigenvalue_pos hω hconn hbd hp1
        (firstPLaplacianEigenpair_spec G B hω hconn hp1).1
    have hmu_val : mu = lam₁ ^ (2 * (p - 1) / p) := by
      have h1 := congrArg (· ^ (2 * (p - 1) / p)) hlam₁
      rw [← Real.rpow_mul hmu_pos.le,
        show p / (2 * (p - 1)) * (2 * (p - 1) / p) = 1 by field_simp [hp0.ne', hpm1.ne'],
        Real.rpow_one] at h1
      exact h1
    have hc_val : c = lam₁ ^ ((p - 2) / p ^ 2) := by
      have hn1 : weightedNodeNormSq B ν (c • f₁) = 1 := hfc ▸ hf_norm
      rw [weightedNodeNormSq_eq_sum] at hn1
      have hterm : ∀ u : InternalNode B, ν u * (c • f₁) u ^ 2 =
          mu ^ (-((p - 2) / (2 * (p - 1)))) * c ^ p * |f₁ u| ^ p := fun u ↦ by
        have hfu : f u = c * f₁ u := congrFun hfc u
        have hfp_u := (firstPLaplacianEigenpair_spec G B hω hconn hp1).2.1 u
        rw [hν_expr u, hfu, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos,
          Real.mul_rpow hc_pos.le (abs_nonneg _), mul_pow]
        have hc_pow : c ^ (p - 2) * c ^ 2 = c ^ p := by
          rw [← Real.rpow_two c, ← Real.rpow_add hc_pos, show p - 2 + 2 = p by ring]
        have hf_pow : |f₁ u| ^ (p - 2) * (f₁ u) ^ 2 = |f₁ u| ^ p := by
          rw [← sq_abs (f₁ u), ← Real.rpow_two |f₁ u|, ← Real.rpow_add (abs_pos.mpr hfp_u.ne'),
            show p - 2 + 2 = p by ring]
        calc mu ^ (-((p - 2) / (2 * (p - 1)))) * (c ^ (p - 2) * |f₁ u| ^ (p - 2)) *
              (c ^ 2 * f₁ u ^ 2)
            = mu ^ (-((p - 2) / (2 * (p - 1)))) * (c ^ (p - 2) * c ^ 2) *
                (|f₁ u| ^ (p - 2) * f₁ u ^ 2) := by ring
          _ = mu ^ (-((p - 2) / (2 * (p - 1)))) * c ^ p * |f₁ u| ^ p := by rw [hc_pow, hf_pow]
      simp_rw [hterm] at hn1
      rw [← Finset.mul_sum, ← nodeLpNormPow_eq_sum,
        (firstPLaplacianEigenpair_spec G B hω hconn hp1).2.2.1, mul_one] at hn1
      have hcp : c ^ p = lam₁ ^ ((p - 2) / p) := by
        have hmu_rpow : mu ^ (-((p - 2) / (2 * (p - 1)))) = lam₁ ^ (-((p - 2) / p)) := by
          rw [hmu_val, ← Real.rpow_mul hlam₁_pos.le]
          congr 1; field_simp [hp0.ne', hpm1.ne']
        rw [hmu_rpow] at hn1
        have h1 := congrArg (lam₁ ^ ((p - 2) / p) * ·) hn1
        rw [← mul_assoc, ← Real.rpow_add hlam₁_pos, add_neg_cancel, Real.rpow_zero, one_mul,
          mul_one] at h1
        exact h1
      have h2 := congrArg (· ^ (1 / p)) hcp
      rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hlam₁_pos.le, show ((p - 2) / p) * (1 / p) = (p - 2) / p ^ 2 by ring] at h2
      exact h2
    ext u
    have hfu : f u = c * f₁ u := congrFun hfc u
    rw [hν_expr u, hfu, hmu_val, hc_val, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam₁_pos _),
      Real.mul_rpow (Real.rpow_nonneg hlam₁_pos.le _) (abs_nonneg _),
      ← Real.rpow_mul hlam₁_pos.le, ← Real.rpow_mul hlam₁_pos.le, ← mul_assoc,
      ← Real.rpow_add hlam₁_pos, optNodeWeight_apply]
    congr 2; field_simp [hp0.ne', hpm1.ne']; ring
  · rintro rfl
    have hpos_opt := isPosNodeWeight_optNodeWeight G B hω hconn hbd hp
    have hmax : IsLocalMax (lyapNode G B ω p) (optNodeWeight G B ω p) := by
      refine Filter.Eventually.mono (hopen.mem_nhds hpos_opt) fun ν' hν' ↦ ?_
      exact (firstP2Eigenpair_optNodeWeight G B hω hconn hbd hp).2.2 ▸
        (lyapNode_le_and_lt_of_ne G B hω hconn hbd hp hν'.isNonnegNodeWeight).1
    have hfd := hlyap_fd hpos_opt
    rwa [← hmax.hasFDerivAt_eq_zero hfd]

/-- **Theorem `\label{Thm_1st_pp_characterization_as_crtcl_point}`** (`Main.tex:1284-1304`):
`optNodeWeight G B ω p` is the unique global maximizer of `lyapNode G B ω p` on `ℳ⁺(V \ B)`,
lies in the interior `IsPosNodeWeight B`, realizes the `[p,2]`-to-`[p,p]` correspondence,
achieves maximum value `(firstPLaplacianEigenvalue G B ω p) ^ (-2 / p)`, and is the unique
strictly positive critical point of `lyapNode G B ω p`. -/
theorem thm_1st_pp_characterization_as_crtcl_point :
    IsPosNodeWeight B (optNodeWeight G B ω p) ∧
    (∀ ν : InternalNode B → ℝ, IsNonnegNodeWeight B ν →
      lyapNode G B ω p ν ≤ lyapNode G B ω p (optNodeWeight G B ω p)) ∧
    (∀ ν : InternalNode B → ℝ, IsNonnegNodeWeight B ν → ν ≠ optNodeWeight G B ω p →
      lyapNode G B ω p ν < lyapNode G B ω p (optNodeWeight G B ω p)) ∧
    (firstP2Eigenvalue G B ω p (optNodeWeight G B ω p)) ^ (p / (2 * (p - 1))) =
      firstPLaplacianEigenvalue G B ω p ∧
    firstP2Eigenfunction G B ω p (optNodeWeight G B ω p) =
      ((firstPLaplacianEigenvalue G B ω p) ^ ((p - 2) / p ^ 2)) •
        firstPLaplacianEigenfunction G B ω p ∧
    lyapNode G B ω p (optNodeWeight G B ω p) = (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) ∧
    (∀ ν : InternalNode B → ℝ, IsPosNodeWeight B ν →
      (HasFDerivAt (lyapNode G B ω p) (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) ν ↔
        ν = optNodeWeight G B ω p)) := by
  have h1 := isPosNodeWeight_optNodeWeight G B hω hconn hbd hp
  obtain ⟨h2a, h2b, h2c⟩ := firstP2Eigenpair_optNodeWeight G B hω hconn hbd hp
  exact ⟨h1,
    fun ν hν ↦ h2c.symm ▸ (lyapNode_le_and_lt_of_ne G B hω hconn hbd hp hν).1,
    fun ν hν hne ↦ h2c.symm ▸ (lyapNode_le_and_lt_of_ne G B hω hconn hbd hp hν).2 hne,
    h2a, h2b, h2c, fun ν hν ↦ lyapNode_critical_iff G B hω hconn hbd hp hν⟩

end Theorem1stPP
end OptimalNodeWeightAndCriticalPoint

end Papers.arxiv_2405_07056
