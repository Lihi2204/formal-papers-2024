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

public import Papers.arxiv_2405_07056.FirstEigenpairEnergy

/-!
# Saddle-Point Theorem for the First $p$-Eigenpair and Smooth-Saddle Morse Index

Formalizes Theorem `\label{Thm_saddle_point_1st_pp_eigenpair}` (`Main.tex:633-645, 1435-1473`) and
the smooth-saddle Morse index corollary (`Main.tex:625-629, 1757-1760`) for Deidda–Segala–Putti
(`arXiv:2405.07056`).

## Main declarations

- `optEdgeWeight`, `isNonnegEdgeMeasure_optEdgeWeight`,
  `energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub`, `thm_saddle_point_1st_pp_eigenpair`:
  Theorem `\label{Thm_saddle_point_1st_pp_eigenpair}`.
- `weightedEigenvalue_smul_edge_node`, `weightedMultiplicity_smul_edge_node`,
  `smooth_saddle_point_morseIndex`: smooth-saddle Morse index corollary (`Main.tex:625-629,
  1757-1760`).

## Formalization Notes

At `Main.tex:634, 1447`, Theorem `\label{Thm_saddle_point_1st_pp_eigenpair}` describes the unique
iterated max-min pair `(optEdgeWeight, optNodeWeight)` as a simultaneous saddle point of
`ℰ_{p,1}`; a counterexample on `K_3` is proved in `SaddleErrata.lean`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix

/-! ### 1. First $p$-Laplacian Saddle-Point Theorem -/

section FirstSaddlePointTheorem
variable {V : Type*}

/-- Canonical optimal edge measure `μ* = optP2EdgeMeasure ... (optNodeWeight ...)`
(`Main.tex:637-640, 1440-1444`). -/
noncomputable def optEdgeWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) : G.edgeSet → ℝ :=
  optP2EdgeMeasure G B ω p (optNodeWeight G B ω p)

lemma optEdgeWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) :
    optEdgeWeight G B ω p = optP2EdgeMeasure G B ω p (optNodeWeight G B ω p) := by rfl

@[simp, grind =] lemma optEdgeWeight_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (e : G.edgeSet) :
    optEdgeWeight G B ω p e = optP2EdgeMeasure G B ω p (optNodeWeight G B ω p) e := by rfl

theorem isNonnegEdgeMeasure_optEdgeWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) : IsNonnegEdgeMeasure G (optEdgeWeight G B ω p) :=
  isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p
    ((isNonnegNodeWeight_iff B _).mpr fun u ↦ by
      rw [optNodeWeight_apply]
      exact mul_nonneg (Real.rpow_nonneg (by
        rw [firstPLaplacianEigenvalue_def]; exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦
          h ▸ pRayleigh_nonneg G B ω p _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))

/-- Extended-real identity `ℰ_{p,1}(μ, ν) = ℒ_{1,E}(μ) - M_{V,p}(ν)` for
`ν ∈ validNodeWeights B` (`Main.tex:1046, 1258-1260`). -/
theorem energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) (p : ℝ) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    {ν : InternalNode B → ℝ} (hν : ν ∈ validNodeWeights B) :
    energyFunctionalEReal G B ω p 0 μ ν =
      lyapEdgeEReal G B ω p ν μ - (nodeMass B p ν : EReal) := by
  have hν' : IsNonnegNodeWeight B ν ∧ ν ≠ 0 := (validNodeWeights_iff B ν).mp hν
  obtain ⟨hfin, hres, heval⟩ := weightedEigenvalueEReal_zero_eq_coe G B hω hμ hν'.1 hν'.2
  have hnn : 0 ≤ weightedEigenvalue G B ω μ ν 0 :=
    weightedEigenvalue_zero_nonneg G B hω hμ hν'.1 hν'.2
  rcases hnn.eq_or_lt with h0 | hpos
  · have he0 : weightedEigenvalueEReal G B ω μ ν 0 = 0 := by simpa [← h0] using heval
    rw [energyFunctionalEReal_eq_top G B ω p he0, lyapEdgeEReal_eq_top p h0.ge,
      EReal.top_sub_coe]
  · rw [energyFunctionalEReal_eq_coe G B ω p hfin hres hpos.ne', lyapEdgeEReal_eq_coe p hpos,
      ← EReal.coe_sub]
    simp [energyFunctional_def, lyapEdge_def, add_sub_assoc]

/-- **Theorem `\label{Thm_saddle_point_1st_pp_eigenpair}`** (`Main.tex:633-645, 1435-1473`):
under `G.IsPosEdgeWeight ω`, `IsDirichletConnected G B`, `HasBoundaryEdge G B`, and `2 < p`,
`energyFunctionalEReal G B ω p 0` admits a unique iterated max-min pair
`(optEdgeWeight G B ω p, optNodeWeight G B ω p)` achieving the optimal value
`(firstPLaplacianEigenvalue G B ω p) ^ (-2 / p)`, and `(λ_{(μ*,ν*),0} ^ (p / 2), f_{[p,p],1})`
equals the first $p$-Laplacian eigenpair. -/
theorem thm_saddle_point_1st_pp_eigenpair [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) (hbd : HasBoundaryEdge G B) {p : ℝ} (hp : 2 < p) :
    let μ_star := optEdgeWeight G B ω p
    let ν_star := optNodeWeight G B ω p
    let lam₁ := firstPLaplacianEigenvalue G B ω p
    let f₁ := firstPLaplacianEigenfunction G B ω p
    (IsNonnegEdgeMeasure G μ_star ∧ ν_star ∈ validNodeWeights B) ∧
    (∀ ν ∈ validNodeWeights B,
      IsMinOn (fun μ ↦ energyFunctionalEReal G B ω p 0 μ ν) {μ | IsNonnegEdgeMeasure G μ}
        (optP2EdgeMeasure G B ω p ν) ∧
      (∀ μ : G.edgeSet → ℝ, IsNonnegEdgeMeasure G μ → μ ≠ optP2EdgeMeasure G B ω p ν →
        energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν <
          energyFunctionalEReal G B ω p 0 μ ν) ∧
      energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν =
        (lyapNode G B ω p ν : EReal)) ∧
    (∀ ν ∈ validNodeWeights B, ν ≠ ν_star →
      energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν <
        energyFunctionalEReal G B ω p 0 μ_star ν_star) ∧
    energyFunctionalEReal G B ω p 0 μ_star ν_star = ((lam₁ ^ (-2 / p) : ℝ) : EReal) ∧
    0 < weightedEigenvalue G B ω μ_star ν_star 0 ∧
    (weightedEigenvalue G B ω μ_star ν_star 0) ^ (p / 2) = lam₁ ∧
    IsWeightedLaplacianEigenpair G B ω μ_star ν_star (weightedEigenvalue G B ω μ_star ν_star 0)
      (firstP2Eigenfunction G B ω p ν_star) ∧
    firstP2Eigenfunction G B ω p ν_star = (lam₁ ^ ((p - 2) / p ^ 2)) • f₁ ∧
    IsPLaplacianEigenpair G B ω p ((weightedEigenvalue G B ω μ_star ν_star 0) ^ (p / 2)) f₁ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hpm1 : p - 1 ≠ 0 := by linarith
  have hν_star_mem : optNodeWeight G B ω p ∈ validNodeWeights B :=
    optNodeWeight_mem_validNodeWeights G B hω hconn hbd hp
  have hν_star' : IsNonnegNodeWeight B (optNodeWeight G B ω p) ∧ optNodeWeight G B ω p ≠ 0 :=
    (validNodeWeights_iff B _).mp hν_star_mem
  have hμ_star_nn : IsNonnegEdgeMeasure G (optEdgeWeight G B ω p) :=
    isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν_star'.1
  have hmin_part : ∀ ν ∈ validNodeWeights B,
      IsMinOn (fun μ ↦ energyFunctionalEReal G B ω p 0 μ ν) {μ | IsNonnegEdgeMeasure G μ}
        (optP2EdgeMeasure G B ω p ν) ∧
      (∀ μ : G.edgeSet → ℝ, IsNonnegEdgeMeasure G μ → μ ≠ optP2EdgeMeasure G B ω p ν →
        energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν <
          energyFunctionalEReal G B ω p 0 μ ν) ∧
      energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν =
        (lyapNode G B ω p ν : EReal) := by
    intro ν hν
    have hν' := (validNodeWeights_iff B ν).mp hν
    have hopt_nn := isNonnegEdgeMeasure_optP2EdgeMeasure G B ω p hν'.1
    have hval : energyFunctionalEReal G B ω p 0 (optP2EdgeMeasure G B ω p ν) ν =
        (lyapNode G B ω p ν : EReal) := by
      rw [energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub G B hω.symm p hopt_nn hν,
        lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp, ← EReal.coe_sub,
        (lyapNode_eq_energyFunctional G B hω hconn hbd hp hν).1,
        lyapEdge_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp]
    refine ⟨isMinOn_iff.mpr fun μ hμ ↦ ?_, fun μ hμ hne ↦ ?_, hval⟩
    · rw [energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub G B hω.symm p hopt_nn hν,
        energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub G B hω.symm p hμ hν]
      have hle := isMinOn_iff.mp
        (isMinOn_lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp) μ hμ
      rw [lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp] at hle ⊢
      rcases le_or_gt (weightedEigenvalue G B ω μ ν 0) 0 with h0 | hpos
      · rw [lyapEdgeEReal_eq_top p h0, EReal.top_sub_coe]; exact le_top
      · rw [lyapEdgeEReal_eq_coe p hpos] at hle ⊢
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [EReal.coe_le_coe_iff.mp hle]
    · rw [energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub G B hω.symm p hopt_nn hν,
        energyFunctionalEReal_zero_eq_lyapEdgeEReal_sub G B hω.symm p hμ hν]
      have hlt := lyapEdgeEReal_gt_opt_of_ne G B hω hconn hbd hν'.1 hν'.2 hp hμ hne
      rw [lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν'.1 hν'.2 hp] at hlt ⊢
      rcases le_or_gt (weightedEigenvalue G B ω μ ν 0) 0 with h0 | hpos
      · rw [lyapEdgeEReal_eq_top p h0, EReal.top_sub_coe, ← EReal.coe_sub]
        exact EReal.coe_lt_top _
      · rw [lyapEdgeEReal_eq_coe p hpos] at hlt ⊢
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        linarith [EReal.coe_lt_coe_iff.mp hlt]
  obtain ⟨_, _, hlt_node, hp2_pow, hf2_eq, hlyap_val, _⟩ :=
    thm_1st_pp_characterization_as_crtcl_point G B hω hconn hbd hp
  have hval_star : energyFunctionalEReal G B ω p 0 (optEdgeWeight G B ω p)
      (optNodeWeight G B ω p) = (((firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) : ℝ) : EReal) := by
    rw [optEdgeWeight_def, (hmin_part _ hν_star_mem).2.2, hlyap_val]
  obtain ⟨_, hlam_w_pos, hpow_p2, hweig, _, _⟩ := thm_p2_lyap_minimizer G B hω hconn hbd
    hν_star'.1 hν_star'.2 hp hμ_star_nn
    (isMinOn_lyapEdgeEReal_optP2EdgeMeasure G B hω hconn hbd hν_star'.1 hν_star'.2 hp)
  have hlam1_pos : 0 < firstPLaplacianEigenvalue G B ω p :=
    first_pLaplacianEigenvalue_pos hω hconn hbd hp1
      (firstPLaplacianEigenpair_spec G B hω hconn hp1).1
  have hpow_pp : (weightedEigenvalue G B ω (optEdgeWeight G B ω p) (optNodeWeight G B ω p) 0) ^
      (p / 2) = firstPLaplacianEigenvalue G B ω p := by
    have h1 := congrArg (· ^ (p / (2 * (p - 1)))) hpow_p2
    rw [← Real.rpow_mul hlam_w_pos.le,
      show (p - 1) * (p / (2 * (p - 1))) = p / 2 by field_simp [hpm1], hp2_pow] at h1
    exact h1
  refine ⟨⟨hμ_star_nn, hν_star_mem⟩, hmin_part, fun ν hν hne ↦ ?_, hval_star, hlam_w_pos,
    hpow_pp, hweig, hf2_eq, ?_⟩
  · rw [(hmin_part ν hν).2.2, hval_star, EReal.coe_lt_coe_iff, ← hlyap_val]
    exact hlt_node ν ((validNodeWeights_iff B ν).mp hν).1 hne
  · rw [hpow_pp]
    exact (firstPLaplacianEigenpair_spec G B hω hconn hp1).1

end FirstSaddlePointTheorem

/-! ### 2. Smooth-Saddle Morse Index Corollary (`Main.tex:625-629, 1757-1760`) -/

section SmoothSaddleMorseIndex
variable {V : Type*}

private lemma degenerateKer_smul_edge_node [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {cE cV : ℝ} (hcE : 0 < cE) (hcV : 0 < cV)
    (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    degenerateKer G B ω (cE • μ) (cV • ν) = degenerateKer G B ω μ ν := by
  ext f; simp only [mem_degenerateKer_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have hu := h1 u
      rw [show weightedLaplacian G B ω (cE • μ) f u = cE * weightedLaplacian G B ω μ f u by
        rw [weightedLaplacian_def, weightedLaplacian_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with h <;> [simp only [Pi.smul_apply, smul_eq_mul]; skip] <;> ring] at hu
      exact (mul_eq_zero.mp hu).resolve_left hcE.ne'
    · have hu := h2 u; rw [Pi.smul_apply, smul_eq_mul, mul_assoc] at hu
      exact (mul_eq_zero.mp hu).resolve_left hcV.ne'
  · rintro ⟨h1, h2⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [show weightedLaplacian G B ω (cE • μ) f u = cE * weightedLaplacian G B ω μ f u by
        rw [weightedLaplacian_def, weightedLaplacian_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with h <;> [simp only [Pi.smul_apply, smul_eq_mul]; skip] <;> ring,
        h1 u, mul_zero]
    · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, h2 u, mul_zero]

private lemma weightedEigenvalueEReal_smul_edge_node [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {cE cV : ℝ} (hcE : 0 < cE)
    (hcV : 0 < cV) {k : ℕ}
    (hk : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)) :
    weightedEigenvalueEReal G B ω (cE • μ) (cV • ν) k =
      ((cE / cV : ℝ) : EReal) * weightedEigenvalueEReal G B ω μ ν k := by
  have hker_eq : degenerateKer G B ω (cE • μ) (cV • ν) = degenerateKer G B ω μ ν :=
    degenerateKer_smul_edge_node G B ω hcE hcV μ ν
  have hW_eq : wellDefinedSubspace G B ω (cE • μ) (cV • ν) = wellDefinedSubspace G B ω μ ν := by
    ext g; simp [mem_wellDefinedSubspace_iff, hker_eq]
  have hμs : IsNonnegEdgeMeasure G (cE • μ) :=
    (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
      mul_nonneg hcE.le ((isNonnegEdgeMeasure_iff G μ).mp hμ e)
  have hνs : IsNonnegNodeWeight B (cV • ν) :=
    (isNonnegNodeWeight_iff B _).mpr fun u ↦
      mul_nonneg hcV.le ((isNonnegNodeWeight_iff B ν).mp hν u)
  let eMul : EReal ≃o EReal :=
    { toFun := fun x ↦ ((cE / cV : ℝ) : EReal) * x
      invFun := fun x ↦ ((cV / cE : ℝ) : EReal) * x
      left_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul,
          show cV / cE * (cE / cV) = 1 by field_simp [hcE.ne', hcV.ne'], EReal.coe_one, one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul,
          show cE / cV * (cV / cE) = 1 by field_simp [hcE.ne', hcV.ne'], EReal.coe_one, one_mul]
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (div_pos hcV hcE).le)
        change ((cV / cE : ℝ) : EReal) * (((cE / cV : ℝ) : EReal) * a) ≤
          ((cV / cE : ℝ) : EReal) * (((cE / cV : ℝ) : EReal) * b) at hm
        rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
          show cV / cE * (cE / cV) = 1 by field_simp [hcE.ne', hcV.ne'], EReal.coe_one, one_mul,
          one_mul] at hm,
        fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (div_pos hcE hcV).le)⟩ }
  have hray_sm : ∀ g, weightedRayleighEReal G B ω (cE • μ) (cV • ν) g =
      eMul (weightedRayleighEReal G B ω μ ν g) := fun g ↦ by
    have hg_sm : weightedGradNormSq G B ω (cE • μ) g = cE * weightedGradNormSq G B ω μ g := by
      rw [weightedGradNormSq_def, weightedGradNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_assoc]
    have hn_sm : weightedNodeNormSq B (cV • ν) g = cV * weightedNodeNormSq B ν g := by
      classical rw [weightedNodeNormSq_eq_sum, weightedNodeNormSq_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_assoc]
    rw [weightedRayleighEReal_def, weightedRayleighEReal_def, hg_sm, hn_sm]; dsimp [eMul]
    by_cases hn : weightedNodeNormSq B ν g = 0
    · simp only [hn, mul_zero, ↓reduceIte]
      by_cases hg0 : weightedGradNormSq G B ω μ g = 0
      · simp [hg0]
      · simp [hg0, mul_ne_zero hcE.ne' hg0, EReal.coe_mul_top_of_pos (div_pos hcE hcV)]
    · have hcn : cV * weightedNodeNormSq B ν g ≠ 0 := mul_ne_zero hcV.ne' hn
      simp only [hn, hcn, ↓reduceIte, weightedRayleigh_def, ← EReal.coe_mul, hg_sm, hn_sm]
      congr 1; field_simp [hcV.ne']
  rw [weightedEigenvalueEReal_eq_courantFischer G B hω hμs hνs (by rwa [hW_eq]),
    weightedEigenvalueEReal_eq_courantFischer G B hω hμ hν hk, hW_eq]
  change _ = eMul (sInf _)
  rw [map_sInf, Set.image_image]
  congr 1; ext _; simp [map_sSup, Set.image_image, hray_sm]

/-- Scaling invariance of finite `(μ, ν)`-weighted eigenvalues under `(cE • μ, cV • ν)`
(`cE > 0, cV > 0`). -/
theorem weightedEigenvalue_smul_edge_node [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hker : degenerateKer G B ω μ ν = ⊥)
    {cE cV : ℝ} (hcE : 0 < cE) (hcV : 0 < cV) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ ν k < 1) :
    degenerateKer G B ω (cE • μ) (cV • ν) = ⊥ ∧
    resolventEigenvalue G B ω (cE • μ) (cV • ν) k < 1 ∧
    weightedEigenvalue G B ω (cE • μ) (cV • ν) k =
      (cE / cV) * weightedEigenvalue G B ω μ ν k := by
  have hker_s := (degenerateKer_smul_edge_node G B ω hcE hcV μ ν).trans hker
  have hW : Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) = Fintype.card (InternalNode B) := by
    rw [wellDefinedSubspace_eq_top G B hker, finrank_top, finrank_nodes]
  have hWs : Module.finrank ℝ (wellDefinedSubspace G B ω (cE • μ) (cV • ν)) =
      Fintype.card (InternalNode B) := by
    rw [wellDefinedSubspace_eq_top G B hker_s, finrank_top, finrank_nodes]
  have hE := weightedEigenvalueEReal_smul_edge_node G B hω hμ hν hcE hcV (hW.symm ▸ hk)
  have hE₀ : weightedEigenvalueEReal G B ω μ ν k = (weightedEigenvalue G B ω μ ν k : EReal) := by
    simp [weightedEigenvalueEReal_def, hW, hk, hres]
  rw [hE₀, ← EReal.coe_mul] at hE
  have hres_s : resolventEigenvalue G B ω (cE • μ) (cV • ν) k < 1 := by
    by_contra hge
    have htop : weightedEigenvalueEReal G B ω (cE • μ) (cV • ν) k = ⊤ := by
      simp [weightedEigenvalueEReal_def, hWs, hk, hge]
    rw [htop] at hE; exact EReal.top_ne_coe _ hE
  refine ⟨hker_s, hres_s, eig_eq_of_ereal G B hker_s hk hE⟩

/-- Scaling invariance of `weightedMultiplicity` under `(cE • μ, cV • ν)` (`cE > 0, cV > 0`). -/
theorem weightedMultiplicity_smul_edge_node [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {cE cV : ℝ}
    (hcE : 0 < cE) (hcV : 0 < cV) (lam : ℝ) :
    weightedMultiplicity G B ω (cE • μ) (cV • ν) ((cE / cV) * lam) =
      weightedMultiplicity G B ω μ ν lam := by
  have hesp : weightedEigenspace G B ω (cE • μ) (cV • ν) ((cE / cV) * lam) =
      weightedEigenspace G B ω μ ν lam := by
    ext f; simp only [mem_weightedEigenspace_iff]
    refine forall_congr' fun u ↦ ?_
    have hsm : weightedLaplacian G B ω (cE • μ) f u = cE * weightedLaplacian G B ω μ f u := by
      rw [weightedLaplacian_def, weightedLaplacian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with h <;> [simp only [Pi.smul_apply, smul_eq_mul]; skip] <;> ring
    have hrhs : cE / cV * lam * (cV • ν) u * f u = cE * (lam * ν u * f u) := by
      rw [Pi.smul_apply, smul_eq_mul]; field_simp [hcV.ne']
    rw [hsm, hrhs]; exact mul_left_cancel_iff_of_pos hcE
  rw [weightedMultiplicity_def, weightedMultiplicity_def, hesp]

/-- **Conclusions Morse-Index Corollary** (`Main.tex:625-629, 1757-1760`): at any differentiable
local saddle point `(μ₀, ν₀)` of `energyFunctional G B ω p k₀` (`2 < p`) with `degenerateKer = ⊥`,
`resolventEigenvalue ... k₀ < 1`, `0 < lam₀`, and eigenfunction `f₀`, the $p$-Rayleigh Morse
indices at `f₀` equal `k₀` and `N - (k₀ + 1)`. -/
theorem smooth_saddle_point_morseIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {k₀ : ℕ} {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) (hk₀ : k₀ < Fintype.card (InternalNode B))
    (hres : resolventEigenvalue G B ω μ₀ ν₀ k₀ < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k₀)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k₀ q.1 q.2)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀))
    (hmin : IsLocalMinOn (fun μ ↦ energyFunctional G B ω p k₀ μ ν₀)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    (hmax : IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p k₀ μ₀ ν)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k₀) f₀) :
    TauCeti.morseIndex (pRayleigh G B ω p) f₀ = k₀ ∧
      TauCeti.morseIndex (-pRayleigh G B ω p) f₀ = Fintype.card (InternalNode B) - (k₀ + 1) := by
  obtain ⟨hmult, hf_peig⟩ := smooth_saddle_point_isPLaplacianEigenpair G B hω hp hμ₀ hν₀ hker₀
    hk₀ hres hpos hdiff hmin hmax hf₀_eig
  obtain ⟨cE, cV, hcE_pos, hcV_pos, hμ_sm, hν_sm, hratio⟩ :=
    inducedMeasures_eq_smul_of_smooth_saddle G B hω hp hμ₀ hν₀ hker₀ hk₀ hres hpos hdiff hmin
      hmax hf₀_eig
  set μ_f := inducedEdgeMeasure G B ω p f₀
  set ν_f := inducedNodeWeight B p f₀
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k₀
  have hμ_f : IsNonnegEdgeMeasure G μ_f := isNonnegEdgeMeasure_inducedEdgeMeasure G B ω p f₀
  have hν_f : IsNonnegNodeWeight B ν_f := isNonnegNodeWeight_inducedNodeWeight B p f₀
  have hμ_f_eq : μ_f = cE⁻¹ • μ₀ := by rw [hμ_sm, smul_smul, inv_mul_cancel₀ hcE_pos.ne', one_smul]
  have hν_f_eq : ν_f = cV⁻¹ • ν₀ := by rw [hν_sm, smul_smul, inv_mul_cancel₀ hcV_pos.ne', one_smul]
  obtain ⟨hker_f, hres_f, heig_f⟩ := weightedEigenvalue_smul_edge_node G B hω hμ₀ hν₀ hker₀
    (inv_pos.mpr hcE_pos) (inv_pos.mpr hcV_pos) hk₀ hres
  rw [← hμ_f_eq, ← hν_f_eq] at hker_f hres_f heig_f
  have hW_f : k₀ < Module.finrank ℝ (wellDefinedSubspace G B ω μ_f ν_f) := by
    rwa [wellDefinedSubspace_eq_top G B hker_f, finrank_top, finrank_nodes]
  have hcoef : cE⁻¹ / cV⁻¹ * lam₀ = lam₀ ^ (p / 2) := by
    rw [show cE⁻¹ / cV⁻¹ = cV / cE by field_simp [hcE_pos.ne', hcV_pos.ne'], hratio,
      ← Real.rpow_add_one hpos.ne']
    congr 1; ring
  have hlam_f : lam₀ ^ (p / 2) = weightedEigenvalue G B ω μ_f ν_f k₀ := by
    rw [heig_f, hcoef]
  have hmult_f : weightedMultiplicity G B ω μ_f ν_f (lam₀ ^ (p / 2)) = 1 := by
    rw [hμ_f_eq, hν_f_eq, ← hcoef, weightedMultiplicity_smul_edge_node G B ω (inv_pos.mpr hcE_pos)
      (inv_pos.mpr hcV_pos) lam₀, hmult]
  exact morseIndex_pRayleigh_of_simple hω hp hf_peig hW_f hres_f hlam_f hmult_f

end SmoothSaddleMorseIndex

end Papers.arxiv_2405_07056
