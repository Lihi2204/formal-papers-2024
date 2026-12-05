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

public import Papers.arxiv_2405_07056.FirstEigenpairSaddle
public import Papers.arxiv_2405_07056.FigureOne

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

Formalizes compiling counterexamples on genuine intended-domain graphs clarifying three statement
discrepancies in `Main.tex` (Deidda–Segala–Putti, `arXiv:2405.07056`), together with joint
intended-domain non-vacuity witnesses for the main saddle-point and Morse-index theorems.

## Main declarations

- `exists_fin_two_lyapNode_neg_exp_counterexample`: counterexample on `K_2` (`ω = 2`, `p = 3`) to
  the exponent `+2/p` printed at `Main.tex:1299` in
  `\label{Thm_1st_pp_characterization_as_crtcl_point}` (`lyapNode` attains `λ₁ ^ (-2/p) = 1/4 ≠ 4`).
- `exists_fin_three_thm42_not_isSaddlePointOn`: counterexample on `K_3` (`ω = 1`, `p = 3`) showing
  that `(optEdgeWeight, optNodeWeight)` is not a simultaneous saddle point `IsSaddlePointOn` in
  Theorem `\label{Thm_saddle_point_1st_pp_eigenpair}` (`Main.tex:634, 1447`).
- `figOne_morseIndex_nonminimal_counterexample`: counterexample on `figOneGraph` (`Fin 8`,
  `B = {0, 7}`, `ω = 1`, `p = 3`) showing that Proposition `\label{increasing_directions}`
  (`Main.tex:473-482`) fails at non-minimal index `k = 1` when `2 ≤ weightedMultiplicity`.
- `exists_fin_three_p3_first_eigenpair_saddle_witness`,
  `exists_fin_two_smooth_saddle_morse_witness`: joint intended-domain non-vacuity checks.

## Formalization Notes

See `README.md#formalization-notes` for full explanations and sharp repaired statements.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix

/-! ### 1. Source Discrepancy Counterexamples on Genuine Intended-Domain Graphs -/

section ErrataCounterexamples

private lemma edge_eq_fin2 (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) :
    e = ⟨s(0, 1), (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mpr (by decide)⟩ := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    · exact False.elim ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 0
        ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp hs))
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · exact False.elim ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 1
        ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp hs))

/-- **Erratum 1 (`Main.tex:1299`)**: on `K_2` (`Fin 2`, `B = {0}`, `ω = 2`, `p = 3`),
`firstPLaplacianEigenvalue = 8` and `lyapNode ... optNodeWeight = 8 ^ (-2/3) = 1/4 ≠ 4`. -/
theorem exists_fin_two_lyapNode_neg_exp_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Set (Fin 2))
      (_ : Fintype (InternalNode B)) (ω : Fin 2 → Fin 2 → ℝ) (p : ℝ),
      G.Connected ∧ B.Nonempty ∧ IsDirichletConnected G B ∧ HasBoundaryEdge G B ∧
        G.IsPosEdgeWeight ω ∧ 2 < p ∧
        firstPLaplacianEigenvalue G B ω p = 8 ∧
        lyapNode G B ω p (optNodeWeight G B ω p) =
          (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) ∧
        lyapNode G B ω p (optNodeWeight G B ω p) ≠
          (firstPLaplacianEigenvalue G B ω p) ^ (2 / p) := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤; let B : Set (Fin 2) := {0}
  let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2; let p : ℝ := 3
  have hG_conn : G.Connected := Connected.mk (nonempty := ⟨0⟩) fun a b ↦
    if h : a = b then h ▸ Reachable.refl _ else Adj.reachable h
  have hconn : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr <|
    Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by simp [B]⟩⟩) fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have ha1 : a = 1 := by fin_cases a <;> simp_all [B]
      have hb1 : b = 1 := by fin_cases b <;> simp_all [B]
      subst ha1 hb1; exact Reachable.refl _
  have hbd : HasBoundaryEdge G B := hasBoundaryEdge_of_connected hG_conn hconn ⟨0, rfl⟩
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const two_pos
  have hp : 2 < p := by norm_num [p]
  let u₁ : InternalNode B := ⟨1, by simp [B]⟩
  have hu_eq : ∀ u : InternalNode B, u = u₁ := fun ⟨u, hu⟩ ↦ by
    fin_cases u
    · exact absurd (by simp [B]) hu
    · rfl
  let f : InternalNode B → ℝ := fun _ ↦ 1
  have hgrad : gradLpNormPow G B ω p f = 8 := by
    rw [gradLpNormPow_def, Finset.sum_eq_single
      ⟨s(0, 1), G.mem_edgeSet.mpr (by decide)⟩ (fun b _ hb ↦ absurd (edge_eq_fin2 b) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h), edgeGradAbs_mk_of_pos G B hω f (by decide),
      extendZero_apply_mem _ (rfl : (0 : Fin 2) ∈ B),
      extendZero_apply_notMem _ (by simp [B] : (1 : Fin 2) ∉ B)]
    norm_num [ω, f, p]
  have hnode : nodeLpNormPow B p f = 1 := by
    rw [nodeLpNormPow_eq_sum, Finset.sum_eq_single u₁ (fun u _ hu ↦ absurd (hu_eq u) hu)
      (fun h ↦ absurd (Finset.mem_univ u₁) h)]
    norm_num [f]
  have hf_eig : IsPLaplacianEigenpair G B ω p 8 f :=
    (isPLaplacianEigenpair_iff G B ω p 8 f).mpr ⟨fun h0 ↦ one_ne_zero (congrFun h0 u₁), fun u ↦ by
      rw [hu_eq u, pLaplacian_def, Fin.sum_univ_two]
      simp [u₁, G, B, ω, f, WeightedGraph.signedPow_def]; norm_num [p]⟩
  have hlam : firstPLaplacianEigenvalue G B ω p = 8 :=
    (firstPLaplacianEigenfunction_unique_of_pos_norm G B hω hconn (by norm_num [p] : 1 < p)
      hf_eig (fun _ ↦ zero_lt_one) hnode).1.symm
  obtain ⟨_, _, _, _, _, hlyap, _⟩ :=
    thm_1st_pp_characterization_as_crtcl_point G B hω hconn hbd hp
  have hne : (8 : ℝ) ^ (-2 / 3 : ℝ) ≠ (8 : ℝ) ^ (2 / 3 : ℝ) := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast_mul zero_le_two]
    norm_num
  refine ⟨G, inferInstance, B, inferInstance, ω, p, hG_conn, ⟨0, rfl⟩, hconn, hbd, hω, hp,
    hlam, hlyap, fun heq ↦ hne ?_⟩
  rw [hlyap, hlam] at heq; exact heq

/-- **Erratum 2 (`Main.tex:634, 1447`)**: on `K_3` (`Fin 3`, `B = {0}`, `ω = 1`, `p = 3`),
the iterated max-min pair `(optEdgeWeight, optNodeWeight)` is NOT a simultaneous saddle point
`IsSaddlePointOn` of `energyFunctionalEReal ... 0` on `ℳ⁺(E) × validNodeWeights B`: lowering `ν`
at node `2` while preserving node `1` leaves `λ_{(μ*, ν), 0}` unchanged (because `μ*` vanishes
on `{1, 2}` by `1 ↔ 2` symmetry) while strictly decreasing `M_{V,3}(ν)`, strictly increasing
`ℰ_{3,1}(μ*, ν)`. -/
theorem exists_fin_three_thm42_not_isSaddlePointOn :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (B : Set (Fin 3))
      (_ : Fintype (InternalNode B)) (ω : Fin 3 → Fin 3 → ℝ) (p : ℝ),
      G.Connected ∧ B.Nonempty ∧ IsDirichletConnected G B ∧ HasBoundaryEdge G B ∧
        G.IsPosEdgeWeight ω ∧ 2 < p ∧
        ¬ IsSaddlePointOn {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ}
          (validNodeWeights B) (fun μ ν ↦ energyFunctionalEReal G B ω p 0 μ ν)
          (optEdgeWeight G B ω p) (optNodeWeight G B ω p) := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤; let B : Set (Fin 3) := {0}
  let ω : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1; let p : ℝ := 3
  have hG_conn : G.Connected := Connected.mk (nonempty := ⟨0⟩) fun a b ↦
    if h : a = b then h ▸ Reachable.refl _ else Adj.reachable h
  have hconn : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr <|
    Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by simp [B]⟩⟩) fun ⟨a, _⟩ ⟨b, _⟩ ↦
      if hab : a = b then hab ▸ Reachable.refl _ else Adj.reachable hab
  have hbd : HasBoundaryEdge G B := hasBoundaryEdge_of_connected hG_conn hconn ⟨0, rfl⟩
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hp : 2 < p := by norm_num [p]
  have hp1 : 1 < p := by norm_num [p]
  let u₁ : InternalNode B := ⟨1, by simp [B]⟩
  let u₂ : InternalNode B := ⟨2, by simp [B]⟩
  let swapV : Fin 3 → Fin 3 := fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0
  have hswap_inv : ∀ i, swapV (swapV i) = i := fun i ↦ by fin_cases i <;> decide
  have hswap_adj : ∀ i j, G.Adj (swapV i) (swapV j) ↔ G.Adj i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hswap_B : ∀ i, swapV i ∈ B ↔ i ∈ B := fun i ↦ by fin_cases i <;> simp [B, swapV]
  let swapNode (u : InternalNode B) : InternalNode B :=
    ⟨swapV u.1, fun h ↦ u.2 ((hswap_B u.1).mp h)⟩
  have hswapNode_inv : ∀ u, swapNode (swapNode u) = u := fun u ↦ Subtype.ext (hswap_inv u.1)
  have hswapNode_12 : swapNode u₁ = u₂ := Subtype.ext (by rfl)
  have hswapNode_21 : swapNode u₂ = u₁ := Subtype.ext (by rfl)
  let f₁ := firstPLaplacianEigenfunction G B ω p
  let lam₁ := firstPLaplacianEigenvalue G B ω p
  obtain ⟨heig₁, hpos₁, hnorm₁, _, _⟩ := firstPLaplacianEigenpair_spec G B hω hconn hp1
  let f_sw : InternalNode B → ℝ := fun u ↦ f₁ (swapNode u)
  have hswap_ext : ∀ v : Fin 3, extendZero B f_sw v = extendZero B f₁ (swapV v) := fun v ↦ by
    by_cases hv : v ∈ B
    · simp [hv, (hswap_B v).mpr hv]
    · have hsv : swapV v ∉ B := fun h ↦ hv ((hswap_B v).mp h)
      simp [extendZero_apply_notMem, hv, hsv, f_sw, swapNode]
  let swapEquiv : Fin 3 ≃ Fin 3 := ⟨swapV, swapV, hswap_inv, hswap_inv⟩
  have hf_sw_eig : IsPLaplacianEigenpair G B ω p lam₁ f_sw := by
    refine (isPLaplacianEigenpair_iff ..).mpr
      ⟨fun h0 ↦ heig₁.ne_zero (funext fun u ↦ by
        have := congrFun h0 (swapNode u); simpa [f_sw, hswapNode_inv] using this), fun u ↦ ?_⟩
    rw [pLaplacian_def]
    have hsum : (∑ v : Fin 3, if G.Adj u.1 v then ω u.1 v * WeightedGraph.signedPow (p - 1)
          (ω u.1 v * (extendZero B f_sw u.1 - extendZero B f_sw v)) else 0) =
        ∑ v : Fin 3, if G.Adj (swapNode u).1 v then ω (swapNode u).1 v *
          WeightedGraph.signedPow (p - 1)
            (ω (swapNode u).1 v * (extendZero B f₁ (swapNode u).1 - extendZero B f₁ v)) else 0 :=
      Fintype.sum_equiv swapEquiv _ _ fun v ↦ by
        have hsv : swapEquiv v = swapV v := rfl
        have hsw_u : (swapNode u).1 = swapV u.1 := rfl
        simp only [hsv, hswap_ext, hsw_u, hswap_adj u.1 v, ω]
    rw [hsum]; simpa [pLaplacian_def, f_sw] using heig₁.eq (swapNode u)
  have hf_sw_norm : nodeLpNormPow B p f_sw = 1 := by
    rw [nodeLpNormPow_eq_sum]
    have hs : (∑ u : InternalNode B, |f_sw u| ^ p) = ∑ u : InternalNode B, |f₁ u| ^ p :=
      Fintype.sum_bijective swapNode ⟨fun a b h ↦ by
        have := congrArg swapNode h; rwa [hswapNode_inv, hswapNode_inv] at this,
        fun u ↦ ⟨swapNode u, hswapNode_inv u⟩⟩ _ _ fun _ ↦ rfl
    rwa [hs, ← nodeLpNormPow_eq_sum]
  have hf₁_eq_12 : f₁ u₁ = f₁ u₂ := by
    have h := congrFun (firstPLaplacianEigenfunction_unique_of_pos_norm G B hω hconn hp1
      hf_sw_eig (fun u ↦ hpos₁ (swapNode u)) hf_sw_norm).2 u₁
    simpa [f_sw, hswapNode_12] using h.symm
  let μ_star := optEdgeWeight G B ω p
  let ν_star := optNodeWeight G B ω p
  have hν_star_eq : ν_star u₁ = ν_star u₂ := by
    simp only [ν_star, optNodeWeight_apply]
    rw [show firstPLaplacianEigenfunction G B ω p = f₁ from rfl, hf₁_eq_12]
  have hν_star_pos : ∀ u, 0 < ν_star u :=
    (isPosNodeWeight_iff B _).mp (isPosNodeWeight_optNodeWeight G B hω hconn hbd hp)
  have hμ_12 : μ_star ⟨s(1, 2), G.mem_edgeSet.mpr (by decide)⟩ = 0 := by
    have hf2_eq := (firstP2Eigenpair_optNodeWeight G B hω hconn hbd hp).2.1
    rw [show μ_star = optEdgeWeight G B ω p from rfl, optEdgeWeight_apply,
      optP2EdgeMeasure_apply, hf2_eq,
      edgeGradAbs_mk_of_pos G B hω _ (by decide), extendZero_apply_notMem _ u₁.2,
      extendZero_apply_notMem _ u₂.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show (⟨1, u₁.2⟩ : InternalNode B) = u₁ from rfl,
      show (⟨2, u₂.2⟩ : InternalNode B) = u₂ from rfl,
      show firstPLaplacianEigenfunction G B ω p = f₁ from rfl, hf₁_eq_12, sub_self, abs_zero,
      mul_zero, Real.zero_rpow (by norm_num [p] : p - 2 ≠ 0), mul_zero]
  have hν_star_valid := (validNodeWeights_iff B ν_star).mp
    (optNodeWeight_mem_validNodeWeights G B hω hconn hbd hp)
  have heig_star := isWeightedLaplacianEigenpair_optP2EdgeMeasure G B hω hconn hbd
    hν_star_valid.1 hν_star_valid.2 hp.le
  set f₂ := firstP2Eigenfunction G B ω p ν_star
  have hf₂_eq_12 : f₂ u₁ = f₂ u₂ := by
    have h := congrFun (firstP2Eigenpair_optNodeWeight G B hω hconn hbd hp).2.1 u₁
    have h2 := congrFun (firstP2Eigenpair_optNodeWeight G B hω hconn hbd hp).2.1 u₂
    simp only [Pi.smul_apply, smul_eq_mul] at h h2
    change f₂ u₁ = _ at h; change f₂ u₂ = _ at h2
    rw [h, h2, show firstPLaplacianEigenfunction G B ω p = f₁ from rfl, hf₁_eq_12]
  have hf₂_pos : ∀ u, 0 < f₂ u :=
    (firstP2Eigenpair_spec G B hω hconn hp.le hν_star_valid.1 hν_star_valid.2).2.1
  let lam_star := weightedEigenvalue G B ω μ_star ν_star 0
  have hlam_eq : lam_star = (firstP2Eigenvalue G B ω p ν_star) ^ (1 / (p - 1)) := by
    dsimp [lam_star, μ_star]; rw [optEdgeWeight_def]
    exact weightedEigenvalue_zero_optP2EdgeMeasure G B hω hconn hbd
      hν_star_valid.1 hν_star_valid.2 hp.le
  let e_01 : G.edgeSet := ⟨s(0, 1), G.mem_edgeSet.mpr (by decide)⟩
  let e_02 : G.edgeSet := ⟨s(0, 2), G.mem_edgeSet.mpr (by decide)⟩
  let e_12 : G.edgeSet := ⟨s(1, 2), G.mem_edgeSet.mpr (by decide)⟩
  have he_case : ∀ e : G.edgeSet, e = e_01 ∨ e = e_02 ∨ e = e_12 := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b
      · exact False.elim (G.loopless.irrefl 0 (G.mem_edgeSet.mp hs))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Subtype.ext Sym2.eq_swap)
      · exact False.elim (G.loopless.irrefl 1 (G.mem_edgeSet.mp hs))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
      · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
      · exact False.elim (G.loopless.irrefl 2 (G.mem_edgeSet.mp hs))
  have hμ_01_eq : μ_star e_01 = lam_star * ν_star u₁ := by
    have hu := heig_star.eq u₁
    rw [weightedLaplacian_def, Fin.sum_univ_three] at hu
    have h01 : G.Adj 1 0 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h11 : ¬ G.Adj 1 1 := G.loopless.irrefl 1
    simp only [show u₁.1 = 1 from rfl, h01, h12, h11, ↓reduceDIte, ω, one_pow, mul_one] at hu
    rw [extendZero_apply_mem _ (by simp [B] : (0 : Fin 3) ∈ B),
      extendZero_apply_notMem _ u₁.2, extendZero_apply_notMem _ u₂.2,
      show (⟨1, u₁.2⟩ : InternalNode B) = u₁ from rfl,
      show (⟨2, u₂.2⟩ : InternalNode B) = u₂ from rfl,
      show (⟨s(1, 0), G.mem_edgeSet.mpr h01⟩ : G.edgeSet) = e_01 from Subtype.ext Sym2.eq_swap,
      show (⟨s(1, 2), G.mem_edgeSet.mpr h12⟩ : G.edgeSet) = e_12 from rfl,
      ← optEdgeWeight_def, show optEdgeWeight G B ω p e_12 = μ_star e_12 from rfl,
      show optEdgeWeight G B ω p e_01 = μ_star e_01 from rfl, hμ_12] at hu
    have hu' : μ_star e_01 * f₂ u₁ =
        (firstP2Eigenvalue G B ω p ν_star) ^ (1 / (p - 1)) * ν_star u₁ * f₂ u₁ := by
      simpa [ω] using hu
    rw [← hlam_eq] at hu'
    exact mul_right_cancel₀ (hf₂_pos u₁).ne' hu'
  let ν' : InternalNode B → ℝ := fun u ↦ if u = u₁ then ν_star u₁ else (1 / 2) * ν_star u₂
  have hν'_nn : IsNonnegNodeWeight B ν' := (isNonnegNodeWeight_iff B ν').mpr fun u ↦ by
    dsimp [ν']; split_ifs <;> linarith [hν_star_pos u₁, hν_star_pos u₂]
  have hν'_ne : ν' ≠ 0 := fun h0 ↦ (hν_star_pos u₁).ne' <| by
    have := congrFun h0 u₁; simpa [ν'] using this
  have hν'_mem : ν' ∈ validNodeWeights B := (validNodeWeights_iff B ν').mpr ⟨hν'_nn, hν'_ne⟩
  have hnode_eq : ∀ u : InternalNode B, u = u₁ ∨ u = u₂ := fun ⟨u, hu⟩ ↦ by
    fin_cases u
    · exact absurd (by simp [B]) hu
    · exact Or.inl rfl
    · exact Or.inr rfl
  let g₁ : InternalNode B → ℝ := fun u ↦ if u = u₁ then 1 else 0
  have hg₁_norm : 0 < weightedNodeNormSq B ν' g₁ := by
    rw [weightedNodeNormSq_eq_sum, Finset.sum_eq_single u₁
      (fun u _ hu ↦ by simp [g₁, hu]) (fun h ↦ absurd (Finset.mem_univ u₁) h)]
    simpa [g₁, ν'] using hν_star_pos u₁
  have hlam'_le : weightedEigenvalue G B ω μ_star ν' 0 ≤ lam_star := by
    have hray := weightedEigenvalue_zero_le_weightedRayleigh G B hω.symm
      (isNonnegEdgeMeasure_optEdgeWeight G B ω p) hν'_nn hg₁_norm
    have hgrad_g1 : weightedGradNormSq G B ω μ_star g₁ = μ_star e_01 := by
      rw [weightedGradNormSq_def]
      have hsub : ∀ e ∈ Finset.univ, e ≠ e_01 → μ_star e * (edgeGradAbs G B ω g₁ e) ^ 2 = 0 := by
        intro e _ hne
        rcases he_case e with rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [edgeGradAbs_mk_of_pos G B hω g₁ (by decide),
            extendZero_apply_mem _ (rfl : (0 : Fin 3) ∈ B),
            extendZero_apply_notMem _ u₂.2]
          simp [g₁, show u₂ ≠ u₁ by decide]
        · rw [hμ_12, zero_mul]
      rw [Finset.sum_eq_single e_01 hsub (fun h ↦ absurd (Finset.mem_univ e_01) h),
        edgeGradAbs_mk_of_pos G B hω g₁ (by decide),
        extendZero_apply_mem _ (rfl : (0 : Fin 3) ∈ B),
        extendZero_apply_notMem _ u₁.2]
      simp [g₁, ω]
    have hnode_g1 : weightedNodeNormSq B ν' g₁ = ν_star u₁ := by
      rw [weightedNodeNormSq_eq_sum, Finset.sum_eq_single u₁
        (fun u _ hu ↦ by simp [g₁, hu]) (fun h ↦ absurd (Finset.mem_univ u₁) h)]
      simp [g₁, ν']
    rw [weightedRayleigh_def, hgrad_g1, hnode_g1, hμ_01_eq,
      mul_div_cancel_right₀ _ (hν_star_pos u₁).ne'] at hray
    exact hray
  have hlam_star_pos : 0 < lam_star := by
    rw [hlam_eq]; exact Real.rpow_pos_of_pos
      (firstP2Eigenvalue_pos G B hω hconn hp.le hbd hν_star_valid.1 hν_star_valid.2) _
  have hlam'_pos : 0 < weightedEigenvalue G B ω μ_star ν' 0 := by
    obtain ⟨g, _, _, hg_norm, hg_ray⟩ := exists_minimizer_weightedEigenvalue_zero G B hω.symm
      (isNonnegEdgeMeasure_optEdgeWeight G B ω p) hν'_nn hν'_ne
    rw [← hg_ray, weightedRayleigh_def, hg_norm, div_one]
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      rw [h0, weightedNodeNormSq_zero] at hg_norm; norm_num at hg_norm
    refine lt_of_le_of_ne (weightedGradNormSq_nonneg B ω
      (isNonnegEdgeMeasure_optEdgeWeight G B ω p) g) fun h0 ↦ hg_ne ?_
    have hμ_nn := (isNonnegEdgeMeasure_iff G μ_star).mp (isNonnegEdgeMeasure_optEdgeWeight G B ω p)
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (hμ_nn e) (sq_nonneg _)).mp
        ((weightedGradNormSq_def G B ω μ_star g).symm.trans h0.symm)
    have h01_pos : 0 < μ_star e_01 := hμ_01_eq ▸ mul_pos hlam_star_pos (hν_star_pos u₁)
    have h02_pos : 0 < μ_star e_02 := by
      have hu := heig_star.eq u₂
      rw [weightedLaplacian_def, Fin.sum_univ_three] at hu
      have h20 : G.Adj 2 0 := by decide
      have h21 : G.Adj 2 1 := by decide
      have h22 : ¬ G.Adj 2 2 := G.loopless.irrefl 2
      simp only [show u₂.1 = 2 from rfl, h20, h21, h22, ↓reduceDIte, ω, one_pow, mul_one] at hu
      rw [extendZero_apply_mem _ (by simp [B] : (0 : Fin 3) ∈ B),
        extendZero_apply_notMem _ u₁.2, extendZero_apply_notMem _ u₂.2,
        show (⟨1, u₁.2⟩ : InternalNode B) = u₁ from rfl,
        show (⟨2, u₂.2⟩ : InternalNode B) = u₂ from rfl,
        show (⟨s(2, 0), G.mem_edgeSet.mpr h20⟩ : G.edgeSet) = e_02 from Subtype.ext Sym2.eq_swap,
        show (⟨s(2, 1), G.mem_edgeSet.mpr h21⟩ : G.edgeSet) = e_12 from Subtype.ext Sym2.eq_swap,
        ← optEdgeWeight_def, show optEdgeWeight G B ω p e_12 = μ_star e_12 from rfl,
        show optEdgeWeight G B ω p e_02 = μ_star e_02 from rfl, hμ_12] at hu
      have hμ02 : μ_star e_02 = lam_star * ν_star u₂ := by
        have hu' : μ_star e_02 * f₂ u₂ =
            (firstP2Eigenvalue G B ω p ν_star) ^ (1 / (p - 1)) * ν_star u₂ * f₂ u₂ := by
          simpa [ω] using hu
        rw [← hlam_eq] at hu'
        exact mul_right_cancel₀ (hf₂_pos u₂).ne' hu'
      rw [hμ02]; exact mul_pos hlam_star_pos (hν_star_pos u₂)
    have hg1 : g u₁ = 0 := by
      have h := hsum e_01 (Finset.mem_univ _)
      have hsq := (mul_eq_zero.mp h).resolve_left h01_pos.ne'
      rw [sq_eq_zero_iff, edgeGradAbs_mk_of_pos G B hω g (by decide),
        extendZero_apply_mem _ (rfl : (0 : Fin 3) ∈ B),
        extendZero_apply_notMem _ u₁.2] at hsq
      simpa [ω] using hsq
    have hg2 : g u₂ = 0 := by
      have h := hsum e_02 (Finset.mem_univ _)
      have hsq := (mul_eq_zero.mp h).resolve_left h02_pos.ne'
      rw [sq_eq_zero_iff, edgeGradAbs_mk_of_pos G B hω g (by decide),
        extendZero_apply_mem _ (rfl : (0 : Fin 3) ∈ B),
        extendZero_apply_notMem _ u₂.2] at hsq
      simpa [ω] using hsq
    ext u; rcases hnode_eq u with rfl | rfl <;> assumption
  have hmass_lt : nodeMass B p ν' < nodeMass B p ν_star := by
    rw [nodeMass_of_isNonnegNodeWeight B p hν'_nn,
      nodeMass_of_isNonnegNodeWeight B p hν_star_valid.1]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num [p])
    have hu12 : u₁ ≠ u₂ := by decide
    have hsum_pair : ∀ f : InternalNode B → ℝ, ∑ u : InternalNode B, f u = f u₁ + f u₂ :=
      fun f ↦ by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ u₁),
          Finset.sum_eq_single u₂ (fun u hu hne ↦ by
            rcases hnode_eq u with rfl | rfl
            · exact absurd rfl (Finset.mem_erase.mp hu).1
            · exact absurd rfl hne)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_univ u₂⟩) h)]
    rw [hsum_pair, hsum_pair]
    have hv1 : ν' u₁ = ν_star u₁ := by simp [ν']
    have hv2 : ν' u₂ = (1 / 2) * ν_star u₂ := by simp [ν', hu12.symm]
    have hrpow_lt : ((1 / 2 : ℝ) * ν_star u₂) ^ (p / (p - 2)) <
        (ν_star u₂) ^ (p / (p - 2)) :=
      Real.rpow_lt_rpow (mul_nonneg (by norm_num) (hν_star_pos u₂).le)
        (by linarith [hν_star_pos u₂]) (by norm_num [p])
    rw [hv1, hv2]; exact add_lt_add_right hrpow_lt _
  refine ⟨G, inferInstance, B, inferInstance, ω, p, hG_conn, ⟨0, rfl⟩, hconn, hbd, hω, hp,
    fun hsaddle ↦ ?_⟩
  have hle : energyFunctionalEReal G B ω p 0 μ_star ν' ≤
      energyFunctionalEReal G B ω p 0 μ_star ν_star :=
    hsaddle μ_star (isNonnegEdgeMeasure_optEdgeWeight G B ω p) ν' hν'_mem
  obtain ⟨hfin_s, hres_s, _⟩ := weightedEigenvalueEReal_zero_eq_coe G B hω.symm
    (isNonnegEdgeMeasure_optEdgeWeight G B ω p) hν_star_valid.1 hν_star_valid.2
  obtain ⟨hfin', hres', _⟩ := weightedEigenvalueEReal_zero_eq_coe G B hω.symm
    (isNonnegEdgeMeasure_optEdgeWeight G B ω p) hν'_nn hν'_ne
  rw [energyFunctionalEReal_eq_coe G B ω p hfin' hres' hlam'_pos.ne',
    energyFunctionalEReal_eq_coe G B ω p hfin_s hres_s hlam_star_pos.ne',
    EReal.coe_le_coe_iff, energyFunctional_def, energyFunctional_def] at hle
  have hinv_le : lam_star⁻¹ ≤ (weightedEigenvalue G B ω μ_star ν' 0)⁻¹ :=
    inv_anti₀ hlam'_pos hlam'_le
  linarith

/-- **Erratum 3 (`Main.tex:473-482`)**: on `figOneGraph` (`Fin 8`, `B = {0, 7}`, `ω = 1`, `p = 3`),
taking `f₁ = firstPLaplacianEigenfunction`, `μ_f = |∇ f₁|`, `ν_f = |f₁|`, `revNode` invariance
forces `2 ≤ weightedMultiplicity ... μ_f ν_f lam₁` and hence `weightedEigenvalue ... μ_f ν_f 1 =
weightedEigenvalue ... μ_f ν_f 0 = lam₁`. At the non-minimal index `k₀ = 1`,
`morseIndex (pRayleigh) f₁ = 0 ≠ 1` and `(morseIndex (-pRayleigh) f₁ : ℤ) ≠ 6 - 1 - mult`. -/
theorem figOne_morseIndex_nonminimal_counterexample :
    let ω : Fin 8 → Fin 8 → ℝ := fun _ _ ↦ 1
    let f₁ := firstPLaplacianEigenfunction figOneGraph figOneBoundary ω 3
    let μ_f := inducedEdgeMeasure figOneGraph figOneBoundary ω 3 f₁
    let ν_f := inducedNodeWeight figOneBoundary 3 f₁
    let lam₁ := firstPLaplacianEigenvalue figOneGraph figOneBoundary ω 3
    degenerateKer figOneGraph figOneBoundary ω μ_f ν_f = ⊥ ∧
    1 < Module.finrank ℝ (wellDefinedSubspace figOneGraph figOneBoundary ω μ_f ν_f) ∧
    resolventEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 1 < 1 ∧
    lam₁ = weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 1 ∧
    2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ ∧
    TauCeti.morseIndex (pRayleigh figOneGraph figOneBoundary ω 3) f₁ = 0 ∧
    TauCeti.morseIndex (pRayleigh figOneGraph figOneBoundary ω 3) f₁ ≠ 1 ∧
    (TauCeti.morseIndex (-pRayleigh figOneGraph figOneBoundary ω 3) f₁ : ℤ) ≠
      (Fintype.card (InternalNode figOneBoundary) : ℤ) - 1 -
        (weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ : ℤ) := by
  let ω : Fin 8 → Fin 8 → ℝ := fun _ _ ↦ 1
  have hω : figOneGraph.IsPosEdgeWeight ω := figOneGraph.isPosEdgeWeight_const one_pos
  have hconn := figOneGraph_isDirichletConnected
  have hbd : HasBoundaryEdge figOneGraph figOneBoundary :=
    hasBoundaryEdge_of_connected figOneGraph_connected hconn ⟨0, by simp [figOneBoundary_iff]⟩
  have hp : (2 : ℝ) < 3 := by norm_num
  have hp1 : (1 : ℝ) < 3 := by norm_num
  let f₁ := firstPLaplacianEigenfunction figOneGraph figOneBoundary ω 3
  let lam₁ := firstPLaplacianEigenvalue figOneGraph figOneBoundary ω 3
  let μ_f := inducedEdgeMeasure figOneGraph figOneBoundary ω 3 f₁
  let ν_f := inducedNodeWeight figOneBoundary 3 f₁
  obtain ⟨heig₁, hpos₁, hnorm₁, _, _⟩ :=
    firstPLaplacianEigenpair_spec figOneGraph figOneBoundary hω hconn hp1
  obtain ⟨μ_tmp, ν_tmp, hμf, hνf, hweig, rfl, rfl⟩ :=
    (isPLaplacianEigenpair_iff_constrained_weightedLaplacian figOneGraph figOneBoundary hω.symm
      3).mp heig₁
  have hν_pos : IsPosNodeWeight figOneBoundary (inducedNodeWeight figOneBoundary 3 f₁) :=
    (isPosNodeWeight_iff _ _).mpr fun u ↦ by
      rw [inducedNodeWeight_def]; exact Real.rpow_pos_of_pos (abs_pos.mpr (hpos₁ u).ne') _
  have hker : degenerateKer figOneGraph figOneBoundary ω μ_f ν_f = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z hz ↦ funext fun u ↦
      (mul_eq_zero.mp (((mem_degenerateKer_iff figOneGraph figOneBoundary ω μ_f ν_f z).mp hz).2
        u)).resolve_left (((isPosNodeWeight_iff _ _).mp hν_pos u).ne')
  have hcard : Fintype.card (InternalNode figOneBoundary) = 6 := by
    let e6 : Fin 6 ≃ InternalNode figOneBoundary :=
      ⟨fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by simp only [figOneBoundary_iff]; fin_cases i <;> decide⟩,
       fun u ↦ ⟨u.1.1 - 1, by
         have hu := u.2; have h := u.1.2
         simp only [figOneBoundary_iff] at hu; omega⟩,
       fun i ↦ by ext; simp,
       fun u ↦ Subtype.ext (Fin.ext (by
         have hu := u.2; have h := u.1.2
         simp only [figOneBoundary_iff] at hu
         have hne0 : u.1.1 ≠ 0 := fun h0 ↦ hu (Or.inl (Fin.ext h0))
         dsimp; omega))⟩
    exact (Fintype.card_congr e6).symm.trans (by simp)
  have hW :
      Module.finrank ℝ (wellDefinedSubspace figOneGraph figOneBoundary ω μ_f ν_f) = 6 := by
    rw [wellDefinedSubspace_eq_top figOneGraph figOneBoundary hker, finrank_top, finrank_nodes,
      hcard]
  obtain ⟨r, hr, φ, e_inf, hφ_spec, hφ_mono, _, _, he_spec, he_grad, _, _, hmult⟩ :=
    exists_simultaneous_spectral_basis figOneGraph figOneBoundary hω.symm hμf hνf
  have hr6 : r = 6 := le_antisymm (hr.trans_eq hW) (by
    by_contra hlt
    let j₀ : Fin (Module.finrank ℝ
        (wellDefinedSubspace figOneGraph figOneBoundary ω μ_f ν_f) - r) :=
      ⟨0, by rw [hW]; omega⟩
    have he0 : e_inf j₀ = 0 := funext fun u ↦
      (mul_eq_zero.mp (mul_eq_zero_of_weightedNodeNormSq_eq_zero hνf
        ((weightedNodeBilin_self figOneBoundary _ _).symm.trans ((he_spec j₀).2.2.2 _))
        u)).resolve_left (((isPosNodeWeight_iff _ _).mp hν_pos u).ne')
    have hg1 := he_grad j₀ j₀; simp [he0] at hg1)
  have hlam₁_0 : lam₁ = weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 0 :=
    weightedEigenvalue_zero_eq_of_pos_eigenpair figOneGraph figOneBoundary hω.symm hμf hνf
      (fun h0 ↦ ((isPosNodeWeight_iff _ _).mp hν_pos ⟨3, by simp [figOneBoundary_iff]⟩).ne'
        (congrFun h0 _)) hweig hpos₁
  have hfig1 := figOne_non_simple_first_eigenvalue hp
  rcases hfig1 with ⟨h34, hμ34, _, _, _, _⟩
  let revNode (u : InternalNode figOneBoundary) : InternalNode figOneBoundary :=
    ⟨u.1.rev, fun h ↦ u.2 (by
      have h' := (figOneBoundary_iff u.1.rev).mp h
      rcases h' with h0 | h7
      · exact (figOneBoundary_iff u.1).mpr (Or.inr (Fin.ext (by
          have : (7 - u.1.1 : ℕ) = 0 := by simpa [Fin.rev] using congrArg Fin.val h0
          omega)))
      · exact (figOneBoundary_iff u.1).mpr (Or.inl (Fin.ext (by
          have : (7 - u.1.1 : ℕ) = 7 := by simpa [Fin.rev] using congrArg Fin.val h7
          omega))))⟩
  have hrev_inv : ∀ u, revNode (revNode u) = u := fun u ↦ Subtype.ext (Fin.rev_rev u.1)
  have hf_symm : ∀ u, f₁ (revNode u) = f₁ u := by
    let revEquiv : Fin 8 ≃ Fin 8 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let f_rev : InternalNode figOneBoundary → ℝ := fun u ↦ f₁ (revNode u)
    have hrev_B : ∀ v : Fin 8, v.rev ∈ figOneBoundary ↔ v ∈ figOneBoundary :=
      fun v ↦ by fin_cases v <;> simp [figOneBoundary_iff, Fin.rev]
    have hrev_ext : ∀ v : Fin 8, extendZero figOneBoundary f_rev v =
        extendZero figOneBoundary f₁ v.rev := fun v ↦ by
      by_cases hv : v ∈ figOneBoundary
      · simp [hv, (hrev_B v).mpr hv]
      · simp [extendZero_apply_notMem, hv, show v.rev ∉ figOneBoundary from
          fun h ↦ hv ((hrev_B v).mp h), f_rev, revNode]
    have hrev_adj : ∀ a b : Fin 8, figOneGraph.Adj a.rev b.rev ↔ figOneGraph.Adj a b :=
      fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
    have hf_rev_eig : IsPLaplacianEigenpair figOneGraph figOneBoundary ω 3 lam₁ f_rev := by
      refine (isPLaplacianEigenpair_iff ..).mpr
        ⟨fun h0 ↦ heig₁.ne_zero (funext fun u ↦ by
          have := congrFun h0 (revNode u); simpa [f_rev, hrev_inv] using this), fun u ↦ ?_⟩
      rw [pLaplacian_def]
      have hsum_rev :
          (∑ v : Fin 8, if figOneGraph.Adj u.1 v then ω u.1 v * WeightedGraph.signedPow (3 - 1)
            (ω u.1 v * (extendZero figOneBoundary f_rev u.1 -
              extendZero figOneBoundary f_rev v)) else 0) =
          ∑ v : Fin 8, if figOneGraph.Adj (revNode u).1 v then
            ω (revNode u).1 v * WeightedGraph.signedPow (3 - 1)
              (ω (revNode u).1 v * (extendZero figOneBoundary f₁ (revNode u).1 -
                extendZero figOneBoundary f₁ v)) else 0 :=
        Fintype.sum_equiv revEquiv _ _ fun v ↦ by
          have hrv : revEquiv v = v.rev := rfl
          have hrev_u : (revNode u).1 = u.1.rev := rfl
          simp only [hrv, hrev_ext, hrev_u, hrev_adj u.1 v, ω]
      rw [hsum_rev]; simpa [pLaplacian_def, f_rev] using heig₁.eq (revNode u)
    have hf_rev_norm : nodeLpNormPow figOneBoundary 3 f_rev = 1 := by
      rw [nodeLpNormPow_eq_sum]
      have hs : (∑ u : InternalNode figOneBoundary, |f_rev u| ^ (3 : ℝ)) =
          ∑ u : InternalNode figOneBoundary, |f₁ u| ^ (3 : ℝ) :=
        Fintype.sum_bijective revNode
          ⟨fun a b h ↦ by have := congrArg revNode h; rwa [hrev_inv, hrev_inv] at this,
           fun u ↦ ⟨revNode u, hrev_inv u⟩⟩ _ _ fun _ ↦ rfl
      rwa [hs, ← nodeLpNormPow_eq_sum]
    intro u
    exact congrFun (firstPLaplacianEigenfunction_unique_of_pos_norm figOneGraph figOneBoundary
      hω hconn hp1 hf_rev_eig (fun v ↦ hpos₁ (revNode v)) hf_rev_norm).2 u
  let fL : InternalNode figOneBoundary → ℝ := fun u ↦ if u.1.1 ≤ 3 then f₁ u else 0
  let fR : InternalNode figOneBoundary → ℝ := fun u ↦ if 4 ≤ u.1.1 then f₁ u else 0
  have hμ34' : μ_f ⟨s(3, 4), figOneGraph.mem_edgeSet.mpr (by decide)⟩ = 0 := hμ34
  have hno_cross : ∀ (a b : Fin 8) (hab : figOneGraph.Adj a b),
      (a.1 ≤ 3 ↔ 4 ≤ b.1) → μ_f ⟨s(a, b), figOneGraph.mem_edgeSet.mpr hab⟩ = 0 :=
    fun a b hab hcross ↦ by
      have heq : (⟨s(a, b), figOneGraph.mem_edgeSet.mpr hab⟩ : figOneGraph.edgeSet) =
          ⟨s(3, 4), figOneGraph.mem_edgeSet.mpr (by decide)⟩ :=
        Subtype.ext (figOneGraph_cross_eq hab hcross)
      rw [heq, hμ34']
  have hfL_eig : fL ∈ weightedEigenspace figOneGraph figOneBoundary ω μ_f ν_f lam₁ :=
    (mem_weightedEigenspace_iff ..).mpr fun ⟨u, hu⟩ ↦ by
      have hexL : ∀ v : Fin 8, extendZero figOneBoundary fL v =
          if v.1 ≤ 3 then extendZero figOneBoundary f₁ v else 0 := fun v ↦ by
        by_cases hv : v ∈ figOneBoundary
        · simp [hv]
        · simp [extendZero_apply_notMem, hv, fL]
      rw [weightedLaplacian_def]
      by_cases hu3 : u.1 ≤ 3
      · have hsum : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
            μ_f ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
              (extendZero figOneBoundary fL u - extendZero figOneBoundary fL v) else 0) =
            weightedLaplacian figOneGraph figOneBoundary ω μ_f f₁ ⟨u, hu⟩ := by
          rw [weightedLaplacian_def]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with hadj
          · rw [hexL u, hexL v, ite_eq_left_iff.mpr (fun h ↦ absurd hu3 h)]
            by_cases hv3 : v.1 ≤ 3
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv3 h)]
            · rw [hno_cross u v hadj (by constructor <;> intro <;> omega)]; ring
          · rfl
        rw [hsum, hweig.eq ⟨u, hu⟩]; dsimp [fL]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu3 h]
      · have hsum : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
            μ_f ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
              (extendZero figOneBoundary fL u - extendZero figOneBoundary fL v) else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            split_ifs with hadj
            · rw [hexL u, hexL v, ite_eq_right_iff.mpr (fun h ↦ absurd h hu3)]
              by_cases hv3 : v.1 ≤ 3
              · rw [hno_cross u v hadj (by constructor <;> intro <;> omega)]; ring
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv3)]; ring
            · rfl
        rw [hsum]; dsimp [fL]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu3]; ring
  have hfR_eig : fR ∈ weightedEigenspace figOneGraph figOneBoundary ω μ_f ν_f lam₁ :=
    (mem_weightedEigenspace_iff ..).mpr fun ⟨u, hu⟩ ↦ by
      have hexR : ∀ v : Fin 8, extendZero figOneBoundary fR v =
          if 4 ≤ v.1 then extendZero figOneBoundary f₁ v else 0 := fun v ↦ by
        by_cases hv : v ∈ figOneBoundary
        · simp [hv]
        · simp [extendZero_apply_notMem, hv, fR]
      rw [weightedLaplacian_def]
      by_cases hu4 : 4 ≤ u.1
      · have hsum : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
            μ_f ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
              (extendZero figOneBoundary fR u - extendZero figOneBoundary fR v) else 0) =
            weightedLaplacian figOneGraph figOneBoundary ω μ_f f₁ ⟨u, hu⟩ := by
          rw [weightedLaplacian_def]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with hadj
          · rw [hexR u, hexR v, ite_eq_left_iff.mpr (fun h ↦ absurd hu4 h)]
            by_cases hv4 : 4 ≤ v.1
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv4 h)]
            · rw [hno_cross u v hadj (by constructor <;> intro <;> omega)]; ring
          · rfl
        rw [hsum, hweig.eq ⟨u, hu⟩]; dsimp [fR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu4 h]
      · have hsum : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
            μ_f ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
              (extendZero figOneBoundary fR u - extendZero figOneBoundary fR v) else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            split_ifs with hadj
            · rw [hexR u, hexR v, ite_eq_right_iff.mpr (fun h ↦ absurd h hu4)]
              by_cases hv4 : 4 ≤ v.1
              · rw [hno_cross u v hadj (by constructor <;> intro <;> omega)]; ring
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv4)]; ring
            · rfl
        rw [hsum]; dsimp [fR]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu4]; ring
  have hli : LinearIndependent ℝ ![fL, fR] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_two] at hc
    let u3 : InternalNode figOneBoundary := ⟨3, by simp [figOneBoundary_iff]⟩
    let u4 : InternalNode figOneBoundary := ⟨4, by simp [figOneBoundary_iff]⟩
    have hc3 := congrFun hc u3
    have hc4 := congrFun hc u4
    change c 0 * fL u3 + c 1 * fR u3 = 0 at hc3
    change c 0 * fL u4 + c 1 * fR u4 = 0 at hc4
    have hL3 : fL u3 = f₁ u3 := by simp [fL, u3]
    have hR3 : fR u3 = 0 := by simp [fR, u3]
    have hL4 : fL u4 = 0 := by simp [fL, u4]
    have hR4 : fR u4 = f₁ u4 := by simp [fR, u4]
    rw [hL3, hR3, mul_zero, add_zero] at hc3
    rw [hL4, hR4, mul_zero, zero_add] at hc4
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc3).resolve_right (hpos₁ u3).ne'
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc4).resolve_right (hpos₁ u4).ne'
    intro i; fin_cases i <;> assumption
  have hmult_ge : 2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ := by
    have hsub : Submodule.span ℝ (Set.range ![fL, fR]) ≤
        weightedEigenspace figOneGraph figOneBoundary ω μ_f ν_f lam₁ :=
      Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    have hfr := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hli, Fintype.card_fin, ← weightedMultiplicity_def] at hfr
  have hm_card : (Finset.univ.filter fun i : Fin r ↦
      weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f i.1 = lam₁).card ≥ 2 := by
    have hm : weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ =
        (Finset.univ.filter fun i : Fin r ↦
          weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f i.1 = lam₁).card +
          Module.finrank ℝ (degenerateKer figOneGraph figOneBoundary ω μ_f ν_f) := by
      simpa [μ_f, ν_f, lam₁] using hmult lam₁
    rw [hker, finrank_bot, add_zero] at hm
    change 2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ at hmult_ge
    omega
  have h01_eq : weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 1 = lam₁ := by
    have hi0 : (⟨0, by omega⟩ : Fin r) ∈ Finset.univ.filter fun i : Fin r ↦
        weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f i.1 = lam₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam₁_0.symm⟩
    have hex_gt : ∃ j ∈ Finset.univ.filter (fun i : Fin r ↦
        weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f i.1 = lam₁), j ≠ ⟨0, by omega⟩ :=
      Finset.exists_mem_ne hm_card ⟨0, by omega⟩
    obtain ⟨j, hj_mem, hj_ne⟩ := hex_gt
    have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0)
    have hle1 : lam₁ ≤ weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 1 :=
      hlam₁_0 ▸ hφ_mono (show (⟨0, by omega⟩ : Fin r) ≤ ⟨1, by omega⟩ by simp [Fin.le_def])
    have hle2 : weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f 1 ≤
        weightedEigenvalue figOneGraph figOneBoundary ω μ_f ν_f j.1 :=
      hφ_mono (show (⟨1, by omega⟩ : Fin r) ≤ j by simpa [Fin.le_def] using hj_pos)
    rw [(Finset.mem_filter.mp hj_mem).2] at hle2
    exact le_antisymm hle2 hle1
  obtain ⟨hm_pos, hm_neg⟩ := morseIndex_pRayleigh_of_minimal_index (k₀ := 0) hω.symm hp heig₁
    (by rw [hW]; decide) (hφ_spec ⟨0, by omega⟩).2.1 hlam₁_0
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  refine ⟨hker, by rw [hW]; decide, (hφ_spec ⟨1, by omega⟩).2.1, h01_eq.symm, hmult_ge, hm_pos,
    by rw [hm_pos]; decide, ?_⟩
  have hle_m : weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ ≤ 6 := by
    rw [weightedMultiplicity_def, ← hcard, ← Module.finrank_pi (R := ℝ)]
    exact Submodule.finrank_le _
  change TauCeti.morseIndex (-pRayleigh figOneGraph figOneBoundary ω 3) f₁ =
    Fintype.card (InternalNode figOneBoundary) - 0 -
      weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ at hm_neg
  have hmi_eq :
      (TauCeti.morseIndex (-pRayleigh figOneGraph figOneBoundary ω 3) f₁ : ℤ) =
        6 - (weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ : ℤ) := by
    have hm_neg_s :
        TauCeti.morseIndex (-pRayleigh figOneGraph figOneBoundary ω 3) f₁ =
          6 - weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ := by
      simpa [hcard, μ_f, ν_f, lam₁] using hm_neg
    rw [hm_neg_s]
    omega
  rw [hmi_eq, hcard]
  have hmult_ge' : 2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ := hmult_ge
  change (6 : ℤ) - (weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ : ℤ) ≠
    (6 : ℤ) - 1 - (weightedMultiplicity figOneGraph figOneBoundary ω μ_f ν_f lam₁ : ℤ)
  omega

end ErrataCounterexamples

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `P_3` (`Fin 3`, `B = {0}`, `ω = 1`, `p = 3`) verifying that all
hypotheses of `thm_1st_pp_characterization_as_crtcl_point` and `thm_saddle_point_1st_pp_eigenpair`
hold simultaneously. -/
theorem exists_fin_three_p3_first_eigenpair_saddle_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (B : Set (Fin 3))
      (_ : Fintype (InternalNode B)) (ω : Fin 3 → Fin 3 → ℝ) (p : ℝ),
      G.Connected ∧ B.Nonempty ∧ IsDirichletConnected G B ∧ HasBoundaryEdge G B ∧
        G.IsPosEdgeWeight ω ∧ 2 < p ∧
        IsPosNodeWeight B (optNodeWeight G B ω p) ∧
        IsNonnegEdgeMeasure G (optEdgeWeight G B ω p) ∧
        energyFunctionalEReal G B ω p 0 (optEdgeWeight G B ω p) (optNodeWeight G B ω p) =
          (((firstPLaplacianEigenvalue G B ω p) ^ (-2 / p) : ℝ) : EReal) ∧
        IsPLaplacianEigenpair G B ω p
          ((weightedEigenvalue G B ω (optEdgeWeight G B ω p) (optNodeWeight G B ω p) 0) ^ (p / 2))
          (firstPLaplacianEigenfunction G B ω p) := by
  classical
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
  let B : Set (Fin 3) := {0}; let ω : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1; let p : ℝ := 3
  have h01 : G.Adj 0 1 :=
    (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have h12 : G.Adj 1 2 :=
    (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hG_conn : G.Connected := Connected.mk (nonempty := ⟨0⟩) fun a b ↦ by
    have h0 : ∀ x : Fin 3, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (h0 a).symm.trans (h0 b)
  have hconn : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr <|
    Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by simp [B]⟩⟩) fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have h12' : (G.induce Bᶜ).Adj ⟨1, by simp [B]⟩ ⟨2, by simp [B]⟩ := h12
      have h1 : ∀ x : InternalNode B, (G.induce Bᶜ).Reachable ⟨1, by simp [B]⟩ x :=
        fun ⟨x, hx⟩ ↦ by
          fin_cases x
          · exact absurd (by simp [B]) hx
          · exact Reachable.refl _
          · exact h12'.reachable
      exact (h1 ⟨a, ha⟩).symm.trans (h1 ⟨b, hb⟩)
  have hbd : HasBoundaryEdge G B := hasBoundaryEdge_of_connected hG_conn hconn ⟨0, rfl⟩
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hp : 2 < p := by norm_num [p]
  obtain ⟨hpos_ν, _, _, _, _, _, _⟩ :=
    thm_1st_pp_characterization_as_crtcl_point G B hω hconn hbd hp
  obtain ⟨⟨hμ_nn, _⟩, _, _, hval, _, _, _, _, heig⟩ :=
    thm_saddle_point_1st_pp_eigenpair G B hω hconn hbd hp
  exact ⟨G, inferInstance, B, inferInstance, ω, p, hG_conn, ⟨0, rfl⟩, hconn, hbd, hω, hp,
    hpos_ν, hμ_nn, hval, heig⟩

/-- Joint non-vacuity witness on `K_2` (`Fin 2`, `B = {0}`, `ω = 1`, `p = 3`, `μ = 1`, `ν = 1`,
`k₀ = 0`) verifying that all hypotheses of `smooth_saddle_point_isPLaplacianEigenpair` and
`smooth_saddle_point_morseIndex` hold simultaneously. -/
theorem exists_fin_two_smooth_saddle_morse_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Set (Fin 2))
      (_ : Fintype (InternalNode B)) (ω : Fin 2 → Fin 2 → ℝ) (p : ℝ) (k₀ : ℕ)
      (μ₀ : G.edgeSet → ℝ) (ν₀ : InternalNode B → ℝ) (f₀ : InternalNode B → ℝ),
      G.Connected ∧ B.Nonempty ∧ IsDirichletConnected G B ∧ HasBoundaryEdge G B ∧
        G.IsPosEdgeWeight ω ∧ 2 < p ∧ IsNonnegEdgeMeasure G μ₀ ∧ IsNonnegNodeWeight B ν₀ ∧
        degenerateKer G B ω μ₀ ν₀ = ⊥ ∧ k₀ < Fintype.card (InternalNode B) ∧
        resolventEigenvalue G B ω μ₀ ν₀ k₀ < 1 ∧ 0 < weightedEigenvalue G B ω μ₀ ν₀ k₀ ∧
        DifferentiableWithinAt ℝ
          (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k₀ q.1 q.2)
          {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀) ∧
        IsLocalMinOn (fun μ ↦ energyFunctional G B ω p k₀ μ ν₀) {μ | IsNonnegEdgeMeasure G μ} μ₀ ∧
        IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p k₀ μ₀ ν) {ν | IsNonnegNodeWeight B ν} ν₀ ∧
        IsWeightedLaplacianEigenpair G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k₀) f₀ ∧
        weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k₀) = 1 ∧
        IsPLaplacianEigenpair G B ω p ((weightedEigenvalue G B ω μ₀ ν₀ k₀) ^ (p / 2)) f₀ ∧
        TauCeti.morseIndex (pRayleigh G B ω p) f₀ = k₀ ∧
        TauCeti.morseIndex (-pRayleigh G B ω p) f₀ = Fintype.card (InternalNode B) - (k₀ + 1) := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤; let B : Set (Fin 2) := {0}
  let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let p : ℝ := 3
  let u₁ : InternalNode B := ⟨1, by simp [B]⟩
  have hu_eq : ∀ u : InternalNode B, u = u₁ := fun ⟨u, hu⟩ ↦ by
    fin_cases u
    · exact absurd (by simp [B]) hu
    · rfl
  let μ₀ : G.edgeSet → ℝ := fun _ ↦ 1; let ν₀ : InternalNode B → ℝ := fun _ ↦ 1
  let f₀ : InternalNode B → ℝ := fun _ ↦ 1
  have hG_conn : G.Connected := Connected.mk (nonempty := ⟨0⟩) fun a b ↦
    if h : a = b then h ▸ Reachable.refl _ else Adj.reachable h
  have hconn : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr <|
    Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨u₁⟩) fun a b ↦ by
      rw [hu_eq a, hu_eq b]
  have hbd : HasBoundaryEdge G B := hasBoundaryEdge_of_connected hG_conn hconn ⟨0, rfl⟩
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hp : 2 < p := by norm_num [p]
  have hμ₀ : IsNonnegEdgeMeasure G μ₀ := (isNonnegEdgeMeasure_iff G μ₀).mpr fun _ ↦ zero_le_one
  have hν₀ : IsNonnegNodeWeight B ν₀ := (isNonnegNodeWeight_iff B ν₀).mpr fun _ ↦ zero_le_one
  have hker : degenerateKer G B ω μ₀ ν₀ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z hz ↦ funext fun u ↦
      by simpa [ν₀] using ((mem_degenerateKer_iff G B ω μ₀ ν₀ z).mp hz).2 u
  have hcard : Fintype.card (InternalNode B) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨u₁, hu_eq⟩
  have hk0 : (0 : ℕ) < Fintype.card (InternalNode B) := by rw [hcard]; exact zero_lt_one
  let e₀ : G.edgeSet := ⟨s(0, 1), G.mem_edgeSet.mpr (by decide)⟩
  have hsum_e : ∀ g : G.edgeSet → ℝ, ∑ e : G.edgeSet, g e = g e₀ := fun g ↦
    Finset.sum_eq_single e₀ (fun e _ he ↦ absurd (edge_eq_fin2 e) he)
      (fun h ↦ absurd (Finset.mem_univ e₀) h)
  have hsum_u : ∀ g : InternalNode B → ℝ, ∑ u : InternalNode B, g u = g u₁ := fun g ↦
    Finset.sum_eq_single u₁ (fun u _ hu ↦ absurd (hu_eq u) hu)
      (fun h ↦ absurd (Finset.mem_univ u₁) h)
  have hray_val : ∀ (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (g : InternalNode B → ℝ),
      g ≠ 0 → ν u₁ ≠ 0 → weightedRayleigh G B ω μ ν g = μ e₀ / ν u₁ := fun μ ν g hg hνu ↦ by
    have hgu : g u₁ ≠ 0 := fun h ↦ hg (funext fun u ↦ by rw [hu_eq u]; exact h)
    have hg2 : 0 < (g u₁) ^ 2 := sq_pos_of_ne_zero hgu
    rw [weightedRayleigh_def, weightedGradNormSq_def, weightedNodeNormSq_eq_sum, hsum_e, hsum_u,
      edgeGradAbs_mk_of_pos G B hω g (by decide), extendZero_apply_mem _ (rfl : (0 : Fin 2) ∈ B),
      extendZero_apply_notMem _ u₁.2, show (⟨1, u₁.2⟩ : InternalNode B) = u₁ from rfl]
    simp only [ω, one_mul, zero_sub, abs_neg, sq_abs]
    field_simp [hνu, hg2.ne']
  have heig_val : ∀ (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ),
      IsNonnegEdgeMeasure G μ → IsPosNodeWeight B ν →
      weightedEigenvalue G B ω μ ν 0 = μ e₀ / ν u₁ := fun μ ν hμ hνp ↦ by
    have hνn := hνp.isNonnegNodeWeight
    have hν_ne : ν ≠ 0 := fun h0 ↦ ((isPosNodeWeight_iff B ν).mp hνp u₁).ne' (congrFun h0 u₁)
    obtain ⟨g₀, _, hg₀_eig, hg₀_norm, hg₀_ray⟩ :=
      exists_minimizer_weightedEigenvalue_zero G B hω.symm hμ hνn hν_ne
    rw [← hg₀_ray, hray_val μ ν g₀ hg₀_eig.ne_zero ((isPosNodeWeight_iff B ν).mp hνp u₁).ne']
  have hν₀_pos : IsPosNodeWeight B ν₀ := (isPosNodeWeight_iff B ν₀).mpr fun _ ↦ zero_lt_one
  have hlam₀_val : weightedEigenvalue G B ω μ₀ ν₀ 0 = 1 := by
    rw [heig_val μ₀ ν₀ hμ₀ hν₀_pos]; norm_num [μ₀, ν₀]
  have hres0 : resolventEigenvalue G B ω μ₀ ν₀ 0 < 1 :=
    (weightedEigenvalueEReal_zero_eq_coe G B hω.symm hμ₀ hν₀
      (fun h0 ↦ one_ne_zero (congrFun h0 u₁))).2.1
  have hpos0 : 0 < weightedEigenvalue G B ω μ₀ ν₀ 0 := hlam₀_val ▸ zero_lt_one
  have hmult1 : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0) = 1 := by
    have hle : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0) ≤ 1 := by
      rw [weightedMultiplicity_def]
      calc Module.finrank ℝ (weightedEigenspace G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0))
          ≤ Module.finrank ℝ (InternalNode B → ℝ) := Submodule.finrank_le _
        _ = Fintype.card (InternalNode B) := Module.finrank_pi ℝ
        _ = 1 := hcard
    obtain ⟨g₀, _, hg₀_eig, _, _⟩ := exists_minimizer_weightedEigenvalue_zero G B hω.symm hμ₀ hν₀
      (fun h0 ↦ one_ne_zero (congrFun h0 u₁))
    have hpos_m : 0 < weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0) := by
      rw [weightedMultiplicity_def]
      have : Nontrivial (weightedEigenspace G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0)) :=
        ⟨⟨⟨g₀, (mem_weightedEigenspace_iff ..).mpr fun u ↦ by rw [hg₀_eig.eq u]⟩, 0,
          by simp [Subtype.ext_iff, hg₀_eig.ne_zero]⟩⟩
      exact Module.finrank_pos
    omega
  have hdiff := (differentiableWithinAt_energyFunctional_iff_simple G B hω.symm hp hμ₀ hν₀ hker
    hk0 hres0 hpos0).mpr hmult1
  have hmin : IsLocalMinOn (fun μ ↦ energyFunctional G B ω p 0 μ ν₀)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ := by
    have hopen_e : IsOpen {μ : G.edgeSet → ℝ | 0 < μ e₀} :=
      isOpen_lt continuous_const (continuous_apply e₀)
    have hmem_e : μ₀ ∈ {μ : G.edgeSet → ℝ | 0 < μ e₀} := by norm_num [μ₀]
    filter_upwards [nhdsWithin_le_nhds (hopen_e.mem_nhds hmem_e), self_mem_nhdsWithin] with
      μ ht_pos hμ
    change energyFunctional G B ω p 0 μ₀ ν₀ ≤ energyFunctional G B ω p 0 μ ν₀
    have hvalμ :
        energyFunctional G B ω p 0 μ ν₀ = (μ e₀)⁻¹ + (1 / 3) * (μ e₀) ^ (3 : ℝ) - 1 / 3 := by
      rw [energyFunctional_def, heig_val μ ν₀ hμ hν₀_pos,
        edgeMass_of_isNonnegEdgeMeasure p hμ, nodeMass_of_isNonnegNodeWeight B p hν₀, hsum_e,
        hsum_u]
      norm_num [ν₀, p]
    have hval₀ : energyFunctional G B ω p 0 μ₀ ν₀ = 1 := by
      rw [energyFunctional_def, hlam₀_val, edgeMass_of_isNonnegEdgeMeasure p hμ₀,
        nodeMass_of_isNonnegNodeWeight B p hν₀, hsum_e, hsum_u]
      norm_num [μ₀, ν₀, p]
    rw [hvalμ, hval₀]
    set t := μ e₀
    have h3 : t ^ (3 : ℝ) = t ^ 3 := Real.rpow_natCast t 3
    rw [h3]
    have hpos_num : 0 ≤ (t - 1) ^ 2 * (t ^ 2 + 2 * t + 3) / (3 * t) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by linarith)
    have hid : t⁻¹ + (1 / 3 : ℝ) * t ^ 3 - 1 / 3 - 1 =
        (t - 1) ^ 2 * (t ^ 2 + 2 * t + 3) / (3 * t) := by field_simp [ht_pos.ne']; ring
    linarith
  have hmax : IsLocalMaxOn (fun ν ↦ energyFunctional G B ω p 0 μ₀ ν)
      {ν | IsNonnegNodeWeight B ν} ν₀ := by
    have hopen : IsOpen {ν : InternalNode B → ℝ | IsPosNodeWeight B ν} :=
      (show {ν | IsPosNodeWeight B ν} = (Set.univ : Set (InternalNode B)).pi fun _ ↦ Set.Ioi 0 by
        ext ν; simp [isPosNodeWeight_iff]) ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
    have hmem_v : ν₀ ∈ {ν : InternalNode B → ℝ | IsPosNodeWeight B ν} := hν₀_pos
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem_v), self_mem_nhdsWithin] with
      ν hνp _
    have hνn := hνp.isNonnegNodeWeight
    have hvalν : energyFunctional G B ω p 0 μ₀ ν = ν u₁ + 1 / 3 - (1 / 3) * (ν u₁) ^ (3 : ℝ) := by
      rw [energyFunctional_def, heig_val μ₀ ν hμ₀ hνp,
        edgeMass_of_isNonnegEdgeMeasure p hμ₀, nodeMass_of_isNonnegNodeWeight B p hνn, hsum_e,
        hsum_u]
      norm_num [μ₀, p]
    have hval₀ : energyFunctional G B ω p 0 μ₀ ν₀ = 1 := by
      rw [energyFunctional_def, hlam₀_val, edgeMass_of_isNonnegEdgeMeasure p hμ₀,
        nodeMass_of_isNonnegNodeWeight B p hν₀, hsum_e, hsum_u]
      norm_num [μ₀, ν₀, p]
    rw [hvalν, hval₀]
    set s := ν u₁
    have hs : 0 < s := (isPosNodeWeight_iff B ν).mp hνp u₁
    have h3 : s ^ (3 : ℝ) = s ^ 3 := Real.rpow_natCast s 3
    rw [h3]
    nlinarith [sq_nonneg (s - 1), hs]
  have hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ 0) f₀ :=
    (isWeightedLaplacianEigenpair_iff G B ω μ₀ ν₀ _ f₀).mpr
      ⟨fun h0 ↦ one_ne_zero (congrFun h0 u₁), fun u ↦ by
        rw [hu_eq u, hlam₀_val, weightedLaplacian_def, Fin.sum_univ_two]
        simp [u₁, G, B, ω, μ₀, ν₀, f₀, extendZero_apply_mem, extendZero_apply_notMem]⟩
  obtain ⟨hm1, hm2⟩ := smooth_saddle_point_isPLaplacianEigenpair G B hω.symm hp hμ₀ hν₀ hker hk0
    hres0 hpos0 hdiff hmin hmax hf₀_eig
  obtain ⟨mi1, mi2⟩ := smooth_saddle_point_morseIndex G B hω.symm hp hμ₀ hν₀ hker hk0 hres0
    hpos0 hdiff hmin hmax hf₀_eig
  exact ⟨G, inferInstance, B, inferInstance, ω, p, 0, μ₀, ν₀, f₀, hG_conn, ⟨0, rfl⟩, hconn, hbd,
    hω, hp, hμ₀, hν₀, hker, hk0, hres0, hpos0, hdiff, hmin, hmax, hf₀_eig, hm1, hm2, mi1, mi2⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_07056
