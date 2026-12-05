/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01933.FiniteDefectISP
public import Papers.arxiv_2411_01933.NotMaximal
public import Papers.arxiv_2411_01933.StructureTheorem

import PaperLib.Analysis.Complex.HardySpace.BlaschkeSubspace

/-!
# Main Theorems and Finite-Defect Invariant Subspace Corollary

Introduction headline results (Section 1) of Bracci and Gallardo-Gutiérrez,
*Invariant subspaces for finite index shifts in Hardy spaces*, `arXiv:2411.01933`:

- `Papers.arxiv_2411_01933.shiftInvariant_iff_detSpace`: **Theorem 1.1** (`Thm:main-intro`),
  characterizing every nonzero closed $S$-invariant subspace of $\mathbb{H} = \bigoplus_{j=1}^d
  H^2(\mathbb{D})$ as $\phi(\mathcal{Q}_\varphi \cap \mathcal{Q}_0)$ or $\phi \mathcal{Q}_\varphi$
  for inner functions $\varphi, \phi$ and determinantal subspaces $\mathcal{Q}_\varphi$,
  $\mathcal{Q}_0$.
- `Papers.arxiv_2411_01933.exists_strictly_between_of_isShiftInvariant`: **Theorem 1.2**
  (`Thm:no-maximal-intro`), showing that no closed $S$-invariant subspace $N \subsetneq \mathbb{H}$
  with $\dim N^\perp \ge 2$ is maximal.
- `Papers.arxiv_2411_01933.exists_nontrivial_invariant_subspace_of_finite_defect`:
  **Corollary 1.3**, resolving the invariant subspace problem for contractions of finite defect
  $\delta(T) < \infty$ on any complex Hilbert space of dimension at least $2$.
- `Papers.arxiv_2411_01933.prop_4_2_case1_unshifted_counterexample`: concrete counterexample
  showing why the unshifted candidate $M = L_{\hat A, d}^{-1}(\varphi_1 H^2(\mathbb{D}))$ in Case 1
  of the proof of Proposition 4.2 can contain $e_j$ when $\varphi_1$ shares a factor with
  $\tilde\theta_j = \gcd(\varphi_A, I(\det \hat A^{J, S_j}))$, motivating the repaired construction
  $M = L_{\hat A, d}^{-1}(\tilde\theta_j \varphi_1 H^2(\mathbb{D}))$ used in `NotMaximal.lean`.
- Joint non-vacuity witnesses for the main theorems on genuine infinite-dimensional Hardy spaces.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Matrix MeasureTheory Metric Set Submodule TauCeti
open scoped ENNReal InnerProductSpace

/-! ### 1. Private helpers: zero-based determinantal witness, Blaschke factor at 0, scaling -/

private lemma exists_isDetSpaceZero {d : ℕ} (hd : 1 ≤ d) :
    ∃ Q₀ : Submodule ℂ (HardySum d), IsDetSpaceZero Q₀ := by
  let J0 : StrictlyInc 1 d :=
    OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ (⟨0, hd⟩ : Fin d)) (fun a b h ↦ by omega)
  let Q₀ : Submodule ℂ (HardySum d) :=
    (⊥ : Submodule ℂ TauCeti.HardySpace).comap (detOp (0 : MatrixHInfty 1 1) 0 J0).toLinearMap
  refine ⟨Q₀, ?_⟩
  rw [isDetSpaceZero_def]
  refine ⟨1, le_rfl, fun _ ↦ Q₀, fun _ ↦ ?_, ?_⟩
  · rw [isDetBrickZero_def]
    exact ⟨1, le_rfl, hd, 0, 0, J0, rfl⟩
  · ext F
    simp

private lemma isShiftInvariant_inf {d : ℕ} {M N : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (hN : IsShiftInvariant N) :
    IsShiftInvariant (M ⊓ N) := by
  rw [isShiftInvariant_iff] at hM hN ⊢
  refine ⟨?_, fun F hF ↦ ⟨hM.2 F hF.1, hN.2 F hF.2⟩⟩
  have heq : ((M ⊓ N : Submodule ℂ (HardySum d)) : Set (HardySum d)) =
      (M : Set (HardySum d)) ∩ (N : Set (HardySum d)) := rfl
  rw [heq]
  exact hM.1.inter hN.1

private lemma matrix_ne_zero_of_isBeurlingLaxMatrix {d : ℕ} {N : Submodule ℂ (HardySum d)}
    {A : MatrixHInfty d d} (hBL : IsBeurlingLaxMatrix N A) (hN_ne : N ≠ ⊥) :
    A ≠ 0 := by
  intro hA0
  apply hN_ne
  rw [(isBeurlingLaxMatrix_iff.mp hBL).2.2, hA0, rowSpanClosure_def]
  have hcl_bot : IsClosed ((⊥ : Submodule ℂ (HardySum d)) : Set (HardySum d)) := by
    change IsClosed ({0} : Set (HardySum d))
    exact isClosed_singleton
  refine le_antisymm ?_ bot_le
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl_bot
  rintro _ ⟨n, j, rfl⟩
  have hrow0 : matrixRow (0 : MatrixHInfty d d) j = 0 := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    rw [matrixRow_apply]
    simp
  rw [hrow0, map_zero]
  exact Submodule.zero_mem ⊥

private lemma mulOp_one_eq_id (d : ℕ) : mulOp d (1 : HInfty) = ContinuousLinearMap.id ℂ _ := by
  ext F k
  rw [mulOp_apply, ContinuousLinearMap.id_apply, analyticToeplitz_one, one_apply_eq_self]

private lemma innerRange_smul_circle_aux (u : Circle) (φ : HInfty) :
    innerRange ((u : ℂ) • φ) = innerRange φ := by
  ext f
  simp only [mem_innerRange_iff, analyticToeplitz_smul, smul_apply]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(u : ℂ) • g, by rw [map_smul]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨((u⁻¹ : Circle) : ℂ) • g, ?_⟩
    rw [map_smul, smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]

private lemma map_mulOp_smul_circle_aux {d : ℕ} (u : Circle) (M : Submodule ℂ (HardySum d)) :
    M.map (mulOp d ((u : ℂ) • (1 : HInfty))).toLinearMap = M := by
  ext F
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  have hmul_eq : ∀ G : HardySum d, mulOp d ((u : ℂ) • (1 : HInfty)) G = (u : ℂ) • G := fun G ↦ by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    rw [mulOp_apply, analyticToeplitz_smul, analyticToeplitz_one, smul_apply,
      one_apply_eq_self, WithLp.ofLp_smul, Pi.smul_apply]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rw [hmul_eq]
    exact M.smul_mem (u : ℂ) hG
  · intro hF
    refine ⟨((u⁻¹ : Circle) : ℂ) • F, M.smul_mem _ hF, ?_⟩
    rw [hmul_eq, smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]

/-- Single Blaschke factor vanishing at $0 \in \mathbb{D}$. -/
private noncomputable def blaschkeZero : HInfty :=
  Complex.hInftyBoundaryEquiv.symm
    ⟨TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ by norm_num),
      TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _⟩

private lemma blaschkeZero_boundary :
    (Complex.hInftyBoundaryEquiv blaschkeZero : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ by norm_num) := by
  simp [blaschkeZero]

private lemma isInnerElement_blaschkeZero : Complex.IsInnerElement blaschkeZero :=
  Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp
    (blaschkeZero_boundary.symm ▸ TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _)

private lemma blaschkeZero_ne_zero : blaschkeZero ≠ 0 := by
  have h := inner_pow_ne_zero isInnerElement_blaschkeZero 1
  rwa [pow_one] at h

private lemma one_not_mem_innerRange_blaschkeZero :
    hInftyToHardy (1 : HInfty) ∉ innerRange blaschkeZero := by
  intro hmem
  rw [innerRange_def, analyticToeplitz_def, blaschkeZero_boundary,
    TauCeti.mem_range_toeplitz_blaschkeBoundaryMultiplier_iff] at hmem
  have hcard : 0 < (Finset.univ.filter fun _ : Fin 1 ↦ (0 : ℂ) = 0).card := by simp
  have h0 := hmem 0 (by norm_num) 0 hcard
  rw [iteratedDeriv_zero, diskFunction_hInftyToHardy (1 : HInfty) (by norm_num),
    Complex.evalHInftyDisc_one_of_mem (by norm_num)] at h0
  exact one_ne_zero h0

private lemma isInvertibleInner_of_entry_one {d : ℕ} {A : MatrixHInfty d d}
    {j₀ k₀ : Fin d} (h1 : A j₀ k₀ = 1) :
    IsInvertibleInner (matrixInnerGcd A) := by
  have h1_ne : (1 : HInfty) ≠ 0 := by
    have h := inner_pow_ne_zero isInnerElement_one 1
    rwa [pow_one] at h
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 j₀) k₀
    rw [h1] at this
    exact h1_ne this
  have hgcd := isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA_ne)
  have hne1 : hInftyToHardy (1 : HInfty) ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp h1_ne
  have hdvd : InnerDivides (matrixInnerGcd A) (innerPart (hInftyToHardy (A j₀ k₀))) :=
    hgcd.2.1 ⟨(j₀, k₀), by rw [h1]; exact h1_ne⟩
  have h1_in : InnerDivides (innerPart (hInftyToHardy (1 : HInfty))) 1 := by
    rw [innerDivides_iff_mem_innerRange (isInnerElement_innerPart hne1) isInnerElement_one]
    exact (innerDivides_innerPart_iff hne1 (isInnerElement_innerPart hne1)).mp
      (InnerDivides.refl (isInnerElement_innerPart hne1))
  have hdvd1 : InnerDivides (matrixInnerGcd A) 1 := by
    rw [h1] at hdvd
    exact hdvd.trans h1_in
  have htop : innerRange (1 : HInfty) = ⊤ :=
    (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
  have hle : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ innerRange (matrixInnerGcd A) :=
    htop ▸ (innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one).mp hdvd1
  exact (isInvertibleInner_iff_innerRange_eq_top hgcd.1).mpr (top_le_iff.mp hle)

/-! ### 2. Theorem 1.1: Characterization of closed $S$-invariant subspaces -/

/-- **Theorem 1.1** (`Thm:main-intro`, `arXiv:2411.01933`): let $N \neq \{0\}$ be a closed subspace
of $\mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$ ($d \ge 1$). Then $N$ is $S$-invariant if and
only if there exist inner functions $\varphi, \phi \in H^\infty(\mathbb{D})$ and determinantal
subspaces $\mathcal{Q}_\varphi$ (based on $\varphi$) and $\mathcal{Q}_0$ (based on $0$) such that
either $N = \phi(\mathcal{Q}_\varphi \cap \mathcal{Q}_0)$ or $N = \phi \mathcal{Q}_\varphi$. -/
theorem shiftInvariant_iff_detSpace {d : ℕ} (hd : 1 ≤ d) {N : Submodule ℂ (HardySum d)}
    (hN_cl : IsClosed (N : Set (HardySum d))) (hN_ne : N ≠ ⊥) :
    (∀ F ∈ N, shiftOp d F ∈ N) ↔
      ∃ (φ ψ : HInfty) (Qφ Q₀ : Submodule ℂ (HardySum d)),
        Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧
        IsDetSpace φ Qφ ∧ IsDetSpaceZero Q₀ ∧
        (N = (Qφ ⊓ Q₀).map (mulOp d ψ).toLinearMap ∨
          N = Qφ.map (mulOp d ψ).toLinearMap) := by
  constructor
  · intro hS
    have hN_inv : IsShiftInvariant N := isShiftInvariant_iff.mpr ⟨hN_cl, hS⟩
    obtain ⟨Q₀_wit, hQ₀_wit⟩ := exists_isDetSpaceZero hd
    by_cases htop : N = ⊤
    · refine ⟨1, 1, ⊤, Q₀_wit, isInnerElement_one, isInnerElement_one,
        isDetSpace_top_one hd, hQ₀_wit, Or.inr ?_⟩
      rw [htop, mulOp_one_eq_id]
      exact (Submodule.map_id ⊤).symm
    · obtain ⟨A, hBL⟩ := exists_isBeurlingLaxMatrix hN_inv
      have hA_ne : A ≠ 0 := matrix_ne_zero_of_isBeurlingLaxMatrix hBL hN_ne
      obtain ⟨k, hk_min, hA_rank⟩ := exists_hasMatrixRank A
      have hk_le : k ≤ d := by simpa using hk_min
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, hasMatrixRank_zero_iff] at hA_rank
        exact hA_ne hA_rank
      by_cases hkd : k = d
      · have hdet : A.det ≠ 0 :=
          (hasMatrixRank_eq_full_iff_det_ne_zero A).mp (hkd ▸ hA_rank)
        have hN_eq : N = subspaceNA A := structure_theorem_det_ne_zero hd hBL hdet
        refine ⟨detInnerPart A, matrixInnerGcd A,
          ⨅ j : Fin d, (innerRange (detInnerPart A)).comap
            (detOpFull (reducedMatrix A) j).toLinearMap,
          Q₀_wit, isInnerElement_detInnerPart hdet, isInnerElement_matrixInnerGcd A,
          isDetSpace_subspaceNA_unscaled hd A, hQ₀_wit,
          Or.inr (hN_eq.trans (subspaceNA_def A))⟩
      · have hk1 : 1 ≤ k := by omega
        have hk_lt : k < d := by omega
        obtain ⟨J, hJ⟩ := exists_isGoodMultiIndex hA_rank
        have hN_eq : N = subspaceNAJ A J :=
          structure_theorem_det_eq_zero hk1 hk_lt hBL hA_rank hJ
        refine ⟨goodMinorGcd A J, matrixInnerGcd A,
          ⨅ S : {S // S ∈ goodRowSet A J}, ⨅ j : Fin k,
            (innerRange (goodMinorGcd A J)).comap
              (detOp ((reducedMatrix A).submatrix S.1 J) j J).toLinearMap,
          rankSubspace A k,
          isInnerElement_goodMinorGcd hJ, isInnerElement_matrixInnerGcd A,
          isDetSpace_subspaceNAJ_left hk1 hk_le hJ,
          isDetSpaceZero_rankSubspace hk1 hk_lt hA_rank,
          Or.inl (hN_eq.trans (subspaceNAJ_def A J))⟩
  · rintro ⟨φ, ψ, Qφ, Q₀, hφ, hψ, hQφ, hQ₀, hEq | hEq⟩
    · have hinv : IsShiftInvariant N := by
        rw [hEq]
        exact (isShiftInvariant_inf (isShiftInvariant_of_isDetSpace hφ hQφ)
          (isShiftInvariant_of_isDetSpaceZero hQ₀)).map_mulOp_of_isInner hψ
      exact (isShiftInvariant_iff.mp hinv).2
    · have hinv : IsShiftInvariant N := by
        rw [hEq]
        exact (isShiftInvariant_of_isDetSpace hφ hQφ).map_mulOp_of_isInner hψ
      exact (isShiftInvariant_iff.mp hinv).2

/-! ### 3. Theorem 1.2: No maximal $S$-invariant subspace of codimension $\ge 2$ -/

/-- **Theorem 1.2** (`Thm:no-maximal-intro`, `arXiv:2411.01933`): let $N \subsetneq \mathbb{H}$
be a closed $S$-invariant subspace with $\dim N^\perp \ge 2$. Then there exists a closed
$S$-invariant subspace $M \subsetneq \mathbb{H}$ such that $N \subsetneq M$. -/
theorem exists_strictly_between_of_isShiftInvariant {d : ℕ} (hd : 1 ≤ d)
    {N : Submodule ℂ (HardySum d)} (hN_inv : IsShiftInvariant N) (hN_lt : N < ⊤)
    (hdim : 2 ≤ Module.rank ℂ ↥Nᗮ) :
    ∃ M : Submodule ℂ (HardySum d), IsShiftInvariant M ∧ N < M ∧ M < ⊤ := by
  by_cases hN_bot : N = ⊥
  · -- When N = ⊥, take M = {F ∈ ℍ | F₀ ∈ blaschkeZero · H²(𝔻)}.
    let i0 : Fin d := ⟨0, hd⟩
    let M : Submodule ℂ (HardySum d) :=
      (innerRange blaschkeZero).comap
        (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) i0).toLinearMap
    have hM_inv : IsShiftInvariant M := by
      rw [isShiftInvariant_iff]
      refine ⟨(isClosed_innerRange isInnerElement_blaschkeZero).preimage
        (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) i0).continuous, fun F hF ↦ ?_⟩
      rw [Submodule.mem_comap] at hF ⊢
      change (shiftOp d F).ofLp i0 ∈ innerRange blaschkeZero
      rw [shiftOp_apply]
      exact hardyShift_mem_innerRange blaschkeZero hF
    have hbot_lt : (⊥ : Submodule ℂ (HardySum d)) < M := by
      refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
      have hmem : singleHardy d i0 (hInftyToHardy blaschkeZero) ∈ M := by
        rw [Submodule.mem_comap]
        change (singleHardy d i0 (hInftyToHardy blaschkeZero)).ofLp i0 ∈ innerRange blaschkeZero
        simp only [singleHardy_apply, ↓reduceIte, mem_innerRange_iff]
        exact ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def blaschkeZero).symm⟩
      rw [← hEq, Submodule.mem_bot] at hmem
      have h0 : hInftyToHardy blaschkeZero = 0 := by
        have := congrArg (fun F : HardySum d ↦ F.ofLp i0) hmem
        simpa [singleHardy_apply] using this
      exact blaschkeZero_ne_zero (hInftyToHardy_eq_zero_iff.mp h0)
    have hM_lt : M < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
      have hmem : eBasis d i0 ∈ M := htop ▸ Submodule.mem_top
      rw [Submodule.mem_comap] at hmem
      change (eBasis d i0).ofLp i0 ∈ innerRange blaschkeZero at hmem
      simp only [eBasis_apply, ↓reduceIte] at hmem
      rw [← hInftyToHardy_one] at hmem
      exact one_not_mem_innerRange_blaschkeZero hmem
    exact ⟨M, hM_inv, hN_bot ▸ hbot_lt, hM_lt⟩
  · -- When ⊥ < N < ⊤, apply Theorem 6.1 and Propositions 4.1 / 4.2.
    obtain ⟨A, hBL⟩ := exists_isBeurlingLaxMatrix hN_inv
    have hA_ne : A ≠ 0 := matrix_ne_zero_of_isBeurlingLaxMatrix hBL hN_bot
    obtain ⟨k, hk_min, hA_rank⟩ := exists_hasMatrixRank A
    have hk_le : k ≤ d := by simpa using hk_min
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, hasMatrixRank_zero_iff] at hA_rank
      exact hA_ne hA_rank
    by_cases hkd : k = d
    · have hdet : A.det ≠ 0 :=
        (hasMatrixRank_eq_full_iff_det_ne_zero A).mp (hkd ▸ hA_rank)
      have hN_eq : N = subspaceNA A := structure_theorem_det_ne_zero hd hBL hdet
      rw [hN_eq] at hdim ⊢
      exact exists_strictly_between_subspaceNA hd hdet hdim
    · have hk1 : 1 ≤ k := by omega
      have hk_lt : k < d := by omega
      obtain ⟨J, hJ⟩ := exists_isGoodMultiIndex hA_rank
      have hN_eq : N = subspaceNAJ A J :=
        structure_theorem_det_eq_zero hk1 hk_lt hBL hA_rank hJ
      rw [hN_eq]
      exact (exists_strictly_between_subspaceNAJ hk1 hk_lt hA_rank hJ).2

/-! ### 4. Corollary 1.3: Invariant Subspace Problem for contractions of finite defect -/

/-- **Corollary 1.3** (`arXiv:2411.01933`): let $H$ be a complex Hilbert space of dimension at
least $2$ (in particular, any separable Hilbert space of dimension $\ge 2$) and let
$T : H \to H$ be a contraction ($\|T\| \le 1$) with finite defect index
$\delta(T) = \dim \overline{(I - T^* T)H} < \infty$. Then there exists a nontrivial closed
$T$-invariant subspace $\{0\} \subsetneq M \subsetneq H$. -/
theorem exists_nontrivial_invariant_subspace_of_finite_defect
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hdef : defectIndex T < Cardinal.aleph0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M :=
  exists_nontrivial_invariant_subspace_of_no_maximal hH hT hdef
    (fun _ hd _ hN hN_top hdim ↦
      exists_strictly_between_of_isShiftInvariant hd hN (lt_top_iff_ne_top.mpr hN_top) hdim)

/-! ### 5. Counterexample to the unshifted Case-1 candidate in the proof of Proposition 4.2 -/

/-- Counterexample for Case 1 of the proof of Proposition 4.2 (`arXiv:2411.01933`, lines 692–698):
for $d = 2$ and $A = \begin{pmatrix} b & 1 \\ 0 & b^3 \end{pmatrix}$ where $b$ is the Blaschke
factor vanishing at $0$, all hypotheses of Proposition 4.2 and the reduction
$\mathcal{N}_A = L_{\hat A, 2}^{-1}(\varphi_A H^2(\mathbb{D}))$ hold, $\varphi_1 = b$ is a
non-invertible proper inner divisor of $\theta_2 = \varphi_A / \gcd(\varphi_A, I(\det \hat A^{J,
S_2}))$, yet $\varphi_1$ and $I(\det \hat A^{J, S_2})$ are **not** coprime and
$e_2 \in L_{\hat A, 2}^{-1}(\varphi_1 H^2(\mathbb{D}))$.
Proposition 4.2 itself remains true and is proved in `NotMaximal.lean` using the shifted candidate
$M = L_{\hat A, d}^{-1}(\tilde\theta_j \varphi_1 H^2(\mathbb{D}))$. -/
theorem prop_4_2_case1_unshifted_counterexample :
    ∃ (A : MatrixHInfty 2 2) (θt θ φ₁ : HInfty),
      A.det ≠ 0 ∧
      subspaceNA A = (innerRange (detInnerPart A)).comap
        (detOpFull (reducedMatrix A) 1).toLinearMap ∧
      2 ≤ Module.rank ℂ ↥(subspaceNA A)ᗮ ∧
      (reducedMatrix A).adjugate 1 1 ≠ 0 ∧
      IsInnerGcd ![detInnerPart A, innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))] θt ∧
      Complex.IsInnerElement θ ∧
      detInnerPart A = θt * θ ∧
      2 ≤ Module.rank ℂ ↥(innerRange θ)ᗮ ∧
      Complex.IsInnerElement φ₁ ∧
      ¬ IsInvertibleInner φ₁ ∧
      InnerDivides φ₁ θ ∧
      ¬ InnerDivides θ φ₁ ∧
      ¬ AreCoprimeInner φ₁ (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) ∧
      eBasis 2 1 ∈ (innerRange φ₁).comap (detOpFull (reducedMatrix A) 1).toLinearMap := by
  let b : HInfty := blaschkeZero
  have hb_in : Complex.IsInnerElement b := isInnerElement_blaschkeZero
  have hb_not_inv : ¬ IsInvertibleInner b := fun hinv ↦
    one_not_mem_innerRange_blaschkeZero <|
      ((isInvertibleInner_iff_innerRange_eq_top hb_in).mp hinv) ▸ Submodule.mem_top
  let A : MatrixHInfty 2 2 := !![b, 1; 0, b ^ 3]
  have hdetA_eq : A.det = b ^ 4 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hdetA : A.det ≠ 0 := by
    rw [hdetA_eq]
    exact inner_pow_ne_zero hb_in 4
  have hgcd_inv : IsInvertibleInner (matrixInnerGcd A) :=
    isInvertibleInner_of_entry_one (j₀ := 0) (k₀ := 1) (by simp [A])
  rcases isInvertibleInner_iff.mp hgcd_inv with ⟨u₀, hu₀⟩
  have hred_eq : ∀ j k : Fin 2, reducedMatrix A j k = ((u₀⁻¹ : Circle) : ℂ) • A j k := by
    intro j k
    have hmul := matrix_eq_matrixInnerGcd_mul_reducedMatrix A j k
    rw [hu₀] at hmul
    have hmul' : A j k = (u₀ : ℂ) • reducedMatrix A j k := by
      simpa [smul_mul_assoc] using hmul
    rw [hmul', smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u₀), one_smul]
  let u : Circle := u₀⁻¹
  have hdet_red_eq : (reducedMatrix A).det = ((u * u : Circle) : ℂ) • b ^ 4 := by
    rw [Matrix.det_fin_two, hred_eq, hred_eq, hred_eq, hred_eq]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_zero, mul_zero, sub_zero, smul_mul_smul_comm, Circle.coe_mul]
    rw [show b * b ^ 3 = b ^ 4 by ring]
  have hb4_in : Complex.IsInnerElement (b ^ 4) := by
    have h1 := isInnerElement_mul hb_in hb_in
    have h2 := isInnerElement_mul h1 h1
    simpa [pow_succ, pow_zero, mul_assoc] using h2
  have hu2_in : Complex.IsInnerElement (((u * u : Circle) : ℂ) • b ^ 4) := by
    have h1 := IsInvertibleInner.isInnerElement (isInvertibleInner_iff.mpr ⟨u * u, rfl⟩)
    simpa [smul_mul_assoc] using isInnerElement_mul h1 hb4_in
  have hdet_red_ne : hInftyToHardy (reducedMatrix A).det ≠ 0 := by
    rw [hdet_red_eq]
    have h := inner_pow_ne_zero hu2_in 1
    rw [pow_one] at h
    exact mt hInftyToHardy_eq_zero_iff.mp h
  have hphiA_range : innerRange (detInnerPart A) = innerRange (b ^ 4) := by
    rw [detInnerPart_def]
    have h1 : InnerDivides (((u * u : Circle) : ℂ) • b ^ 4)
        (innerPart (hInftyToHardy (reducedMatrix A).det)) := by
      rw [innerDivides_innerPart_iff hdet_red_ne hu2_in, hdet_red_eq]
      exact mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def _).symm⟩
    have h2 : InnerDivides (innerPart (hInftyToHardy (reducedMatrix A).det))
        (((u * u : Circle) : ℂ) • b ^ 4) := by
      rw [innerDivides_iff_mem_innerRange (isInnerElement_innerPart hdet_red_ne) hu2_in,
        ← hdet_red_eq]
      exact (innerDivides_innerPart_iff hdet_red_ne (isInnerElement_innerPart hdet_red_ne)).mp
        (InnerDivides.refl (isInnerElement_innerPart hdet_red_ne))
    have hle1 := (innerDivides_iff_innerRange_le hu2_in
      (isInnerElement_innerPart hdet_red_ne)).mp h1
    have hle2 := (innerDivides_iff_innerRange_le
      (isInnerElement_innerPart hdet_red_ne) hu2_in).mp h2
    have heq := le_antisymm hle1 hle2
    rw [heq, innerRange_smul_circle_aux]
  have hadj00 : (reducedMatrix A).adjugate 0 0 = (u : ℂ) • b ^ 3 := by
    rw [Matrix.adjugate_fin_two]
    simpa [A, u] using hred_eq 1 1
  have hadj10 : (reducedMatrix A).adjugate 1 0 = 0 := by
    rw [Matrix.adjugate_fin_two]
    simpa [A, u] using hred_eq 1 0
  have hadj01 : (reducedMatrix A).adjugate 0 1 = (-(u : ℂ)) • (1 : HInfty) := by
    rw [Matrix.adjugate_fin_two]
    have h01 : reducedMatrix A 0 1 = (u : ℂ) • (1 : HInfty) := by
      simpa [A, u] using hred_eq 0 1
    simp [h01, neg_smul]
  have hadj11 : (reducedMatrix A).adjugate 1 1 = (u : ℂ) • b := by
    rw [Matrix.adjugate_fin_two]
    simpa [A, u] using hred_eq 0 0
  have hL0 : ∀ F : HardySum 2,
      detOpFull (reducedMatrix A) 0 F =
        (u : ℂ) • DeBrangesRovnyak.analyticToeplitz (b ^ 3) (F.ofLp 0) := by
    intro F
    rw [detOpFull_apply, Fin.sum_univ_two, hadj00, hadj10]
    simp [DeBrangesRovnyak.analyticToeplitz_smul]
  have hL1 : ∀ F : HardySum 2,
      detOpFull (reducedMatrix A) 1 F =
        (u : ℂ) • (DeBrangesRovnyak.analyticToeplitz b (F.ofLp 1) - F.ofLp 0) := by
    intro F
    rw [detOpFull_apply, Fin.sum_univ_two, hadj01, hadj11]
    simp only [analyticToeplitz_smul, analyticToeplitz_one, smul_apply, one_apply_eq_self]
    rw [neg_smul, smul_sub]
    abel
  have hsmul_mem : ∀ (V : Submodule ℂ TauCeti.HardySpace) (f : TauCeti.HardySpace),
      (u : ℂ) • f ∈ V ↔ f ∈ V := fun V f ↦
    ⟨fun h ↦ by
      have := V.smul_mem ((u⁻¹ : Circle) : ℂ) h
      rwa [smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_smul] at this,
    fun h ↦ V.smul_mem (u : ℂ) h⟩
  have hNA_eq : subspaceNA A = (innerRange (detInnerPart A)).comap
      (detOpFull (reducedMatrix A) 1).toLinearMap := by
    rw [subspaceNA_def, hu₀, map_mulOp_smul_circle_aux]
    refine le_antisymm (iInf_le _ 1) (le_iInf fun j ↦ ?_)
    fin_cases j
    · intro F hF
      rw [Submodule.mem_comap] at hF ⊢
      change detOpFull (reducedMatrix A) 0 F ∈ innerRange (detInnerPart A)
      change detOpFull (reducedMatrix A) 1 F ∈ innerRange (detInnerPart A) at hF
      rw [hL1, hsmul_mem, hphiA_range, mem_innerRange_iff] at hF
      rcases hF with ⟨g, hg⟩
      rw [hL0, hsmul_mem, hphiA_range, mem_innerRange_iff]
      refine ⟨F.ofLp 1 - DeBrangesRovnyak.analyticToeplitz (b ^ 3) g, ?_⟩
      have hf0 : F.ofLp 0 = DeBrangesRovnyak.analyticToeplitz b (F.ofLp 1) -
          DeBrangesRovnyak.analyticToeplitz (b ^ 4) g := by
        rw [hg]; abel
      rw [hf0, map_sub, map_sub, ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul,
        ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul,
        ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul]
      have h1 : b ^ 3 * b = b ^ 4 := by ring
      have h2 : b ^ 4 * b ^ 3 = b ^ 3 * b ^ 4 := by ring
      rw [h1, h2]
    · exact le_rfl
  -- Show dim (subspaceNA A)ᗮ ≥ 2 using the two vectors e₀ and (b · 1, 0).
  have hdim_ge : 2 ≤ Module.rank ℂ ↥(subspaceNA A)ᗮ := by
    have hcl : IsClosed (subspaceNA A : Set (HardySum 2)) :=
      (isShiftInvariant_iff.mp (isShiftInvariant_subspaceNA (by omega) hdetA)).1
    have : CompleteSpace ↥(subspaceNA A) := hcl.completeSpace_coe
    let P : HardySum 2 →L[ℂ] ↥(subspaceNA A)ᗮ := (subspaceNA A)ᗮ.orthogonalProjectionOnto
    let v₀ : HardySum 2 := eBasis 2 0
    let v₁ : HardySum 2 := singleHardy 2 0 (hInftyToHardy b)
    have hlin : LinearIndependent ℂ ![P v₀, P v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_mem : c 0 • v₀ + c 1 • v₁ ∈ subspaceNA A := by
        have hP0 : P (c 0 • v₀ + c 1 • v₁) = 0 := by
          rw [map_add, map_smul, map_smul]
          simpa [Fin.sum_univ_two] using hc
        have hmem_orth : c 0 • v₀ + c 1 • v₁ ∈ (subspaceNA A)ᗮᗮ :=
          (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := (subspaceNA A)ᗮ)).mp hP0
        rwa [Submodule.orthogonal_orthogonal] at hmem_orth
      rw [hNA_eq, Submodule.mem_comap] at hsum_mem
      have hsum_mem' : detOpFull (reducedMatrix A) 1 (c 0 • v₀ + c 1 • v₁) ∈
          innerRange (detInnerPart A) := hsum_mem
      rw [hL1, hsmul_mem, hphiA_range] at hsum_mem'
      have hcoord0 : (c 0 • v₀ + c 1 • v₁).ofLp 0 =
          c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b := by
        simp [v₀, v₁, eBasis_apply, singleHardy_apply, hInftyToHardy_one]
      have hcoord1 : (c 0 • v₀ + c 1 • v₁).ofLp 1 = 0 := by
        simp [v₀, v₁, eBasis_apply, singleHardy_apply]
      rw [hcoord0, hcoord1, map_zero, zero_sub] at hsum_mem'
      have hmem_pos : c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b ∈ innerRange (b ^ 4) := by
        simpa using (innerRange (b ^ 4)).neg_mem hsum_mem'
      rcases mem_innerRange_iff.mp hmem_pos with ⟨g, hg⟩
      have hb_dvd_b4 : InnerDivides b (b ^ 4) :=
        innerDivides_iff.mpr ⟨hb_in, hb4_in, b ^ 3,
          by simpa [pow_succ, pow_zero, mul_assoc] using
            isInnerElement_mul hb_in (isInnerElement_mul hb_in hb_in),
          by ring⟩
      have hc0 : c 0 = 0 := by
        by_contra hc0_ne
        have h1_mem : hInftyToHardy 1 ∈ innerRange b := by
          have hmem_b : c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b ∈ innerRange b :=
            (innerDivides_iff_innerRange_le hb_in hb4_in).mp hb_dvd_b4
              (mem_innerRange_iff.mpr ⟨g, hg⟩)
          have hterm1 : c 1 • hInftyToHardy b ∈ innerRange b :=
            (innerRange b).smul_mem (c 1)
              (mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def b).symm⟩)
          have hdiff := (innerRange b).sub_mem hmem_b hterm1
          rw [add_sub_cancel_right] at hdiff
          have hsc := (innerRange b).smul_mem (c 0)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at hsc
        exact one_not_mem_innerRange_blaschkeZero h1_mem
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hg
        by_contra hc1_ne
        have hcancel : DeBrangesRovnyak.analyticToeplitz (b ^ 3) g =
            c 1 • hInftyToHardy 1 := by
          apply (isometry_analyticToeplitz_of_isInner hb_in).injective
          rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul,
            show b * b ^ 3 = b ^ 4 by ring, hg, map_smul, ← hInftyToHardy_mul, mul_one]
        have h1_mem : hInftyToHardy 1 ∈ innerRange b := by
          have hmem_b3 : c 1 • hInftyToHardy 1 ∈ innerRange (b ^ 3) :=
            mem_innerRange_iff.mpr ⟨g, hcancel⟩
          have hb_dvd_b3 : InnerDivides b (b ^ 3) :=
            innerDivides_iff.mpr ⟨hb_in,
              by simpa [pow_succ, pow_zero, mul_assoc] using
                isInnerElement_mul hb_in (isInnerElement_mul hb_in hb_in),
              b ^ 2, by simpa [sq] using isInnerElement_mul hb_in hb_in, by ring⟩
          have hmem_b := (innerDivides_iff_innerRange_le hb_in
            (by simpa [pow_succ, pow_zero, mul_assoc] using
              isInnerElement_mul hb_in (isInnerElement_mul hb_in hb_in))).mp hb_dvd_b3 hmem_b3
          have hsc := (innerRange b).smul_mem (c 1)⁻¹ hmem_b
          rwa [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul] at hsc
        exact one_not_mem_innerRange_blaschkeZero h1_mem
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    have hcard := hlin.cardinal_lift_le_rank
    simpa using hcard
  -- Prove all Case-1 factorization and divisor hypotheses for θt = b, θ = w • b^3, φ₁ = b.
  have hadj11_ne_H : (reducedMatrix A).adjugate 1 1 ≠ 0 := by
    rw [hadj11]
    have hu_in := IsInvertibleInner.isInnerElement (isInvertibleInner_iff.mpr ⟨u, rfl⟩)
    have hub_in : Complex.IsInnerElement ((u : ℂ) • b) := by
      simpa [smul_mul_assoc] using isInnerElement_mul hu_in hb_in
    have h := inner_pow_ne_zero hub_in 1
    rwa [pow_one] at h
  have hadj11_ne : hInftyToHardy ((reducedMatrix A).adjugate 1 1) ≠ 0 :=
    mt hInftyToHardy_eq_zero_iff.mp hadj11_ne_H
  have hb_dvd_adj :
      InnerDivides b (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) := by
    rw [innerDivides_innerPart_iff hadj11_ne hb_in, hadj11, hInftyToHardy_smul]
    exact (innerRange b).smul_mem (u : ℂ)
      (mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def b).symm⟩)
  have hadj_dvd_b :
      InnerDivides (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) b := by
    rw [innerDivides_iff_mem_innerRange (isInnerElement_innerPart hadj11_ne) hb_in]
    have hmem_adj : hInftyToHardy ((reducedMatrix A).adjugate 1 1) ∈
        innerRange (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) :=
      (innerDivides_innerPart_iff hadj11_ne (isInnerElement_innerPart hadj11_ne)).mp
        (InnerDivides.refl (isInnerElement_innerPart hadj11_ne))
    have hmem_u : (u : ℂ) • hInftyToHardy b ∈
        innerRange (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) := by
      rwa [← hInftyToHardy_smul, ← hadj11]
    exact (hsmul_mem _ _).mp hmem_u
  have hphiA_in : Complex.IsInnerElement (detInnerPart A) := isInnerElement_detInnerPart hdetA
  have hphiA_eq_smul : ∃ w : Circle, detInnerPart A = (w : ℂ) • b ^ 4 := by
    have hd1 : InnerDivides (detInnerPart A) (b ^ 4) :=
      (innerDivides_iff_innerRange_le hphiA_in hb4_in).mpr hphiA_range.symm.le
    have hd2 : InnerDivides (b ^ 4) (detInnerPart A) :=
      (innerDivides_iff_innerRange_le hb4_in hphiA_in).mpr hphiA_range.le
    exact (innerDivides_antisymm_iff hb4_in hphiA_in).mp ⟨hd2, hd1⟩
  rcases hphiA_eq_smul with ⟨w, hw_eq⟩
  have hb3_in : Complex.IsInnerElement (b ^ 3) := by
    simpa [pow_succ, pow_zero, mul_assoc] using
      isInnerElement_mul hb_in (isInnerElement_mul hb_in hb_in)
  have hb2_in : Complex.IsInnerElement (b ^ 2) := by
    simpa [sq] using isInnerElement_mul hb_in hb_in
  let θ : HInfty := (w : ℂ) • b ^ 3
  have hθ_in : Complex.IsInnerElement θ := by
    have hw_in := IsInvertibleInner.isInnerElement (isInvertibleInner_iff.mpr ⟨w, rfl⟩)
    simpa [θ, smul_mul_assoc] using isInnerElement_mul hw_in hb3_in
  have hphiA_fac : detInnerPart A = b * θ := by
    rw [hw_eq, mul_smul_comm]
    congr 1
    ring
  have hgcd_θt :
      IsInnerGcd ![detInnerPart A, innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))]
        b := by
    rw [isInnerGcd_iff]
    refine ⟨hb_in, fun i ↦ ?_, fun ψ hψ ↦ (hψ 1).trans hadj_dvd_b⟩
    fin_cases i
    · exact innerDivides_iff.mpr ⟨hb_in, hphiA_in, θ, hθ_in, hphiA_fac⟩
    · exact hb_dvd_adj
  have hb_dvd_θ : InnerDivides b θ := by
    have hwb2_in : Complex.IsInnerElement ((w : ℂ) • b ^ 2) := by
      have hw_in := IsInvertibleInner.isInnerElement (isInvertibleInner_iff.mpr ⟨w, rfl⟩)
      simpa [smul_mul_assoc] using isInnerElement_mul hw_in hb2_in
    refine innerDivides_iff.mpr ⟨hb_in, hθ_in, (w : ℂ) • b ^ 2, hwb2_in, ?_⟩
    rw [mul_smul_comm]
    change (w : ℂ) • b ^ 3 = (w : ℂ) • (b * b ^ 2)
    congr 1
    ring
  have hθ_not_dvd_b : ¬ InnerDivides θ b := by
    intro hdvd
    have hle : innerRange b ≤ innerRange (b ^ 3) := by
      have h1 := (innerDivides_iff_innerRange_le hθ_in hb_in).mp hdvd
      rwa [innerRange_smul_circle_aux] at h1
    have hmem : hInftyToHardy b ∈ innerRange (b ^ 3) :=
      hle (mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def b).symm⟩)
    rcases mem_innerRange_iff.mp hmem with ⟨g, hg⟩
    have h1_eq : DeBrangesRovnyak.analyticToeplitz (b ^ 2) g = hInftyToHardy 1 := by
      apply (isometry_analyticToeplitz_of_isInner hb_in).injective
      rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, show b * b ^ 2 = b ^ 3 by ring,
        hg, ← hInftyToHardy_mul, mul_one]
    have h1_mem : hInftyToHardy 1 ∈ innerRange b :=
      (innerDivides_iff_innerRange_le hb_in hb2_in).mp
        (innerDivides_iff.mpr ⟨hb_in, hb2_in, b, hb_in, by ring⟩)
        (mem_innerRange_iff.mpr ⟨g, h1_eq⟩)
    exact one_not_mem_innerRange_blaschkeZero h1_mem
  have hdim_θ : 2 ≤ Module.rank ℂ ↥(innerRange θ)ᗮ := by
    have : CompleteSpace ↥(innerRange θ) := (isClosed_innerRange hθ_in).completeSpace_coe
    let Pθ : TauCeti.HardySpace →L[ℂ] ↥(innerRange θ)ᗮ := (innerRange θ)ᗮ.orthogonalProjectionOnto
    have hlin : LinearIndependent ℂ ![Pθ (hInftyToHardy 1), Pθ (hInftyToHardy b)] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmem : c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b ∈ innerRange (b ^ 3) := by
        have hP0 : Pθ (c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b) = 0 := by
          rw [map_add, map_smul, map_smul]
          simpa [Fin.sum_univ_two] using hc
        have hmem_θ : c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b ∈ innerRange θ := by
          have hmem_orth :=
            (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := (innerRange θ)ᗮ)).mp hP0
          rwa [Submodule.orthogonal_orthogonal] at hmem_orth
        rwa [innerRange_smul_circle_aux] at hmem_θ
      rcases mem_innerRange_iff.mp hmem with ⟨g, hg⟩
      have hb_dvd_b3 : InnerDivides b (b ^ 3) :=
        innerDivides_iff.mpr ⟨hb_in, hb3_in, b ^ 2, hb2_in, by ring⟩
      have hc0 : c 0 = 0 := by
        by_contra hc0_ne
        have hmem_b : c 0 • hInftyToHardy 1 + c 1 • hInftyToHardy b ∈ innerRange b :=
          (innerDivides_iff_innerRange_le hb_in hb3_in).mp hb_dvd_b3
            (mem_innerRange_iff.mpr ⟨g, hg⟩)
        have hterm1 : c 1 • hInftyToHardy b ∈ innerRange b :=
          (innerRange b).smul_mem (c 1)
            (mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def b).symm⟩)
        have hdiff := (innerRange b).sub_mem hmem_b hterm1
        rw [add_sub_cancel_right] at hdiff
        have hsc := (innerRange b).smul_mem (c 0)⁻¹ hdiff
        rw [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at hsc
        exact one_not_mem_innerRange_blaschkeZero hsc
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hg
        by_contra hc1_ne
        have hcancel : DeBrangesRovnyak.analyticToeplitz (b ^ 2) g = c 1 • hInftyToHardy 1 := by
          apply (isometry_analyticToeplitz_of_isInner hb_in).injective
          rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul,
            show b * b ^ 2 = b ^ 3 by ring, hg, map_smul, ← hInftyToHardy_mul, mul_one]
        have hmem_b : c 1 • hInftyToHardy 1 ∈ innerRange b :=
          (innerDivides_iff_innerRange_le hb_in hb2_in).mp
            (innerDivides_iff.mpr ⟨hb_in, hb2_in, b, hb_in, by ring⟩)
            (mem_innerRange_iff.mpr ⟨g, hcancel⟩)
        have hsc := (innerRange b).smul_mem (c 1)⁻¹ hmem_b
        rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul] at hsc
        exact one_not_mem_innerRange_blaschkeZero hsc
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    have hcard := hlin.cardinal_lift_le_rank
    simpa using hcard
  -- Show b and innerPart(adjugate 1 1) are NOT coprime (both divisible by b).
  have hnot_cop :
      ¬ AreCoprimeInner b (innerPart (hInftyToHardy ((reducedMatrix A).adjugate 1 1))) := by
    intro hcop
    have hcop_gcd := (areCoprimeInner_iff.mp hcop).2.2
    have hb_dvd_1 : InnerDivides b 1 :=
      (isInnerGcd_iff.mp hcop_gcd).2.2 b fun i : Fin 2 ↦ by
        fin_cases i
        · exact InnerDivides.refl hb_in
        · exact hb_dvd_adj
    have htop : innerRange (1 : HInfty) = ⊤ :=
      (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
    have hle : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ innerRange b :=
      htop ▸ (innerDivides_iff_innerRange_le hb_in isInnerElement_one).mp hb_dvd_1
    exact hb_not_inv ((isInvertibleInner_iff_innerRange_eq_top hb_in).mpr (top_le_iff.mp hle))
  -- Show eBasis 2 1 ∈ L_{Â, 1}⁻¹(b H²).
  have he1_mem : eBasis 2 1 ∈ (innerRange b).comap (detOpFull (reducedMatrix A) 1).toLinearMap := by
    rw [Submodule.mem_comap]
    change detOpFull (reducedMatrix A) 1 (eBasis 2 1) ∈ innerRange b
    rw [hL1, hsmul_mem]
    have h0 : (eBasis 2 1).ofLp 0 = 0 := by simp [eBasis_apply]
    have h1 : (eBasis 2 1).ofLp 1 = TauCeti.hardyBasis 0 := by simp [eBasis_apply]
    rw [h0, h1, sub_zero, mem_innerRange_iff]
    exact ⟨TauCeti.hardyBasis 0, rfl⟩
  exact ⟨A, b, θ, b, hdetA, hNA_eq, hdim_ge, hadj11_ne_H, hgcd_θt, hθ_in, hphiA_fac, hdim_θ,
    hb_in, hb_not_inv, hb_dvd_θ, hθ_not_dvd_b, hnot_cop, he1_mem⟩

/-! ### 6. Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for **Theorem 1.1**, **Theorem 1.2**, and **Corollary 1.3**:
on the infinite-dimensional Hilbert space $\mathbb{H} = H^2(\mathbb{D}) \oplus H^2(\mathbb{D})$,
there exist a nonzero proper closed $S$-invariant subspace $N$ with $\dim N^\perp \ge 2$ (jointly
satisfying all hypotheses of Theorems 1.1 and 1.2) and a nonzero contraction $T$ of finite defect
index $\delta(T) < \aleph_0$ on a space of rank $\ge 2$ (jointly satisfying all hypotheses of
Corollary 1.3). -/
theorem nonvacuity_main_theorems :
    (∃ N : Submodule ℂ (HardySum 2),
      IsClosed (N : Set (HardySum 2)) ∧ N ≠ ⊥ ∧ N < ⊤ ∧
      (∀ F ∈ N, shiftOp 2 F ∈ N) ∧ 2 ≤ Module.rank ℂ ↥Nᗮ) ∧
    (2 ≤ Module.rank ℂ (HardySum 2) ∧
      ∃ T : HardySum 2 →L[ℂ] HardySum 2,
        ‖T‖ ≤ 1 ∧ defectIndex T < Cardinal.aleph0 ∧ T ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases prop_4_2_case1_unshifted_counterexample with ⟨A, _, _, _, hdetA, _, hdim, _⟩
    have hinv : IsShiftInvariant (subspaceNA A) := isShiftInvariant_subspaceNA (by omega) hdetA
    have hne_bot : subspaceNA A ≠ ⊥ := by
      intro hbot
      have hmem : mulOp 2 (matrixInnerGcd A * detInnerPart A) (eBasis 2 0) ∈ subspaceNA A := by
        rw [subspaceNA_def, mulOp_mul, ContinuousLinearMap.comp_apply]
        refine ⟨mulOp 2 (detInnerPart A) (eBasis 2 0), ?_, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_iInf]
        intro j
        rw [Submodule.mem_comap]
        change detOpFull (reducedMatrix A) j (mulOp 2 (detInnerPart A) (eBasis 2 0)) ∈
          innerRange (detInnerPart A)
        rw [detOpFull_def, detOp_mulOp, mem_innerRange_iff]
        exact ⟨detOp (reducedMatrix A) j (strictlyIncRefl 2) (eBasis 2 0), rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hprod_in : Complex.IsInnerElement (matrixInnerGcd A * detInnerPart A) :=
        isInnerElement_mul (isInnerElement_matrixInnerGcd A) (isInnerElement_detInnerPart hdetA)
      have he0 : eBasis 2 0 = 0 :=
        (isometry_mulOp_of_isInner 2 hprod_in).injective (hmem.trans (map_zero _).symm)
      have h0 : TauCeti.hardyBasis 0 = 0 := by
        have := congrArg (fun F : HardySum 2 ↦ F.ofLp 0) he0
        simp [eBasis_apply] at this
      exact (TauCeti.hardyBasis.orthonormal.ne_zero 0) h0
    have hlt_top : subspaceNA A < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
      rw [htop, Submodule.top_orthogonal_eq_bot, rank_subsingleton'] at hdim
      exact absurd hdim (by norm_num)
    exact ⟨subspaceNA A, (isShiftInvariant_iff.mp hinv).1, hne_bot, hlt_top,
      (isShiftInvariant_iff.mp hinv).2, hdim⟩
  · have hlin : LinearIndependent ℂ ![eBasis 2 0, eBasis 2 1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcoord := congrArg (fun F : HardySum 2 ↦ F.ofLp i) hc
      fin_cases i
      · have h0 : c 0 • TauCeti.hardyBasis 0 = 0 := by
          simpa [Fin.sum_univ_two, eBasis_apply] using hcoord
        exact (smul_eq_zero.mp h0).resolve_right (TauCeti.hardyBasis.orthonormal.ne_zero 0)
      · have h1 : c 1 • TauCeti.hardyBasis 0 = 0 := by
          simpa [Fin.sum_univ_two, eBasis_apply] using hcoord
        exact (smul_eq_zero.mp h1).resolve_right (TauCeti.hardyBasis.orthonormal.ne_zero 0)
    have hcard := hlin.cardinal_lift_le_rank
    simpa using hcard
  · refine ⟨shiftOp 2, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
      rw [norm_shiftOp_apply, one_mul]
    · let S_iso : HardySum 2 →ₗᵢ[ℂ] HardySum 2 :=
        { toLinearMap := (shiftOp 2).toLinearMap
          norm_map' := norm_shiftOp_apply 2 }
      have h0 : (1 : HardySum 2 →L[ℂ] HardySum 2) -
          ContinuousLinearMap.adjoint (shiftOp 2) ∘L shiftOp 2 = 0 := by
        apply ContinuousLinearMap.ext
        intro F
        apply ext_inner_left ℂ
        intro G
        change ⟪G, F - ContinuousLinearMap.adjoint (shiftOp 2) (shiftOp 2 F)⟫_ℂ = ⟪G, 0⟫_ℂ
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        have hinner : ⟪shiftOp 2 G, shiftOp 2 F⟫_ℂ = ⟪G, F⟫_ℂ := S_iso.inner_map_map G F
        rw [hinner, sub_self]
      have hbot : defectSubspace (shiftOp 2) = ⊥ := by
        rw [defectSubspace_def, h0]
        change (LinearMap.range (0 : HardySum 2 →ₗ[ℂ] HardySum 2)).topologicalClosure = ⊥
        simp
      rw [defectIndex_def, hbot, rank_subsingleton']
      exact Cardinal.aleph0_pos
    · intro h0
      have := norm_shiftOp_apply 2 (eBasis 2 0)
      rw [h0, zero_apply, norm_zero] at this
      have he_norm : ‖eBasis 2 0‖ = 1 := by
        rw [eBasis_def, (isometry_singleHardy 2 0).norm_map_of_map_zero (map_zero _),
          TauCeti.hardyBasis.orthonormal.1 0]
      linarith

end Papers.arxiv_2411_01933

end
