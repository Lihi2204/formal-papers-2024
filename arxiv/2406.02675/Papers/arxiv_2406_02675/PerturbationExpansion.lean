module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v3), https://arxiv.org/abs/2406.02675v3, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2406_02675.ClosedASEP

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Full $\epsilon \to 0$ Degenerate Perturbation Expansion and Closed ASEP Kernel Uniqueness

Complete $\epsilon \to 0$ degenerate perturbation theory (Theorem 1 with true $O(\epsilon)$
remainder and local uniqueness of the perturbed stationary state), kernel uniqueness of the
closed ASEP generator $M_0$ for all $q \ge 0$, full instantiations of Theorem 1 for the
homogeneous Sato--Nishinari conjecture (Corollary 1), the open ASEP (Section 4.1), and the open
ASEP with Langmuir kinetics (Section 4.2), together with the four-sector boundary desorption
formulas (Section 4, eq. (4.10)) from Masataka Watanabe, *On perturbation around closed exclusion
processes* (`arXiv:2406.02675v3`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2406_02675.ker_eq_span_of_isSectorStationaryFamily`,
  `Papers.arxiv_2406_02675.range_eq_leftOrth_of_ker_eq_span`,
  `Papers.arxiv_2406_02675.existsUnique_stationary_perturbedMarkov_isBigO`: characterization of
  $\ker M_0$ and $\mathrm{range}\,M_0$ and the full $\epsilon \to 0$ Theorem 1 establishing local
  existence, uniqueness, and the $O(\epsilon)$ asymptotic expansion of the perturbed stationary
  state $\lvert \tilde{S}(\epsilon) \rangle = \lvert S \rangle + O(\epsilon)$.
- `Papers.arxiv_2406_02675.ker_closedASEPGenerator_eq_span`: exact characterization of the
  stationary kernel of the closed ASEP generator $M_0$ for all $q \ge 0$ as the span of the
  Bethe-ansatz sector states $\lvert S_0 \rangle, \dots, \lvert S_L \rangle$.
- `Papers.arxiv_2406_02675.closedASEP_homogeneous_perturbed_stationary`,
  `Papers.arxiv_2406_02675.openASEP_perturbed_stationary`,
  `Papers.arxiv_2406_02675.openASEPLK_sectorDesorptionRate_pos`,
  `Papers.arxiv_2406_02675.openASEPLK_sectorWeight_nonneg`,
  `Papers.arxiv_2406_02675.openASEPLK_sum_sectorWeight_pos`,
  `Papers.arxiv_2406_02675.openASEPLK_perturbed_stationary`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_eq_sum_boundarySectorRate`,
  `Papers.arxiv_2406_02675.boundarySectorRate_closedASEP_openASEPLKBeta`: full $\epsilon \to 0$
  instantiations of Theorem 1 for homogeneous Langmuir kinetics (Corollary 1 / Sato--Nishinari
  conjecture), open ASEP, and open ASEP-LK, plus the four-sector boundary desorption formulas.

## Source correspondence

- `scipost.tex` (`arXiv:2406.02675v3`):
  - Section 2, eq. (2.9).
  - Section 3, Theorem 1, Corollary 1, eq. (3.1)–(3.24).
  - Section 4, eq. (4.10), Section 4.1 eq. (4.13)–(4.14), Section 4.2.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_02675

noncomputable section

/-! ### Part 1: Degenerate perturbation theory ($\epsilon \to 0$ expansion, Theorem 1) -/

private def sectorStatProj (L : ℕ) (S : ℕ → StateSpace L) : StateSpace L →ₗ[ℝ] StateSpace L where
  toFun ψ := ∑ N ∈ Finset.range (L + 1), stateInner (leftSectorVec L N) ψ • S N
  map_add' ψ₁ ψ₂ := by
    simp only [stateInner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [stateInner_smul_right, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

private theorem sectorStatProj_apply (L : ℕ) (S : ℕ → StateSpace L) (ψ : StateSpace L) :
    sectorStatProj L S ψ =
      ∑ N ∈ Finset.range (L + 1), stateInner (leftSectorVec L N) ψ • S N := rfl

private theorem stateInner_leftSectorVec_sectorStatProj {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) {N : ℕ} (hN : N ≤ L) (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) (sectorStatProj L S ψ) = stateInner (leftSectorVec L N) ψ := by
  rw [sectorStatProj_apply, stateInner_sum_right]
  have hmem : N ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
  rw [Finset.sum_eq_single N]
  · rw [stateInner_smul_right, hS.normalized N hN, mul_one]
  · intro K hK hKN
    rw [stateInner_smul_right,
      hS.stateInner_leftSectorVec_eq_ite (Nat.le_of_lt_succ (Finset.mem_range.mp hK)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hKN h.symm)), mul_zero]
  · intro hnot
    exact False.elim (hnot hmem)

private theorem sectorStatProj_S {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) {N : ℕ} (hN : N ≤ L) :
    sectorStatProj L S (S N) = S N := by
  rw [sectorStatProj_apply]
  have hmem : N ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
  rw [Finset.sum_eq_single N]
  · rw [hS.normalized N hN, one_smul]
  · intro K _ hKN
    rw [hS.stateInner_leftSectorVec_eq_ite hN,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hKN h)), zero_smul]
  · intro hnot
    exact False.elim (hnot hmem)

private theorem sectorStatProj_eq_zero_iff {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (ψ : StateSpace L) :
    sectorStatProj L S ψ = 0 ↔ ∀ N ≤ L, stateInner (leftSectorVec L N) ψ = 0 := by
  constructor
  · intro h0 N hN
    rw [← stateInner_leftSectorVec_sectorStatProj hS hN ψ, h0]
    simp [stateInner_def]
  · intro h0
    rw [sectorStatProj_apply]
    refine Finset.sum_eq_zero fun N hN ↦ ?_
    rw [h0 N (Nat.le_of_lt_succ (Finset.mem_range.mp hN)), zero_smul]

private theorem sectorStatProj_eq_self_of_mem_span {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) {ψ : StateSpace L}
    (hψ : ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1)) :
    sectorStatProj L S ψ = ψ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨N, rfl⟩
    exact sectorStatProj_S hS (Nat.le_of_lt_succ N.2)
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, hx]

private theorem sectorStatProj_mem_ker {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (ψ : StateSpace L) :
    sectorStatProj L S ψ ∈ LinearMap.ker M₀ := by
  rw [LinearMap.mem_ker, sectorStatProj_apply, map_sum]
  refine Finset.sum_eq_zero fun N hN ↦ ?_
  rw [map_smul, hS.stationary N (Nat.le_of_lt_succ (Finset.mem_range.mp hN)), smul_zero]

private theorem sectorStatProj_idem {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (ψ : StateSpace L) :
    sectorStatProj L S (sectorStatProj L S ψ) = sectorStatProj L S ψ := by
  conv_lhs => rw [sectorStatProj_apply]
  conv_rhs => rw [sectorStatProj_apply]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [stateInner_leftSectorVec_sectorStatProj hS (Nat.le_of_lt_succ (Finset.mem_range.mp hN))]

private theorem totalProb_sectorStatProj {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (ψ : StateSpace L) :
    totalProb (sectorStatProj L S ψ) = totalProb ψ := by
  rw [totalProb_eq_sum_stateInner_leftSectorVec, totalProb_eq_sum_stateInner_leftSectorVec]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  exact stateInner_leftSectorVec_sectorStatProj hS (Nat.le_of_lt_succ (Finset.mem_range.mp hN)) ψ

/-- Characterization of the stationary kernel $\ker M_0$ as the linear span of the $L + 1$
sector-stationary states $\lvert S_0 \rangle, \dots, \lvert S_L \rangle$. -/
theorem ker_eq_span_of_isSectorStationaryFamily {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S)
    (hker : ∀ ψ : StateSpace L, M₀ ψ = 0 →
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1)) :
    LinearMap.ker M₀ = Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1) := by
  refine le_antisymm ?_ ?_
  · intro ψ hψ
    exact hker ψ (LinearMap.mem_ker.mp hψ)
  · rw [Submodule.span_le]
    rintro _ ⟨N, rfl⟩
    exact LinearMap.mem_ker.mpr (hS.stationary N.1 (Nat.le_of_lt_succ N.2))

private theorem range_sectorStatProj_eq_ker {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S)
    (hker : ∀ ψ : StateSpace L, M₀ ψ = 0 →
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1)) :
    LinearMap.range (sectorStatProj L S) = LinearMap.ker M₀ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ψ, rfl⟩
    exact sectorStatProj_mem_ker hS ψ
  · intro ψ hψ
    refine ⟨ψ, sectorStatProj_eq_self_of_mem_span hS (hker ψ (LinearMap.mem_ker.mp hψ))⟩

private theorem ker_sectorStatProj_eq_range {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hM₀ : IsParticleConservingMarkov L M₀)
    (hS : IsSectorStationaryFamily L M₀ S)
    (hker : ∀ ψ : StateSpace L, M₀ ψ = 0 →
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1)) :
    LinearMap.ker (sectorStatProj L S) = LinearMap.range M₀ := by
  have hle : LinearMap.range M₀ ≤ LinearMap.ker (sectorStatProj L S) := by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, sectorStatProj_eq_zero_iff hS]
    intro N _
    exact hM₀.left_zero N ψ
  have hrkM := LinearMap.finrank_range_add_finrank_ker M₀
  have hrkP := LinearMap.finrank_range_add_finrank_ker (sectorStatProj L S)
  rw [range_sectorStatProj_eq_ker hS hker] at hrkP
  have hfin : Module.finrank ℝ (LinearMap.range M₀) =
      Module.finrank ℝ (LinearMap.ker (sectorStatProj L S)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Fredholm range characterization of $M_0$: a state vector $\varphi \in V$ lies in
$\mathrm{range}\,M_0$ if and only if $\langle L_N \vert \varphi \rangle = 0$ for all
$0 \le N \le L$. -/
theorem range_eq_leftOrth_of_ker_eq_span {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hM₀ : IsParticleConservingMarkov L M₀)
    (hS : IsSectorStationaryFamily L M₀ S)
    (hker : ∀ ψ : StateSpace L, M₀ ψ = 0 →
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1)) :
    ∀ φ : StateSpace L,
      (∀ N ≤ L, stateInner (leftSectorVec L N) φ = 0) ↔ φ ∈ LinearMap.range M₀ := by
  intro φ
  rw [← ker_sectorStatProj_eq_range hM₀ hS hker, LinearMap.mem_ker,
    sectorStatProj_eq_zero_iff hS]

private def oneAddInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) : E →L[ℝ] E :=
  ((Units.oneSub (-A) (by rw [norm_neg]; linarith : ‖-A‖ < 1))⁻¹).val

private theorem oneAddInv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) :
    (1 + A) * oneAddInv A hA = 1 := by
  simp [oneAddInv, Units.val_oneSub, sub_neg_eq_add]

private theorem mul_oneAddInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) :
    oneAddInv A hA * (1 + A) = 1 := by
  simp [oneAddInv, Units.val_oneSub, sub_neg_eq_add]

private theorem oneAddInv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) :
    ‖oneAddInv A hA‖ ≤ 2 := by
  set V := oneAddInv A hA
  have hmul : (1 + A) * V = 1 := oneAddInv_mul A hA
  have hV : V = 1 - A * V := by
    have hadd : V + A * V = 1 := by simpa [add_mul, one_mul] using hmul
    exact eq_sub_of_add_eq hadd
  have hle : ‖V‖ ≤ 1 + (1 / 2) * ‖V‖ := by
    calc
      ‖V‖ = ‖(1 : E →L[ℝ] E) - A * V‖ := by conv_lhs => rw [hV]
      _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖A * V‖ := norm_sub_le _ _
      _ ≤ 1 + ‖A‖ * ‖V‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le A V)
      _ ≤ 1 + (1 / 2) * ‖V‖ := by have := norm_nonneg V; nlinarith
  linarith

private theorem oneAddInv_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) (x y : E) :
    y + A y = x ↔ y = oneAddInv A hA x := by
  constructor
  · intro h
    have hleft : oneAddInv A hA (y + A y) = y :=
      congrArg (fun f : E →L[ℝ] E ↦ f y) (mul_oneAddInv A hA)
    rw [← h, hleft]
  · rintro rfl
    exact congrArg (fun f : E →L[ℝ] E ↦ f x) (oneAddInv_mul A hA)

/-- Full degenerate perturbation theory for perturbed closed exclusion processes (Theorem 1):
for sufficiently small $|\epsilon| > 0$, the perturbed Markov generator $M_0 + \epsilon H$
admits a unique normalized stationary state $\lvert \tilde{S}(\epsilon) \rangle$ with
$\mathrm{totalProb}\,\lvert \tilde{S}(\epsilon) \rangle = 1$, agreeing at $\epsilon = 0$ with
`leadingStationaryState L S α β` and satisfying
$\lvert \tilde{S}(\epsilon) \rangle - \lvert S \rangle = O(\epsilon)$ as $\epsilon \to 0$. -/
theorem existsUnique_stationary_perturbedMarkov_isBigO {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    {α β : Fin L → ℝ}
    (hM₀ : IsParticleConservingMarkov L M₀)
    (hS : IsSectorStationaryFamily L M₀ S)
    (hker : ∀ ψ : StateSpace L, M₀ ψ = 0 →
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ S N.1))
    (hB : ∀ i ∈ Finset.Icc 1 L, sectorDesorptionRate L S β i ≠ 0)
    (hsum : ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N ≠ 0) :
    ∃ (ε₀ : ℝ) (Stilde : ℝ → StateSpace L), 0 < ε₀ ∧
      Stilde 0 = leadingStationaryState L S α β ∧
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        perturbedMarkov L M₀ α β ε (Stilde ε) = 0 ∧
        totalProb (Stilde ε) = 1 ∧
        ∀ ψ : StateSpace L,
          perturbedMarkov L M₀ α β ε ψ = 0 → totalProb ψ = 1 → ψ = Stilde ε) ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun ε ↦ Stilde ε - leadingStationaryState L S α β) id := by
  let H : StateSpace L →ₗ[ℝ] StateSpace L := adDesorpGenerator L α β
  let P₀ : StateSpace L →ₗ[ℝ] StateSpace L := sectorStatProj L S
  let P₁ : StateSpace L →ₗ[ℝ] StateSpace L := LinearMap.id - P₀
  let K₀ : Submodule ℝ (StateSpace L) := LinearMap.ker M₀
  let K₁ : Submodule ℝ (StateSpace L) := LinearMap.range M₀
  let S₀ : StateSpace L := leadingStationaryState L S α β
  have hkerP₀ : LinearMap.ker P₀ = K₁ := ker_sectorStatProj_eq_range hM₀ hS hker
  have hP₀_mem : ∀ ψ : StateSpace L, P₀ ψ ∈ K₀ := sectorStatProj_mem_ker hS
  have hP₁_mem : ∀ ψ : StateSpace L, P₁ ψ ∈ K₁ := by
    intro ψ
    rw [← hkerP₀, LinearMap.mem_ker]
    change P₀ (ψ - P₀ ψ) = 0
    rw [map_sub, sectorStatProj_idem hS, sub_self]
  have hP₀_of_K₀ : ∀ ψ ∈ K₀, P₀ ψ = ψ := fun ψ hψ ↦
    sectorStatProj_eq_self_of_mem_span hS (hker ψ (LinearMap.mem_ker.mp hψ))
  have hP₀_of_K₁ : ∀ ψ ∈ K₁, P₀ ψ = 0 := fun ψ hψ ↦ by
    rw [← hkerP₀] at hψ; exact LinearMap.mem_ker.mp hψ
  have hP₁_of_K₁ : ∀ ψ ∈ K₁, P₁ ψ = ψ := fun ψ hψ ↦ by
    change ψ - P₀ ψ = ψ; rw [hP₀_of_K₁ ψ hψ, sub_zero]
  have htotalProb_K₁ : ∀ w ∈ K₁, totalProb w = 0 := by
    rintro _ ⟨φ, rfl⟩; exact hM₀.totalProb_eq_zero φ
  have hS₀_K₀ : S₀ ∈ K₀ := LinearMap.mem_ker.mpr (stationary_leadingStationaryState hS α β)
  have hS₀_prob : totalProb S₀ = 1 := totalProb_leadingStationaryState hS α β hsum
  have hP₀HS₀ : P₀ (H S₀) = 0 := by
    rw [sectorStatProj_eq_zero_iff hS]
    intro N hN
    exact stateInner_leftSectorVec_adDesorpGenerator_leadingStationaryState hS α β hB hN
  -- Restrict M₀ to an isomorphism eM₀ : K₁ ≃ₗ[ℝ] K₁
  let M₀_K₁ : K₁ →ₗ[ℝ] K₁ := M₀.codRestrict K₁ (fun ψ ↦ ⟨ψ, rfl⟩) |>.comp K₁.subtype
  have hM₀_K₁_inj : Function.Injective M₀_K₁ := by
    intro w₁ w₂ hw
    apply Subtype.ext
    have hsub : M₀ (w₁.1 - w₂.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hw
    have h0 : w₁.1 - w₂.1 = 0 := by
      rw [← hP₀_of_K₀ _ (LinearMap.mem_ker.mpr hsub), hP₀_of_K₁ _ (K₁.sub_mem w₁.2 w₂.2)]
    exact sub_eq_zero.mp h0
  let eM₀ : K₁ ≃ₗ[ℝ] K₁ :=
    LinearEquiv.ofBijective M₀_K₁ ⟨hM₀_K₁_inj, LinearMap.injective_iff_surjective.mp hM₀_K₁_inj⟩
  -- Subspace K₀Zero = {x ∈ K₀ | totalProb x = 0}
  let totalProbLin : StateSpace L →ₗ[ℝ] ℝ :=
    { toFun := totalProb
      map_add' := totalProb_add
      map_smul' := fun c ψ ↦ by simp [totalProb_smul] }
  let K₀Zero : Submodule ℝ (StateSpace L) := K₀ ⊓ LinearMap.ker totalProbLin
  have hP₀H_mem_K₀Zero : ∀ ψ : StateSpace L, P₀ (H ψ) ∈ K₀Zero := fun ψ ↦
    ⟨hP₀_mem (H ψ), by
      change totalProb (P₀ (H ψ)) = 0
      rw [totalProb_sectorStatProj hS, totalProb_adDesorpGenerator_eq_zero]⟩
  -- Restrict P₀ ∘ H to an isomorphism eH₀₀ : K₀Zero ≃ₗ[ℝ] K₀Zero
  let P₀H : StateSpace L →ₗ[ℝ] K₀Zero := (P₀.comp H).codRestrict K₀Zero hP₀H_mem_K₀Zero
  let H₀₀ : K₀Zero →ₗ[ℝ] K₀Zero := P₀H.comp K₀Zero.subtype
  have hH₀₀_inj : Function.Injective H₀₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hsec : ∀ N ≤ L, stateInner (leftSectorVec L N) (H x.1) = 0 :=
      (sectorStatProj_eq_zero_iff hS (H x.1)).mp (congrArg Subtype.val hx)
    let c : ℕ → ℝ := fun N ↦ stateInner (leftSectorVec L N) x.1
    have hx_eq : x.1 = ∑ N ∈ Finset.range (L + 1), c N • S N := by
      have h1 : P₀ x.1 = x.1 := hP₀_of_K₀ x.1 x.2.1
      rw [← h1]; rfl
    have hsec' : ∀ N ≤ L,
        stateInner (leftSectorVec L N)
          (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), c M • S M)) = 0 := by
      simpa [H, ← hx_eq] using hsec
    have hrec := (forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion hS α β c).mp hsec'
    have hc : ∀ N ∈ Finset.range (L + 1), c N = c 0 * sectorWeight L S α β N := fun N hN ↦
      eq_mul_sectorWeight_of_recursion hB hrec (Nat.le_of_lt_succ (Finset.mem_range.mp hN))
    have hprod0 : c 0 * ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N = 0 := by
      have hprob0 : totalProb x.1 = 0 := LinearMap.mem_ker.mp x.2.2
      rw [← hprob0, hx_eq, totalProb_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [hc N hN, totalProb_smul,
        hS.totalProb_eq_one (Nat.le_of_lt_succ (Finset.mem_range.mp hN)), mul_one]
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hprod0).resolve_right hsum
    rw [hx_eq]
    refine Finset.sum_eq_zero fun N hN ↦ ?_
    rw [hc N hN, hc0, zero_mul, zero_smul]
  let eH₀₀ : K₀Zero ≃ₗ[ℝ] K₀Zero :=
    LinearEquiv.ofBijective H₀₀ ⟨hH₀₀_inj, LinearMap.injective_iff_surjective.mp hH₀₀_inj⟩
  -- Continuous linear maps for the Schur complement
  let P₁H : StateSpace L →ₗ[ℝ] K₁ := (P₁.comp H).codRestrict K₁ (fun ψ ↦ hP₁_mem (H ψ))
  let F₁ : StateSpace L →L[ℝ] K₁ := (eM₀.symm.toLinearMap.comp P₁H).toContinuousLinearMap
  let T₁ : K₁ →L[ℝ] K₁ := F₁.comp K₁.subtypeL
  let G : K₁ →L[ℝ] K₀Zero := (P₀H.comp K₁.subtype).toContinuousLinearMap
  let eH₀₀Inv : K₀Zero →L[ℝ] K₀Zero := eH₀₀.symm.toLinearMap.toContinuousLinearMap
  let C₀ : ℝ := 2 * ‖eH₀₀Inv‖ * ‖G‖ * ‖F₁‖
  let D : ℝ := ‖T₁‖ + C₀ + 1
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hD_pos : 0 < D := by have := norm_nonneg T₁; linarith
  let ε₀ : ℝ := (2 * D)⁻¹
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr (by linarith)
  have hεD_lt : ∀ ε : ℝ, |ε| < ε₀ → |ε| * D < 1 / 2 := fun ε hε ↦ by
    have h1 : |ε| * (2 * D) < 1 := by
      calc |ε| * (2 * D) < ε₀ * (2 * D) := by nlinarith
        _ = 1 := inv_mul_cancel₀ (by linarith)
    linarith
  have hbound₁ : ∀ ε : ℝ, |ε| < ε₀ → ‖ε • T₁‖ ≤ 1 / 2 := fun ε hε ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have := hεD_lt ε hε
    have := abs_nonneg ε
    nlinarith
  let R : ∀ ε : ℝ, |ε| < ε₀ → (StateSpace L →L[ℝ] K₁) := fun ε hε ↦
    -(ε • (oneAddInv (ε • T₁) (hbound₁ ε hε)).comp F₁)
  have hR_norm : ∀ ε (hε : |ε| < ε₀), ‖R ε hε‖ ≤ 2 * ‖F₁‖ * |ε| := fun ε hε ↦ by
    calc
      ‖R ε hε‖ = |ε| * ‖(oneAddInv (ε • T₁) (hbound₁ ε hε)).comp F₁‖ := by
        simp [R, norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * (‖oneAddInv (ε • T₁) (hbound₁ ε hε)‖ * ‖F₁‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |ε| * (2 * ‖F₁‖) := by
        gcongr; exact oneAddInv_norm (ε • T₁) (hbound₁ ε hε)
      _ = 2 * ‖F₁‖ * |ε| := by ring
  let T₀ : ∀ ε : ℝ, |ε| < ε₀ → (K₀Zero →L[ℝ] K₀Zero) := fun ε hε ↦
    eH₀₀Inv.comp (G.comp ((R ε hε).comp K₀Zero.subtypeL))
  have hsub_norm : ‖K₀Zero.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
  have hT₀_norm : ∀ ε (hε : |ε| < ε₀), ‖T₀ ε hε‖ ≤ C₀ * |ε| := fun ε hε ↦ by
    have h1 : ‖T₀ ε hε‖ ≤ (‖eH₀₀Inv‖ * ‖G‖) * (‖R ε hε‖ * ‖K₀Zero.subtypeL‖) := by
      calc
        ‖T₀ ε hε‖ ≤ ‖eH₀₀Inv‖ * ‖G.comp ((R ε hε).comp K₀Zero.subtypeL)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖eH₀₀Inv‖ * (‖G‖ * ‖(R ε hε).comp K₀Zero.subtypeL‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖eH₀₀Inv‖ * (‖G‖ * (‖R ε hε‖ * ‖K₀Zero.subtypeL‖)) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = (‖eH₀₀Inv‖ * ‖G‖) * (‖R ε hε‖ * ‖K₀Zero.subtypeL‖) := by ring
    have hprod : ‖R ε hε‖ * ‖K₀Zero.subtypeL‖ ≤ (2 * ‖F₁‖ * |ε|) * 1 :=
      mul_le_mul (hR_norm ε hε) hsub_norm (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (norm_nonneg eH₀₀Inv) (norm_nonneg G))
    linarith [show (‖eH₀₀Inv‖ * ‖G‖) * ((2 * ‖F₁‖ * |ε|) * 1) = C₀ * |ε| by simp [C₀]; ring]
  have hbound₀ : ∀ ε (hε : |ε| < ε₀), ‖T₀ ε hε‖ ≤ 1 / 2 := fun ε hε ↦ by
    have := hεD_lt ε hε
    have := norm_nonneg T₁
    have := abs_nonneg ε
    linarith [hT₀_norm ε hε, show C₀ * |ε| ≤ D * |ε| by nlinarith]
  let δu : ∀ ε : ℝ, |ε| < ε₀ → K₀Zero := fun ε hε ↦
    -(oneAddInv (T₀ ε hε) (hbound₀ ε hε) (eH₀₀Inv (G (R ε hε S₀))))
  let Stilde : ℝ → StateSpace L := fun ε ↦
    if hε : |ε| < ε₀ then
      S₀ + (δu ε hε).1 + (R ε hε (S₀ + (δu ε hε).1)).1
    else S₀
  -- Equivalence for the K₁ equation
  have hK₁_iff : ∀ (ε : ℝ) (hε : |ε| < ε₀) (u : StateSpace L) (w : K₁),
      M₀ w.1 + ε • P₁ (H (u + w.1)) = 0 ↔ w = R ε hε u := by
    intro ε hε u w
    have h1 : M₀ w.1 + ε • P₁ (H (u + w.1)) = 0 ↔ eM₀ w + ε • P₁H (u + w.1) = 0 := by
      rw [Subtype.ext_iff, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero]
      rfl
    have h2 : eM₀ w + ε • P₁H (u + w.1) = 0 ↔ w + (ε • T₁) w = -(ε • F₁ u) := by
      have hsymm : eM₀ w + ε • P₁H (u + w.1) = 0 ↔
          eM₀.symm (eM₀ w + ε • P₁H (u + w.1)) = 0 :=
        ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eM₀.symm.injective (by rw [h, map_zero])⟩
      rw [hsymm, map_add, map_smul, eM₀.symm_apply_apply, map_add, map_add, smul_add]
      have hF : ∀ x, eM₀.symm (P₁H x) = F₁ x := fun _ ↦ rfl
      have hT : (ε • T₁) w = ε • F₁ w.1 := rfl
      rw [hF u, hF w.1, ← hT]
      constructor
      · intro h
        exact eq_neg_of_add_eq_zero_left (by rw [add_right_comm, add_assoc]; exact h)
      · intro h
        rw [← add_assoc, add_right_comm, h, neg_add_cancel]
    have hRapp : oneAddInv (ε • T₁) (hbound₁ ε hε) (-(ε • F₁ u)) = R ε hε u := by
      rw [map_neg, map_smul]; rfl
    rw [h1, h2, oneAddInv_eq_iff (ε • T₁) (hbound₁ ε hε), hRapp]
  -- Equivalence for the K₀Zero equation
  have hK₀_iff : ∀ (ε : ℝ) (hε : |ε| < ε₀) (d : K₀Zero),
      P₀ (H (S₀ + d.1 + (R ε hε (S₀ + d.1)).1)) = 0 ↔ d = δu ε hε := by
    intro ε hε d
    have hsplitH : P₀ (H (S₀ + d.1 + (R ε hε (S₀ + d.1)).1)) =
        (eH₀₀ d + G (R ε hε (S₀ + d.1))).1 := by
      change P₀ (H (S₀ + d.1 + (R ε hε (S₀ + d.1)).1)) =
        P₀ (H d.1) + P₀ (H (R ε hε (S₀ + d.1)).1)
      simp only [map_add, hP₀HS₀, zero_add]
    have h1 : P₀ (H (S₀ + d.1 + (R ε hε (S₀ + d.1)).1)) = 0 ↔
        eH₀₀ d + G (R ε hε (S₀ + d.1)) = 0 := by
      rw [hsplitH, Subtype.ext_iff, Submodule.coe_zero]
    have h2 : eH₀₀ d + G (R ε hε (S₀ + d.1)) = 0 ↔
        d + T₀ ε hε d = -(eH₀₀Inv (G (R ε hε S₀))) := by
      have hsymm : eH₀₀ d + G (R ε hε (S₀ + d.1)) = 0 ↔
          eH₀₀.symm (eH₀₀ d + G (R ε hε (S₀ + d.1))) = 0 :=
        ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eH₀₀.symm.injective (by rw [h, map_zero])⟩
      rw [hsymm, map_add, eH₀₀.symm_apply_apply, map_add, map_add, map_add]
      have hinv : ∀ z, eH₀₀.symm z = eH₀₀Inv z := fun _ ↦ rfl
      have hT : T₀ ε hε d = eH₀₀Inv (G (R ε hε d.1)) := rfl
      rw [hinv, hinv, ← hT]
      constructor
      · intro h
        exact eq_neg_of_add_eq_zero_left (by rw [add_right_comm, add_assoc]; exact h)
      · intro h
        rw [← add_assoc, add_right_comm, h, neg_add_cancel]
    have hδapp : oneAddInv (T₀ ε hε) (hbound₀ ε hε) (-(eH₀₀Inv (G (R ε hε S₀)))) = δu ε hε := by
      rw [map_neg]
    rw [h1, h2, oneAddInv_eq_iff (T₀ ε hε) (hbound₀ ε hε), hδapp]
  -- Assemble the theorem
  refine ⟨ε₀, Stilde, hε₀_pos, ?_, ?_, ?_⟩
  · -- Stilde 0 = S₀
    have h0 : |(0 : ℝ)| < ε₀ := by simpa using hε₀_pos
    have hR0 : R 0 h0 = 0 := by simp [R]
    have hδ0 : δu 0 h0 = 0 := by simp [δu, hR0]
    simp [Stilde, hδ0, hR0, S₀]
  · -- Existence and uniqueness for 0 < |ε| < ε₀
    intro ε hε_pos hε_lt
    have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
    have hStilde_eq : Stilde ε = S₀ + (δu ε hε_lt).1 + (R ε hε_lt (S₀ + (δu ε hε_lt).1)).1 := by
      simp [Stilde, hε_lt]
    have hstat : perturbedMarkov L M₀ α β ε (Stilde ε) = 0 := by
      have hP0eq : P₀ (perturbedMarkov L M₀ α β ε (Stilde ε)) = 0 := by
        rw [perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          hP₀_of_K₁ (M₀ (Stilde ε)) ⟨Stilde ε, rfl⟩, zero_add]
        have hker0 := (hK₀_iff ε hε_lt (δu ε hε_lt)).mpr rfl
        rw [hStilde_eq, hker0, smul_zero]
      have hP1eq : P₁ (perturbedMarkov L M₀ α β ε (Stilde ε)) = 0 := by
        rw [perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          hP₁_of_K₁ (M₀ (Stilde ε)) ⟨Stilde ε, rfl⟩, hStilde_eq]
        have hM₀u : M₀ (S₀ + (δu ε hε_lt).1) = 0 := by
          rw [map_add, LinearMap.mem_ker.mp hS₀_K₀, LinearMap.mem_ker.mp (δu ε hε_lt).2.1,
            add_zero]
        rw [map_add, hM₀u, zero_add]
        exact (hK₁_iff ε hε_lt (S₀ + (δu ε hε_lt).1)
          (R ε hε_lt (S₀ + (δu ε hε_lt).1))).mpr rfl
      have hdecomp : perturbedMarkov L M₀ α β ε (Stilde ε) =
          P₀ (perturbedMarkov L M₀ α β ε (Stilde ε)) +
            P₁ (perturbedMarkov L M₀ α β ε (Stilde ε)) := by
        simp [P₁]
      rw [hdecomp, hP0eq, hP1eq, add_zero]
    have hprob : totalProb (Stilde ε) = 1 := by
      have hδ_prob : totalProb (δu ε hε_lt).1 = 0 := (δu ε hε_lt).2.2
      rw [hStilde_eq, totalProb_add, totalProb_add, hS₀_prob, hδ_prob,
        htotalProb_K₁ _ (R ε hε_lt (S₀ + (δu ε hε_lt).1)).2, add_zero, add_zero]
    refine ⟨hstat, hprob, ?_⟩
    intro ψ hψ_stat hψ_prob
    let u : StateSpace L := P₀ ψ
    let w : K₁ := ⟨P₁ ψ, hP₁_mem ψ⟩
    have hψ_split : ψ = u + w.1 := by simp [u, w, P₁]
    have hu_K₀ : u ∈ K₀ := hP₀_mem ψ
    have hu_prob : totalProb u = 1 := by
      rw [← hψ_prob, hψ_split, totalProb_add, htotalProb_K₁ w.1 w.2, add_zero]
    let d : K₀Zero := ⟨u - S₀, ⟨K₀.sub_mem hu_K₀ hS₀_K₀, by
      change totalProb (u - S₀) = 0
      have : totalProb (u + (-1 : ℝ) • S₀) = 0 := by
        rw [totalProb_add, totalProb_smul, hu_prob, hS₀_prob]; ring
      simpa [sub_eq_add_neg] using this⟩⟩
    have hu_eq : u = S₀ + d.1 := by simp [d]
    have hw_eq : w = R ε hε_lt u := by
      rw [← hK₁_iff ε hε_lt u w]
      have hP1 := congrArg P₁ hψ_stat
      rw [map_zero, perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, hP₁_of_K₁ (M₀ ψ) ⟨ψ, rfl⟩, hψ_split, map_add,
        LinearMap.mem_ker.mp hu_K₀, zero_add] at hP1
      exact hP1
    have hd_eq : d = δu ε hε_lt := by
      rw [← hK₀_iff ε hε_lt d]
      have hP0 := congrArg P₀ hψ_stat
      rw [map_zero, perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, hP₀_of_K₁ (M₀ ψ) ⟨ψ, rfl⟩, zero_add] at hP0
      have hP0H : P₀ (H ψ) = 0 := (smul_eq_zero.mp hP0).resolve_left hε_ne
      rwa [hψ_split, hw_eq, hu_eq] at hP0H
    rw [hψ_split, hw_eq, hu_eq, hd_eq, hStilde_eq]
  · -- Big-O bound: ‖Stilde ε - S₀‖ ≤ C * |ε| for |ε| < ε₀
    let C₁ : ℝ := 2 * ‖F₁‖
    let C₂ : ℝ := 2 * ‖eH₀₀Inv‖ * ‖G‖ * C₁ * ‖S₀‖
    let C : ℝ := C₂ + C₁ * (‖S₀‖ + C₂ * ε₀)
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
    have hε_lt : |ε| < ε₀ := by simpa [Real.dist_eq] using hε
    have habs : 0 ≤ |ε| := abs_nonneg ε
    have hR : ‖R ε hε_lt‖ ≤ C₁ * |ε| := hR_norm ε hε_lt
    have hδ : ‖δu ε hε_lt‖ ≤ C₂ * |ε| := by
      have hRS₀ : ‖R ε hε_lt S₀‖ ≤ C₁ * |ε| * ‖S₀‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      have hGRS₀ : ‖eH₀₀Inv (G (R ε hε_lt S₀))‖ ≤ ‖eH₀₀Inv‖ * ‖G‖ * (C₁ * |ε| * ‖S₀‖) := by
        calc
          ‖eH₀₀Inv (G (R ε hε_lt S₀))‖ ≤ ‖eH₀₀Inv‖ * ‖G (R ε hε_lt S₀)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖eH₀₀Inv‖ * (‖G‖ * ‖R ε hε_lt S₀‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖eH₀₀Inv‖ * (‖G‖ * (C₁ * |ε| * ‖S₀‖)) := by gcongr
          _ = ‖eH₀₀Inv‖ * ‖G‖ * (C₁ * |ε| * ‖S₀‖) := by ring
      calc
        ‖δu ε hε_lt‖ =
            ‖oneAddInv (T₀ ε hε_lt) (hbound₀ ε hε_lt) (eH₀₀Inv (G (R ε hε_lt S₀)))‖ := by
          simp [δu]
        _ ≤ ‖oneAddInv (T₀ ε hε_lt) (hbound₀ ε hε_lt)‖ * ‖eH₀₀Inv (G (R ε hε_lt S₀))‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * (‖eH₀₀Inv‖ * ‖G‖ * (C₁ * |ε| * ‖S₀‖)) :=
          mul_le_mul (oneAddInv_norm _ _) hGRS₀ (norm_nonneg _) (by positivity)
        _ = C₂ * |ε| := by simp [C₂]; ring
    have hδ_le : ‖δu ε hε_lt‖ ≤ C₂ * ε₀ :=
      hδ.trans (mul_le_mul_of_nonneg_left hε_lt.le (by positivity))
    have hdiff : Stilde ε - S₀ = (δu ε hε_lt).1 + (R ε hε_lt (S₀ + (δu ε hε_lt).1)).1 := by
      simp [Stilde, hε_lt, add_assoc]
    rw [hdiff, id_eq, Real.norm_eq_abs]
    have hRval : ‖(R ε hε_lt (S₀ + (δu ε hε_lt).1)).1‖ ≤ C₁ * (‖S₀‖ + C₂ * ε₀) * |ε| := by
      change ‖R ε hε_lt (S₀ + (δu ε hε_lt).1)‖ ≤ _
      have hsum_norm : ‖S₀ + (δu ε hε_lt).1‖ ≤ ‖S₀‖ + C₂ * ε₀ :=
        (norm_add_le _ _).trans (by change ‖S₀‖ + ‖δu ε hε_lt‖ ≤ _; linarith)
      calc
        ‖R ε hε_lt (S₀ + (δu ε hε_lt).1)‖ ≤ ‖R ε hε_lt‖ * ‖S₀ + (δu ε hε_lt).1‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * |ε|) * (‖S₀‖ + C₂ * ε₀) :=
          mul_le_mul hR hsum_norm (norm_nonneg _) (by positivity)
        _ = C₁ * (‖S₀‖ + C₂ * ε₀) * |ε| := by ring
    calc
      ‖(δu ε hε_lt).1 + (R ε hε_lt (S₀ + (δu ε hε_lt).1)).1‖
        ≤ ‖(δu ε hε_lt).1‖ + ‖(R ε hε_lt (S₀ + (δu ε hε_lt).1)).1‖ := norm_add_le _ _
      _ = ‖δu ε hε_lt‖ + ‖(R ε hε_lt (S₀ + (δu ε hε_lt).1)).1‖ := rfl
      _ ≤ C₂ * |ε| + C₁ * (‖S₀‖ + C₂ * ε₀) * |ε| := add_le_add hδ hRval
      _ = C * |ε| := by simp [C]; ring

/-! ### Part 2: Uniqueness of sector stationary states for closed ASEP ($q \ge 0$) -/

private def rightStepConfig (L N : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L ↦ L - N ≤ i.1)

private theorem card_rightStepConfig {L N : ℕ} (hN : N ≤ L) :
    (rightStepConfig L N).card = N := by
  let emb : Fin N ↪ Fin L :=
    ⟨fun k ↦ ⟨L - N + k.1, by omega⟩, by
      intro a b h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)⟩
  have heq : rightStepConfig L N = Finset.univ.map emb := by
    ext i
    simp only [rightStepConfig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · intro hi
      refine ⟨⟨i.1 - (L - N), by omega⟩, ?_⟩
      ext
      change L - N + (i.1 - (L - N)) = i.1
      omega
    · rintro ⟨k, rfl⟩
      change L - N ≤ L - N + k.1
      omega
  rw [heq, Finset.card_map, Finset.card_fin]

private theorem rightStepConfig_mem_sectorFinset {L N : ℕ} (hN : N ≤ L) :
    rightStepConfig L N ∈ sectorFinset L N :=
  mem_sectorFinset.mpr (card_rightStepConfig hN)

private theorem asepExponent_rightStepConfig {L N : ℕ} (hN : N ≤ L) :
    asepExponent L (rightStepConfig L N) = 0 := by
  induction L generalizing N with
  | zero =>
    have h0 : N = 0 := by omega
    subst h0
    simp [rightStepConfig, asepExponent_def]
  | succ L ih =>
    cases N with
    | zero =>
      have hempty : rightStepConfig (L + 1) 0 = ∅ := by
        ext i; simp only [rightStepConfig, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.sub_zero, Finset.notMem_empty, iff_false]; omega
      rw [hempty]; simp [asepExponent_def]
    | succ N =>
      have hN' : N ≤ L := by omega
      have hstep : rightStepConfig (L + 1) (N + 1) =
          insert (Fin.last L) ((rightStepConfig L N).map Fin.castSuccEmb) := by
        ext x
        simp only [rightStepConfig, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
        induction x using Fin.lastCases with
        | last =>
          simp only [Fin.val_last, true_or, iff_true]; omega
        | cast i =>
          simp only [Fin.val_castSucc, Fin.castSucc_ne_last, false_or, Fin.castSucc_inj,
            exists_eq_right]
          omega
      rw [hstep, asepExponent_insert_last_map_castSuccEmb, ih hN']

private theorem asepExponent_le_sq (L : ℕ) (s : Finset (Fin L)) :
    asepExponent L s ≤ L * L := by
  rw [asepExponent_def]
  have h1 : (∑ i ∈ s, (L - 1 - i.1)) ≤ s.card * L := by
    calc
      ∑ i ∈ s, (L - 1 - i.1) ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i _ ↦ by omega
      _ = s.card * L := by simp
  have h2 : s.card * L ≤ L * L := Nat.mul_le_mul_right L (card_finset_le L s)
  omega

private theorem exists_bond_right_hop_of_ne_rightStepConfig {L N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) (hne : s ≠ rightStepConfig L N) :
    ∃ i : Fin (L - 1), bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s := by
  by_contra hno
  push Not at hno
  have hup : ∀ (a b : Fin L), a ∈ s → a.1 ≤ b.1 → b ∈ s := by
    intro a b ha hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : b = a := Fin.ext (by omega)
      rwa [this]
    | succ d ih =>
      have hb_lt : b.1 < L := b.2
      let prev : Fin L := ⟨a.1 + d, by omega⟩
      have hprev : prev ∈ s := ih prev (by dsimp [prev]; omega) rfl
      let idx : Fin (L - 1) := ⟨a.1 + d, by omega⟩
      have hleft : bondLeftSite L idx = prev := by ext; rfl
      have hright : bondRightSite L idx = b := by ext; change (a.1 + d) + 1 = b.1; omega
      rw [← hright]
      exact hno idx (hleft.symm ▸ hprev)
  apply hne
  have hcard : s.card = N := mem_sectorFinset.mp hs
  rcases s.eq_empty_or_nonempty with rfl | hne_s
  · simp only [Finset.card_empty] at hcard
    subst hcard
    ext i
    simp only [rightStepConfig, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, Nat.sub_zero, false_iff]
    omega
  · let m : Fin L := s.min' hne_s
    have hm_mem : m ∈ s := Finset.min'_mem s hne_s
    have hs_eq : s = Finset.univ.filter (fun i : Fin L ↦ m.1 ≤ i.1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ Finset.min'_le s i hi, fun hle ↦ hup m i hm_mem hle⟩
    have hm_card : (Finset.univ.filter (fun i : Fin L ↦ m.1 ≤ i.1)).card = L - m.1 := by
      have hL : L - (L - m.1) = m.1 := by omega
      have hcard' := card_rightStepConfig (L := L) (N := L - m.1) (by omega)
      simpa [rightStepConfig, hL] using hcard'
    have hm_val : m.1 = L - N := by
      have h1 : s.card = L - m.1 := by rw [hs_eq, hm_card]
      have hm_lt : m.1 < L := m.2
      omega
    rw [hs_eq, hm_val]
    rfl

private theorem card_insert_erase_bond {L : ℕ} {s : Finset (Fin L)} {u v : Fin L}
    (hu : u ∉ s) (hv : v ∈ s) :
    (insert u (s.erase v)).card = s.card := by
  have hu' : u ∉ s.erase v := fun h ↦ hu (Finset.mem_of_mem_erase h)
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [Finset.card_insert_of_notMem hu', Finset.card_erase_of_mem hv, Nat.sub_add_cancel hpos]

private theorem insert_erase_bond_inv {L : ℕ} {s : Finset (Fin L)} {u v : Fin L}
    (hu : u ∉ s) (hv : v ∈ s) :
    insert v ((insert u (s.erase v)).erase u) = s := by
  have hu' : u ∉ s.erase v := fun h ↦ hu (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hu', Finset.insert_erase hv]

private theorem asepExponent_pos_of_ne_rightStepConfig {L N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) (hne : s ≠ rightStepConfig L N) :
    1 ≤ asepExponent L s := by
  obtain ⟨i, hu, hv⟩ := exists_bond_right_hop_of_ne_rightStepConfig hs hne
  set u := bondLeftSite L i
  set v := bondRightSite L i
  have huv : u ≠ v := bondLeftSite_ne_bondRightSite L i
  let s' := insert v (s.erase u)
  have hu' : u ∉ s' := by simp [s', Finset.mem_insert, huv]
  have hv' : v ∈ s' := Finset.mem_insert_self v (s.erase u)
  have hs' : insert u (s'.erase v) = s := insert_erase_bond_inv hv hu
  have hexp := asepExponent_insert_erase_bond L i s' hu' hv'
  rw [hs'] at hexp
  omega

private theorem closedASEPGenerator_projSector (L : ℕ) (q : ℝ) (N : ℕ) (ψ : StateSpace L) :
    closedASEPGenerator L q (projSector L N ψ) = projSector L N (closedASEPGenerator L q ψ) := by
  have hsum := sum_projSector_eq_self L ψ
  conv_rhs => rw [← hsum, map_sum, map_sum]
  by_cases hN : N ≤ L
  · have hmem : N ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
    rw [Finset.sum_eq_single N]
    · exact (projSector_eq_self_of_mem
        (closedASEPGenerator_maps_sector L q N ⟨ψ, rfl⟩)).symm
    · intro M _ hMN
      exact projSector_eq_zero_of_mem_of_ne
        (closedASEPGenerator_maps_sector L q M ⟨ψ, rfl⟩) (Ne.symm hMN)
    · intro hnot; exact False.elim (hnot hmem)
  · have hproj0 : projSector L N ψ = 0 := by
      ext s
      simp only [projSector_apply, Pi.zero_apply]
      have hcard := card_finset_le L s
      split_ifs with h
      · omega
      · rfl
    rw [hproj0, map_zero]
    symm
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    have hML : M ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hM)
    exact projSector_eq_zero_of_mem_of_ne
      (closedASEPGenerator_maps_sector L q M ⟨ψ, rfl⟩) (by omega)

private theorem asepBond_dirichlet_form {L N : ℕ} {q : ℝ} (hq : 0 < q) (i : Fin (L - 1))
    (φ : StateSpace L) :
    (∑ s ∈ sectorFinset L N,
      (φ s / asepUnnormWeight L q s) * (-(asepBondOp L q i φ s))) =
      ∑ s ∈ (sectorFinset L N).filter
        (fun s ↦ bondLeftSite L i ∉ s ∧ bondRightSite L i ∈ s),
        q * asepUnnormWeight L q s *
          (φ s / asepUnnormWeight L q s -
            φ (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) /
              asepUnnormWeight L q
                (insert (bondLeftSite L i) (s.erase (bondRightSite L i)))) ^ 2 := by
  set u := bondLeftSite L i
  set v := bondRightSite L i
  have huv : u ≠ v := bondLeftSite_ne_bondRightSite L i
  have hw_pos : ∀ s : Finset (Fin L), 0 < asepUnnormWeight L q s := fun s ↦ by
    rw [asepUnnormWeight_def]; exact pow_pos hq _
  have hsplit :
      (∑ s ∈ sectorFinset L N,
        (φ s / asepUnnormWeight L q s) * (-(asepBondOp L q i φ s))) =
      (∑ s ∈ (sectorFinset L N).filter (fun s ↦ u ∉ s ∧ v ∈ s),
        (φ s / asepUnnormWeight L q s) * (q * φ s - φ (insert u (s.erase v)))) +
      (∑ t ∈ (sectorFinset L N).filter (fun t ↦ u ∈ t ∧ v ∉ t),
        (φ t / asepUnnormWeight L q t) * (φ t - q * φ (insert v (t.erase u)))) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [asepBondOp_apply]
    by_cases h1 : u ∉ s ∧ v ∈ s
    · simp only [u, v, h1.1, h1.2, not_false_eq_true, not_true_eq_false, and_self,
        ↓reduceIte, add_zero]; ring
    · by_cases h2 : u ∈ s ∧ v ∉ s
      · simp only [u, v, h2.1, h2.2, not_true_eq_false, not_false_eq_true, and_self,
          ↓reduceIte, zero_add]; ring
      · simp only [u, v, h1, h2, ↓reduceIte, neg_zero, mul_zero, add_zero]
  rw [hsplit]
  have hbij :
      (∑ t ∈ (sectorFinset L N).filter (fun t ↦ u ∈ t ∧ v ∉ t),
        (φ t / asepUnnormWeight L q t) * (φ t - q * φ (insert v (t.erase u)))) =
      ∑ s ∈ (sectorFinset L N).filter (fun s ↦ u ∉ s ∧ v ∈ s),
        (φ (insert u (s.erase v)) / asepUnnormWeight L q (insert u (s.erase v))) *
          (φ (insert u (s.erase v)) - q * φ s) := by
    refine Finset.sum_nbij' (fun t ↦ insert v (t.erase u)) (fun s ↦ insert u (s.erase v))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_sectorFinset] at ht ⊢
      refine ⟨(card_insert_erase_bond ht.2.2 ht.2.1).trans ht.1, ?_,
        Finset.mem_insert_self v (t.erase u)⟩
      simp [Finset.mem_insert, huv]
    · intro s hs
      simp only [Finset.mem_filter, mem_sectorFinset] at hs ⊢
      refine ⟨(card_insert_erase_bond hs.2.1 hs.2.2).trans hs.1,
        Finset.mem_insert_self u (s.erase v), ?_⟩
      simp [Finset.mem_insert, Ne.symm huv]
    · intro t ht
      simp only [Finset.mem_filter] at ht
      exact insert_erase_bond_inv ht.2.2 ht.2.1
    · intro s hs
      simp only [Finset.mem_filter] at hs
      exact insert_erase_bond_inv hs.2.1 hs.2.2
    · intro t ht
      simp only [Finset.mem_filter] at ht
      rw [insert_erase_bond_inv ht.2.2 ht.2.1]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  set s' := insert u (s.erase v)
  have hw_rel : asepUnnormWeight L q s' = q * asepUnnormWeight L q s :=
    asepUnnormWeight_insert_erase_bond L q i s hs.2.1 hs.2.2
  have hws : asepUnnormWeight L q s ≠ 0 := (hw_pos s).ne'
  have hqne : q ≠ 0 := hq.ne'
  rw [hw_rel]
  field_simp [hws, hqne]
  ring

private theorem sector_stationary_eq_smul_of_pos {L N : ℕ} {q : ℝ} (hq : 0 < q) (hN : N ≤ L)
    {φ : StateSpace L} (hmem : φ ∈ sectorSubmodule L N)
    (hφ : closedASEPGenerator L q φ = 0) :
    ∃ c : ℝ, φ = c • closedASEPStationary L q N := by
  have hw_pos : ∀ s : Finset (Fin L), 0 < asepUnnormWeight L q s := fun s ↦ by
    rw [asepUnnormWeight_def]; exact pow_pos hq _
  have hdir0 :
      (∑ i : Fin (L - 1), ∑ s ∈ (sectorFinset L N).filter
        (fun s ↦ bondLeftSite L i ∉ s ∧ bondRightSite L i ∈ s),
        q * asepUnnormWeight L q s *
          (φ s / asepUnnormWeight L q s -
            φ (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) /
              asepUnnormWeight L q
                (insert (bondLeftSite L i) (s.erase (bondRightSite L i)))) ^ 2) = 0 := by
    have h1 :
        (∑ s ∈ sectorFinset L N,
          (φ s / asepUnnormWeight L q s) * (-(closedASEPGenerator L q φ s))) = 0 := by
      simp [hφ]
    rw [← h1]
    simp_rw [← asepBond_dirichlet_form hq, closedASEPGenerator_apply, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbond_eq : ∀ (i : Fin (L - 1)) (s : Finset (Fin L)),
      s ∈ sectorFinset L N → bondLeftSite L i ∉ s → bondRightSite L i ∈ s →
      φ s / asepUnnormWeight L q s =
        φ (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) /
          asepUnnormWeight L q
            (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) := by
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun s _ ↦ by
        exact mul_nonneg (mul_nonneg hq.le (hw_pos s).le) (sq_nonneg _))).mp hdir0
    intro i s hs hu hv
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦
      mul_nonneg (mul_nonneg hq.le (hw_pos t).le) (sq_nonneg _))).mp (houter i (Finset.mem_univ i))
    have hterm := hinner s (Finset.mem_filter.mpr ⟨hs, hu, hv⟩)
    have hcoeff : q * asepUnnormWeight L q s ≠ 0 := mul_ne_zero hq.ne' (hw_pos s).ne'
    have hsq : (φ s / asepUnnormWeight L q s -
        φ (insert (bondLeftSite L i) (s.erase (bondRightSite L i))) /
          asepUnnormWeight L q
            (insert (bondLeftSite L i) (s.erase (bondRightSite L i)))) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hcoeff
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let c₀ : ℝ := φ (rightStepConfig L N) / asepUnnormWeight L q (rightStepConfig L N)
  have hconst : ∀ (k : ℕ) (s : Finset (Fin L)),
      s ∈ sectorFinset L N → asepExponent L s = k → φ s / asepUnnormWeight L q s = c₀ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hs hk
      by_cases hsr : s = rightStepConfig L N
      · rw [hsr]
      · obtain ⟨i, hu, hv⟩ := exists_bond_right_hop_of_ne_rightStepConfig hs hsr
        set u := bondLeftSite L i
        set v := bondRightSite L i
        have huv : u ≠ v := bondLeftSite_ne_bondRightSite L i
        let s' := insert v (s.erase u)
        have hu' : u ∉ s' := by simp [s', Finset.mem_insert, huv]
        have hv' : v ∈ s' := Finset.mem_insert_self v (s.erase u)
        have hs' : insert u (s'.erase v) = s := insert_erase_bond_inv hv hu
        have hs'_mem : s' ∈ sectorFinset L N := by
          rw [mem_sectorFinset] at hs ⊢
          exact (card_insert_erase_bond hv hu).trans hs
        have hexp : asepExponent L s = asepExponent L s' + 1 := by
          have := asepExponent_insert_erase_bond L i s' hu' hv'
          rwa [hs'] at this
        have hlt : asepExponent L s' < k := by omega
        have hih := ih (asepExponent L s') hlt s' hs'_mem rfl
        have hstep := hbond_eq i s' hs'_mem hu' hv'
        rw [hs'] at hstep
        exact hstep.symm.trans hih
  refine ⟨c₀ * QAnalogue.qBinom q L N, ?_⟩
  ext s
  rw [Pi.smul_apply, smul_eq_mul, closedASEPStationary_apply]
  by_cases hs : s.card = N
  · have hqB : QAnalogue.qBinom q L N ≠ 0 := (qBinom_pos_of_nonneg hq.le hN).ne'
    have hrat := hconst (asepExponent L s) s (mem_sectorFinset.mpr hs) rfl
    have hφs : φ s = c₀ * asepUnnormWeight L q s :=
      (div_eq_iff (hw_pos s).ne').mp hrat
    simp only [hs, ↓reduceIte]
    rw [hφs]
    field_simp [hqB]
  · simp only [hs, ↓reduceIte, mul_zero]
    exact (mem_sectorSubmodule_iff.mp hmem) s hs

private theorem sector_stationary_eq_smul_of_zero {L N : ℕ} (hN : N ≤ L)
    {φ : StateSpace L} (hmem : φ ∈ sectorSubmodule L N)
    (hφ : closedASEPGenerator L 0 φ = 0) :
    ∃ c : ℝ, φ = c • closedASEPStationary L 0 N := by
  have hvanish : ∀ (m : ℕ) (s : Finset (Fin L)),
      s ∈ sectorFinset L N → s ≠ rightStepConfig L N →
      L * L - asepExponent L s = m → φ s = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro s hs hne hm
      have h0 : closedASEPGenerator L 0 φ s = 0 := by rw [hφ]; rfl
      rw [closedASEPGenerator_apply] at h0
      have hterm : ∀ i : Fin (L - 1),
          asepBondOp L 0 i φ s =
            if bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s then -φ s else 0 := by
        intro i
        rw [asepBondOp_apply]
        by_cases h1 : bondLeftSite L i ∉ s ∧ bondRightSite L i ∈ s
        · simp only [h1.1, h1.2, not_false_eq_true, not_true_eq_false, and_self,
            ↓reduceIte, neg_zero, zero_mul, zero_add]
          let t := insert (bondLeftSite L i) (s.erase (bondRightSite L i))
          have ht_mem : t ∈ sectorFinset L N := by
            rw [mem_sectorFinset] at hs ⊢
            exact (card_insert_erase_bond h1.1 h1.2).trans hs
          have ht_exp : asepExponent L t = asepExponent L s + 1 :=
            asepExponent_insert_erase_bond L i s h1.1 h1.2
          have ht_ne : t ≠ rightStepConfig L N := by
            intro htr
            have := asepExponent_rightStepConfig hN
            rw [← htr, ht_exp] at this
            omega
          have hle_t : asepExponent L t ≤ L * L := asepExponent_le_sq L t
          have hlt_m : L * L - asepExponent L t < m := by omega
          exact ih (L * L - asepExponent L t) hlt_m t ht_mem ht_ne rfl
        · by_cases h2 : bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s
          · simp only [h2.1, h2.2, not_true_eq_false, not_false_eq_true, and_self,
              ↓reduceIte, zero_mul, zero_sub]
          · simp only [h1, h2, ↓reduceIte]
      have hsum :
          (∑ i : Fin (L - 1), asepBondOp L 0 i φ s) =
          -((Finset.univ.filter
            (fun i : Fin (L - 1) ↦ bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s)).card : ℝ) *
            φ s := by
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [hsum] at h0
      obtain ⟨i₀, hi₀⟩ := exists_bond_right_hop_of_ne_rightStepConfig hs hne
      have hcard_pos : 0 < (Finset.univ.filter
          (fun i : Fin (L - 1) ↦ bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s)).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hcoeff_ne : -((Finset.univ.filter
          (fun i : Fin (L - 1) ↦ bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s)).card : ℝ) ≠ 0 := by
        have : (0 : ℝ) < ((Finset.univ.filter
            (fun i : Fin (L - 1) ↦ bondLeftSite L i ∈ s ∧ bondRightSite L i ∉ s)).card : ℝ) :=
          Nat.cast_pos.mpr hcard_pos
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
  refine ⟨φ (rightStepConfig L N) * QAnalogue.qBinom (0 : ℝ) L N, ?_⟩
  ext s
  rw [Pi.smul_apply, smul_eq_mul, closedASEPStationary_apply]
  by_cases hs : s.card = N
  · have hqB : QAnalogue.qBinom (0 : ℝ) L N ≠ 0 := (qBinom_pos_of_nonneg le_rfl hN).ne'
    simp only [hs, ↓reduceIte]
    by_cases hsr : s = rightStepConfig L N
    · subst hsr
      rw [asepUnnormWeight_def, asepExponent_rightStepConfig hN, pow_zero, mul_one]
      field_simp [hqB]
    · have h0 := hvanish (L * L - asepExponent L s) s (mem_sectorFinset.mpr hs) hsr rfl
      have hexp := asepExponent_pos_of_ne_rightStepConfig (mem_sectorFinset.mpr hs) hsr
      rw [h0, asepUnnormWeight_def, zero_pow (by omega : asepExponent L s ≠ 0), mul_zero, mul_zero]
  · simp only [hs, ↓reduceIte, mul_zero]
    exact (mem_sectorSubmodule_iff.mp hmem) s hs

/-- Uniqueness of the sector stationary states for the closed ASEP generator ($q \ge 0$):
$\ker M_0 = \mathrm{span}_{\mathbb{R}}\{\lvert S_0 \rangle, \dots, \lvert S_L \rangle\}$. -/
theorem ker_closedASEPGenerator_eq_span (L : ℕ) {q : ℝ} (hq : 0 ≤ q) (ψ : StateSpace L) :
    closedASEPGenerator L q ψ = 0 ↔
      ψ ∈ Submodule.span ℝ (Set.range fun N : Fin (L + 1) ↦ closedASEPStationary L q N.1) := by
  constructor
  · intro hψ
    rw [← sum_projSector_eq_self L ψ]
    refine Submodule.sum_mem _ fun N hN ↦ ?_
    have hNL : N ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hN)
    have hproj_mem : projSector L N ψ ∈ sectorSubmodule L N := ⟨ψ, rfl⟩
    have hproj_stat : closedASEPGenerator L q (projSector L N ψ) = 0 := by
      rw [closedASEPGenerator_projSector, hψ, map_zero]
    have hex : ∃ c : ℝ, projSector L N ψ = c • closedASEPStationary L q N := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · exact sector_stationary_eq_smul_of_zero hNL hproj_mem hproj_stat
      · exact sector_stationary_eq_smul_of_pos hq_pos hNL hproj_mem hproj_stat
    rcases hex with ⟨c, hc⟩
    rw [hc]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨⟨N, Nat.lt_succ_of_le hNL⟩, rfl⟩)
  · intro hspan
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨N, rfl⟩
      exact closedASEPGenerator_closedASEPStationary L q N.1
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]

/-! ### Part 3: Full $\epsilon \to 0$ Theorem 1 instantiations and Section 4 eq. (4.10) -/

/-- Full $\epsilon \to 0$ Corollary 1 (Sato--Nishinari conjecture, eq. (2.9)): for the closed ASEP
with $q \ge 0$ and homogeneous Langmuir kinetics ($\alpha_i = \alpha \ne -1$, $\beta_i = 1$), the
perturbed Markov operator $M_0 + \epsilon H$ has a unique normalized stationary state for small
$|\epsilon| > 0$ satisfying
$\lvert \tilde{S}(\epsilon) \rangle = \frac{1}{(1 + \alpha)^L}
\sum_{N=0}^L \binom{L}{N} \alpha^N \lvert S_N \rangle + O(\epsilon)$. -/
theorem closedASEP_homogeneous_perturbed_stationary (L : ℕ) {q α : ℝ} (hq : 0 ≤ q)
    (hα : α ≠ -1) :
    ∃ (ε₀ : ℝ) (Stilde : ℝ → StateSpace L), 0 < ε₀ ∧
      Stilde 0 = ((1 + α) ^ L)⁻¹ •
        ∑ N ∈ Finset.range (L + 1),
          ((L.choose N : ℝ) * α ^ N) • closedASEPStationary L q N ∧
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        perturbedMarkov L (closedASEPGenerator L q) (fun _ ↦ α) (fun _ ↦ 1) ε (Stilde ε) = 0 ∧
        totalProb (Stilde ε) = 1 ∧
        ∀ ψ : StateSpace L,
          perturbedMarkov L (closedASEPGenerator L q) (fun _ ↦ α) (fun _ ↦ 1) ε ψ = 0 →
          totalProb ψ = 1 → ψ = Stilde ε) ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun ε ↦ Stilde ε - ((1 + α) ^ L)⁻¹ •
          ∑ N ∈ Finset.range (L + 1),
            ((L.choose N : ℝ) * α ^ N) • closedASEPStationary L q N) id := by
  have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq
  have hB : ∀ i ∈ Finset.Icc 1 L,
      sectorDesorptionRate L (closedASEPStationary L q) (fun _ ↦ (1 : ℝ)) i ≠ 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [sectorDesorptionRate_const_one hS hi.2]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ N ∈ Finset.range (L + 1),
      sectorWeight L (closedASEPStationary L q) (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) N ≠ 0 := by
    rw [sum_sectorWeight_homogeneous hS α]
    exact pow_ne_zero L (by intro h; apply hα; linarith)
  have hmain := existsUnique_stationary_perturbedMarkov_isBigO
    (closedASEPGenerator_isParticleConservingMarkov L q) hS
    (fun ψ hψ ↦ (ker_closedASEPGenerator_eq_span L hq ψ).mp hψ) hB hsum
  rwa [closedASEP_leadingStationaryState_homogeneous_of_nonneg hq α] at hmain

/-- Full $\epsilon \to 0$ Section 4.1 stationary state for the open ASEP (eqs. (4.13)--(4.14)):
for $L \ge 2$, $0 \le q < 1$, $\alpha \ge 0$, and $\beta > 0$, the open ASEP Markov operator
$M_0 + \epsilon H$ has a unique normalized stationary state for small $|\epsilon| > 0$ satisfying
$\lvert \tilde{S}(\epsilon) \rangle =
\big(\sum_{N=0}^L (\alpha/\beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q\big)^{-1}
\sum_{N=0}^L (\alpha/\beta)^N \genfrac{[}{]}{0pt}{}{L}{N}_q \lvert S_N \rangle + O(\epsilon)$. -/
theorem openASEP_perturbed_stationary {L : ℕ} (hL : 2 ≤ L) {q α β : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hα : 0 ≤ α) (hβ : 0 < β) :
    ∃ (ε₀ : ℝ) (Stilde : ℝ → StateSpace L), 0 < ε₀ ∧
      Stilde 0 = (∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N)⁻¹ •
        ∑ N ∈ Finset.range (L + 1),
          ((α / β) ^ N * QAnalogue.qBinom q L N) • closedASEPStationary L q N ∧
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        perturbedMarkov L (closedASEPGenerator L q)
          (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) ε (Stilde ε) = 0 ∧
        totalProb (Stilde ε) = 1 ∧
        ∀ ψ : StateSpace L,
          perturbedMarkov L (closedASEPGenerator L q)
            (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) ε ψ = 0 →
          totalProb ψ = 1 → ψ = Stilde ε) ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun ε ↦ Stilde ε - (∑ N ∈ Finset.range (L + 1), (α / β) ^ N * QAnalogue.qBinom q L N)⁻¹ •
          ∑ N ∈ Finset.range (L + 1),
            ((α / β) ^ N * QAnalogue.qBinom q L N) • closedASEPStationary L q N) id := by
  have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq0
  have hqL_pos : 0 < 1 - q ^ L := by
    have : q ^ L < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    linarith
  have hB : ∀ i ∈ Finset.Icc 1 L,
      sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 0 β) i ≠ 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [openASEP_sectorDesorptionRate hL (qBinom_pos_of_nonneg hq0 hi.2).ne' hqL_pos.ne' β]
    have hqi_pos : 0 < 1 - q ^ i := by
      have : q ^ i < 1 := pow_lt_one₀ hq0 hq1 (by omega)
      linarith
    exact (mul_pos hβ (div_pos hqi_pos hqL_pos)).ne'
  have hsum_pos : 0 < ∑ N ∈ Finset.range (L + 1),
      sectorWeight L (closedASEPStationary L q)
        (openASEPLKAlpha L α 0 0) (openASEPLKBeta L 0 0 β) N := by
    refine Finset.sum_pos' ?_ ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    intro N hN
    have hNL : N ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hN)
    rw [openASEP_sectorWeight hL hNL α hβ.ne' hq0 hq1.ne]
    exact mul_nonneg (pow_nonneg (div_nonneg hα hβ.le) N) (qBinom_pos_of_nonneg hq0 hNL).le
  have hmain := existsUnique_stationary_perturbedMarkov_isBigO
    (closedASEPGenerator_isParticleConservingMarkov L q) hS
    (fun ψ hψ ↦ (ker_closedASEPGenerator_eq_span L hq0 ψ).mp hψ) hB hsum_pos.ne'
  rwa [openASEP_leadingStationaryState hL α hβ.ne' hq0 hq1.ne] at hmain

/-- Positivity of every sector desorption rate $B_i > 0$ ($1 \le i \le L$) in the open ASEP with
Langmuir kinetics for $L \ge 2$, $q \ge 0$, $b \ge 0$, and $\beta > 0$. -/
theorem openASEPLK_sectorDesorptionRate_pos {L i : ℕ} (hL : 2 ≤ L) (hi : i ∈ Finset.Icc 1 L)
    {q b β : ℝ} (hq0 : 0 ≤ q) (hb : 0 ≤ b) (hβ : 0 < β) :
    0 < sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 b β) i := by
  rw [Finset.mem_Icc] at hi
  rw [sectorDesorptionRate_def]
  have hbeta_nonneg : ∀ j : Fin L, 0 ≤ openASEPLKBeta L 0 b β j := fun j ↦ by
    rw [openASEPLKBeta_apply]
    split_ifs <;> linarith
  have hS_nonneg : ∀ s ∈ sectorFinset L i, 0 ≤ closedASEPStationary L q i s := fun s hs ↦ by
    rw [closedASEPStationary_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
    exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 hi.2).le)
      (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
  refine Finset.sum_pos' (fun s hs ↦ mul_nonneg (hS_nonneg s hs)
      (Finset.sum_nonneg fun j _ ↦ hbeta_nonneg j)) ?_
  refine ⟨rightStepConfig L i, rightStepConfig_mem_sectorFinset hi.2, ?_⟩
  have hS_pos : 0 < closedASEPStationary L q i (rightStepConfig L i) := by
    rw [closedASEPStationary_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (card_rightStepConfig hi.2))),
      asepUnnormWeight_def, asepExponent_rightStepConfig hi.2, pow_zero, mul_one]
    exact inv_pos.mpr (qBinom_pos_of_nonneg hq0 hi.2)
  have hlast_mem : (⟨L - 1, by omega⟩ : Fin L) ∈ rightStepConfig L i := by
    simp only [rightStepConfig, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hlast_val : openASEPLKBeta L 0 b β ⟨L - 1, by omega⟩ = β := by
    rw [openASEPLKBeta_apply]
    have h1 : ¬(L - 1 = 0) := by omega
    have h2 : L - 1 + 1 = L := by omega
    simp [h1, h2]
  have hsum_pos : 0 < ∑ j ∈ rightStepConfig L i, openASEPLKBeta L 0 b β j :=
    Finset.sum_pos' (fun j _ ↦ hbeta_nonneg j)
      ⟨⟨L - 1, by omega⟩, hlast_mem, by rw [hlast_val]; exact hβ⟩
  exact mul_pos hS_pos hsum_pos

/-- Non-negativity of all open ASEP-LK sector weights $p_N \ge 0$ ($0 \le N \le L$) for $L \ge 2$,
$q \ge 0$, $\alpha, a, b \ge 0$, and $\beta > 0$. -/
theorem openASEPLK_sectorWeight_nonneg {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L) {q α a b β : ℝ}
    (hq0 : 0 ≤ q) (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) :
    0 ≤ sectorWeight L (closedASEPStationary L q)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N := by
  rw [sectorWeight_def]
  refine Finset.prod_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hBpos : 0 < sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 b β) i :=
    openASEPLK_sectorDesorptionRate_pos hL (Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hN⟩) hq0 hb hβ
  have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq0
  have hnum_nonneg : 0 ≤
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) (i - 1) := by
    have hi1 : i - 1 ≤ L := by omega
    have hnorm := hS.normalized (i - 1) hi1
    rw [stateInner_leftSectorVec] at hnorm
    rw [sectorAdsorptionRate_top hS, sectorAdsorptionRate_def]
    have hrew :
        (∑ j : Fin L, openASEPLKAlpha L α a 0 j) -
          ∑ s ∈ sectorFinset L (i - 1),
            closedASEPStationary L q (i - 1) s * ∑ j ∈ s, openASEPLKAlpha L α a 0 j =
        ∑ s ∈ sectorFinset L (i - 1),
          closedASEPStationary L q (i - 1) s * ∑ j ∈ sᶜ, openASEPLKAlpha L α a 0 j := by
      have h1 : (∑ j : Fin L, openASEPLKAlpha L α a 0 j) =
          ∑ s ∈ sectorFinset L (i - 1),
            closedASEPStationary L q (i - 1) s * ∑ j : Fin L, openASEPLKAlpha L α a 0 j := by
        rw [← Finset.sum_mul, hnorm, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sub, eq_sub_of_add_eq' (Finset.sum_add_sum_compl s (openASEPLKAlpha L α a 0))]
    rw [hrew]
    refine Finset.sum_nonneg fun s hs ↦ mul_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ ?_)
    · rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
      exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 hi1).le)
        (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
    · rw [openASEPLKAlpha_apply]
      split_ifs <;> linarith
  exact div_nonneg hnum_nonneg hBpos.le

/-- Strict positivity of the open ASEP-LK partition sum $\sum_{N=0}^L p_N > 0$ for $L \ge 2$,
$q \ge 0$, $\alpha, a, b \ge 0$, and $\beta > 0$. -/
theorem openASEPLK_sum_sectorWeight_pos {L : ℕ} (hL : 2 ≤ L) {q α a b β : ℝ}
    (hq0 : 0 ≤ q) (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) :
    0 < ∑ N ∈ Finset.range (L + 1),
      sectorWeight L (closedASEPStationary L q)
        (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N := by
  refine Finset.sum_pos' ?_ ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  intro N hN
  exact openASEPLK_sectorWeight_nonneg hL (Nat.le_of_lt_succ (Finset.mem_range.mp hN))
    hq0 hα ha hb hβ

/-- Full $\epsilon \to 0$ Section 4.2 stationary state for the open ASEP with Langmuir kinetics:
for $L \ge 2$, $q \ge 0$, $\alpha, a, b \ge 0$, and $\beta > 0$, the open ASEP-LK Markov operator
$M_0 + \epsilon H$ admits a unique normalized stationary state for small $|\epsilon| > 0$, equal
at leading order to `leadingStationaryState` with $O(\epsilon)$ remainder. -/
theorem openASEPLK_perturbed_stationary {L : ℕ} (hL : 2 ≤ L) {q α a b β : ℝ}
    (hq0 : 0 ≤ q) (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) :
    ∃ (ε₀ : ℝ) (Stilde : ℝ → StateSpace L), 0 < ε₀ ∧
      Stilde 0 = leadingStationaryState L (closedASEPStationary L q)
        (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) ∧
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        perturbedMarkov L (closedASEPGenerator L q)
          (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) ε (Stilde ε) = 0 ∧
        totalProb (Stilde ε) = 1 ∧
        ∀ ψ : StateSpace L,
          perturbedMarkov L (closedASEPGenerator L q)
            (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) ε ψ = 0 →
          totalProb ψ = 1 → ψ = Stilde ε) ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun ε ↦ Stilde ε - leadingStationaryState L (closedASEPStationary L q)
          (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β)) id := by
  exact existsUnique_stationary_perturbedMarkov_isBigO
    (closedASEPGenerator_isParticleConservingMarkov L q)
    (closedASEPStationary_isSectorStationaryFamily_of_nonneg hq0)
    (fun ψ hψ ↦ (ker_closedASEPGenerator_eq_span L hq0 ψ).mp hψ)
    (fun i hi ↦ (openASEPLK_sectorDesorptionRate_pos hL hi hq0 hb hβ).ne')
    (openASEPLK_sum_sectorWeight_pos hL hq0 hα ha hb hβ).ne'

/-- Four-sector boundary decomposition of the $N$-particle sector desorption rate (Section 4,
eq. (4.10)): $B_N = B_N^{0,0} + B_N^{0,1} + B_N^{1,0} + B_N^{1,1}$. -/
theorem sectorDesorptionRate_eq_sum_boundarySectorRate {L : ℕ} (hL : 1 ≤ L)
    (S : ℕ → StateSpace L) (β : Fin L → ℝ) (N : ℕ) :
    sectorDesorptionRate L S β N =
      boundarySectorRate L hL S β N false false +
        boundarySectorRate L hL S β N false true +
        boundarySectorRate L hL S β N true false +
        boundarySectorRate L hL S β N true true :=
  sectorAdsorptionRate_eq_sum_boundarySectorRate hL S β N

/-- Explicit four-sector formulas $B_N^{0,0}, B_N^{0,1}, B_N^{1,0}, B_N^{1,1}$ for the partial
sector desorption rates of `openASEPLKBeta L γ b β` in `closedASEPStationary L q N` ($2 \le L$,
Section 4, eq. (4.10)). -/
theorem boundarySectorRate_closedASEP_openASEPLKBeta {L : ℕ} (hL : 2 ≤ L)
    (q γ b β : ℝ) (N : ℕ) :
    boundarySectorRate L (by omega) (closedASEPStationary L q)
        (openASEPLKBeta L γ b β) N false false =
      (QAnalogue.qBinom q (L - 2) N / QAnalogue.qBinom q L N) * q ^ N * (b * (N : ℝ)) ∧
    (1 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKBeta L γ b β) N false true =
        (QAnalogue.qBinom q (L - 2) (N - 1) / QAnalogue.qBinom q L N) *
          (b * ((N : ℝ) - 1) + β)) ∧
    (1 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKBeta L γ b β) N true false =
        (QAnalogue.qBinom q (L - 2) (N - 1) / QAnalogue.qBinom q L N) *
          q ^ (L - 1) * (γ + b * ((N : ℝ) - 1))) ∧
    (2 ≤ N →
      boundarySectorRate L (by omega) (closedASEPStationary L q)
          (openASEPLKBeta L γ b β) N true true =
        (QAnalogue.qBinom q (L - 2) (N - 2) / QAnalogue.qBinom q L N) *
          q ^ (L - N) * (γ + b * ((N : ℝ) - 2) + β)) :=
  boundarySectorRate_closedASEP_openASEPLKAlpha hL q γ b β N

end

end Papers.arxiv_2406_02675
