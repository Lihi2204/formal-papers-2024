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

public import Papers.arxiv_2411_01933.SingularRank

import PaperLib.Analysis.Complex.HardySpace.BlaschkeSubspace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Non-Maximality of $\mathcal{N}_{A, J}$ and $\mathcal{N}_A$

Section 4 of Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite index shifts in Hardy
spaces*, `arXiv:2411.01933`: showing that neither the singular associated spaces $\mathcal{N}_{A,J}$
nor the nonsingular associated spaces $\mathcal{N}_A$ (when $\dim \mathcal{N}_A^\perp \ge 2$) are
maximal proper closed $S$-invariant subspaces of $\mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$.

## Main declarations

- `Papers.arxiv_2411_01933.exists_strictly_between_subspaceNAJ` (Proposition 4.1).
- `Papers.arxiv_2411_01933.exists_strictly_between_subspaceNA` (Proposition 4.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Matrix MeasureTheory Metric Set Submodule TauCeti
open scoped ENNReal InnerProductSpace

/-! ### 1. Helpers on strictly increasing multi-indices, Blaschke factors, and orthogonality -/

/-- Two strictly increasing embeddings `Fin k ↪o Fin d` with the same range are equal. -/
private lemma strictlyInc_eq_of_range_eq {k d : ℕ} {e₁ e₂ : StrictlyInc k d}
    (h : Set.range e₁ = Set.range e₂) : e₁ = e₂ := by
  classical
  have hfin : Finset.univ.image e₁ = Finset.univ.image e₂ := by
    ext x
    simpa [Set.ext_iff] using congrFun (congrArg Membership.mem h) x
  have hcard : (Finset.univ.image e₁).card = k := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image e₁) hcard (f := e₁)
    (fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)) e₁.strictMono
  have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image e₁) hcard (f := e₂)
    (fun a ↦ by rw [hfin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)) e₂.strictMono
  exact RelEmbedding.ext fun i ↦ congrFun (h1.trans h2.symm) i

/-- Inserting an element `c ∉ Set.range J` into `J : StrictlyInc k d` produces
`J_c : StrictlyInc (k + 1) d` and a position `p : Fin (k + 1)` with `J_c p = c` and
`J_c ∘ p.succAbove = J`. -/
private lemma exists_insert_strictlyInc {d k : ℕ} (J : StrictlyInc k d) {c : Fin d}
    (hc : c ∉ Set.range J) :
    ∃ (J_c : StrictlyInc (k + 1) d) (p : Fin (k + 1)),
      J_c p = c ∧ ∀ j : Fin k, J_c (p.succAbove j) = J j := by
  classical
  let s : Finset (Fin d) := insert c (Finset.univ.image J)
  have hc' : c ∉ Finset.univ.image J := by simpa [Set.mem_range] using hc
  have hs : s.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hc', Finset.card_image_of_injective _ J.injective,
      Finset.card_univ, Fintype.card_fin]
  let J_c : StrictlyInc (k + 1) d := s.orderEmbOfFin hs
  have hrange : Set.range J_c = insert c (Set.range J) := by
    ext x; simp [J_c, s, Finset.range_orderEmbOfFin]
  have hc_mem : c ∈ Set.range J_c := by rw [hrange]; exact Set.mem_insert c _
  rcases hc_mem with ⟨p, hp⟩
  let e : StrictlyInc k d := OrderEmbedding.ofStrictMono (fun j ↦ J_c (p.succAbove j))
    (fun a b hab ↦ J_c.strictMono (Fin.succAbove_lt_succAbove_iff.mpr hab))
  have he_range : Set.range e = Set.range J := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : J_c (p.succAbove j) ∈ insert c (Set.range J) := hrange ▸ Set.mem_range_self _
      have hne : J_c (p.succAbove j) ≠ c := fun heq ↦
        Fin.succAbove_ne p j (J_c.injective (heq.trans hp.symm))
      exact (Set.mem_insert_iff.mp hmem).resolve_left hne
    · intro hx
      have hmem : x ∈ Set.range J_c := hrange ▸ Set.mem_insert_of_mem c hx
      rcases hmem with ⟨q, rfl⟩
      have hqp : q ≠ p := fun heq ↦ hc (by rw [← hp, ← heq]; exact hx)
      rcases Fin.exists_succAbove_eq hqp with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  have he_eq : e = J := strictlyInc_eq_of_range_eq he_range
  exact ⟨J_c, p, hp, fun j ↦ congrArg (fun f : StrictlyInc k d ↦ f j) he_eq⟩

/-- Computing the `(p, 0)` cofactor of `minorBorderMatrix A S J_c` when `J_c ∘ p.succAbove = J`. -/
private lemma adjugate_minorBorderMatrix_zero {d k : ℕ} (A : MatrixHInfty d d)
    (S J : StrictlyInc k d) (J_c : StrictlyInc (k + 1) d) (p : Fin (k + 1))
    (hJ_del : ∀ j : Fin k, J_c (p.succAbove j) = J j) :
    (minorBorderMatrix A S J_c).adjugate p 0 =
      (-1 : HInfty) ^ (p : ℕ) * ((reducedMatrix A).submatrix S J).det := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single p]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    congr 1
    congr 1
    ext i j
    simp [hJ_del j]
  · intro j _ hjp
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Multiplying by `(-1) ^ n` preserves non-vanishing in `HInfty`. -/
private lemma neg_one_pow_mul_ne_zero {g : HInfty} (n : ℕ) (hg : g ≠ 0) :
    (-1 : HInfty) ^ n * g ≠ 0 := by
  rcases neg_one_pow_eq_or HInfty n with h | h <;> rw [h]
  · simpa using hg
  · simpa using hg

/-- `TauCeti.HardySpace` is infinite-dimensional: `ℵ₀ ≤ Module.rank ℂ TauCeti.HardySpace`. -/
private lemma aleph0_le_rank_hardySpace :
    Cardinal.aleph0 ≤ Module.rank ℂ TauCeti.HardySpace := by
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ TauCeti.hardyBasis n) :=
    TauCeti.hardyBasis.orthonormal.linearIndependent
  have hle := hli.cardinal_lift_le_rank
  simpa using hle

/-- A closed subspace `K` of a Hilbert space satisfies `Kᗮᗮ = K`, so the orthogonal projection onto
`Kᗮ` has kernel `K`. -/
private lemma orthogonalProjectionOnto_orth_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {K : Submodule ℂ E}
    (hK : IsClosed (K : Set E)) [Kᗮ.HasOrthogonalProjection] (x : E) :
    Kᗮ.orthogonalProjectionOnto x = 0 ↔ x ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- Constructing a single Blaschke factor vanishing at `z₀ ∈ 𝔻`, which is inner and does not divide
any `g ∈ H^∞` with `g(z₀) ≠ 0`. -/
private lemma exists_inner_not_mem_innerRange {g : HInfty} (hg : g ≠ 0) :
    ∃ θ : HInfty, Complex.IsInnerElement θ ∧ hInftyToHardy g ∉ innerRange θ := by
  have hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc g z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (hInfty_eq_zero_iff_eval_zero.mpr hall)
  rcases hex with ⟨z₀, hz₀, hgz₀⟩
  let θ : HInfty := Complex.hInftyBoundaryEquiv.symm
    ⟨TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ z₀) (fun _ ↦ hz₀),
      TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _⟩
  have hθ_eq : (Complex.hInftyBoundaryEquiv θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ z₀) (fun _ ↦ hz₀) := by simp [θ]
  have hθ_in : Complex.IsInnerElement θ :=
    Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp
      (hθ_eq.symm ▸ TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _)
  refine ⟨θ, hθ_in, fun hmem ↦ hgz₀ ?_⟩
  rw [innerRange_def, analyticToeplitz_def, hθ_eq,
    TauCeti.mem_range_toeplitz_blaschkeBoundaryMultiplier_iff] at hmem
  have hcard : 0 < (Finset.univ.filter fun _ : Fin 1 ↦ z₀ = z₀).card := by simp
  have h0 := hmem z₀ hz₀ 0 hcard
  rw [iteratedDeriv_zero, diskFunction_hInftyToHardy g (mem_ball_zero_iff.mp hz₀)] at h0
  exact h0

/-! ### 2. Proposition 4.1: $\mathcal{N}_{A, J}$ is not maximal and has infinite codimension -/

/-- **Proposition 4.1** (`Prop:NA-no-maximal`, `arXiv:2411.01933`): if $A \in \mathcal{M}_\infty(d
\times d)$ has rank $k \in \{1, \dots, d - 1\}$ and $J$ is a good multi-index of $\hat A$, then
$\dim (\mathcal{N}_{A, J})^\perp = \infty$ and there exists a closed $S$-invariant subspace $M$
with $\mathcal{N}_{A, J} \subsetneq M \subsetneq \mathbb{H}$. -/
theorem exists_strictly_between_subspaceNAJ {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A : MatrixHInfty d d} (hA : HasMatrixRank A k)
    {J : StrictlyInc k d} (hJ : IsGoodMultiIndex A J) :
    Cardinal.aleph0 ≤ Module.rank ℂ ↥(subspaceNAJ A J)ᗮ ∧
      ∃ M : Submodule ℂ (HardySum d), IsShiftInvariant M ∧ subspaceNAJ A J < M ∧ M < ⊤ := by
  classical
  obtain ⟨S, hdetS⟩ := isGoodMultiIndex_iff.mp hJ
  have hcard_lt : (Finset.univ.image J).card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_image_of_injective _ J.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    exact hkd
  obtain ⟨c₀, _, hc₀_fin⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hc₀ : c₀ ∉ Set.range J := by simpa [Set.mem_range] using hc₀_fin
  obtain ⟨J_c, p₀, hp₀, hJ_del⟩ := exists_insert_strictlyInc J hc₀
  let B := minorBorderMatrix A S J_c
  have hadj : B.adjugate p₀ 0 =
      (-1 : HInfty) ^ (p₀ : ℕ) * ((reducedMatrix A).submatrix S J).det :=
    adjugate_minorBorderMatrix_zero A S J J_c p₀ hJ_del
  have hadj_ne : B.adjugate p₀ 0 ≠ 0 := hadj ▸ neg_one_pow_mul_ne_zero (p₀ : ℕ) hdetS
  have hdetOp_single : ∀ f : TauCeti.HardySpace,
      detOp B 0 J_c (singleHardy d c₀ f) =
        DeBrangesRovnyak.analyticToeplitz (B.adjugate p₀ 0) f := fun f ↦ by
    simpa [hp₀] using detOp_singleHardy_mem B 0 p₀ J_c f
  have hsingle_mem_R : ∀ f : TauCeti.HardySpace,
      singleHardy d c₀ f ∈ rankSubspace A k → f = 0 := by
    intro f hf
    have h0 := (mem_rankSubspace_iff.mp hf) S J_c
    rw [hdetOp_single f] at h0
    by_contra hf_ne
    exact analyticToeplitz_apply_ne_zero hadj_ne hf_ne h0
  -- Part 1: Infinite codimension of `subspaceNAJ A J`.
  have hR_closed : IsClosed (rankSubspace A k : Set (HardySum d)) :=
    (isShiftInvariant_iff.mp (isShiftInvariant_rankSubspace hk1 hkd hA)).1
  have : CompleteSpace ↥(rankSubspace A k)ᗮ :=
    (rankSubspace A k).isClosed_orthogonal.completeSpace_coe
  let L : TauCeti.HardySpace →ₗ[ℂ] ↥(rankSubspace A k)ᗮ :=
    (rankSubspace A k)ᗮ.orthogonalProjectionOnto.toLinearMap.comp (singleHardy d c₀).toLinearMap
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hmem : singleHardy d c₀ f ∈ rankSubspace A k :=
      (orthogonalProjectionOnto_orth_eq_zero_iff hR_closed (singleHardy d c₀ f)).mp hf
    exact hsingle_mem_R f hmem
  have hrank_R : Cardinal.aleph0 ≤ Module.rank ℂ ↥(rankSubspace A k)ᗮ :=
    aleph0_le_rank_hardySpace.trans (LinearMap.rank_le_of_injective L hL_inj)
  have hrank_NAJ : Cardinal.aleph0 ≤ Module.rank ℂ ↥(subspaceNAJ A J)ᗮ :=
    hrank_R.trans (Submodule.rank_mono (Submodule.orthogonal_le (subspaceNAJ_le_rankSubspace A J)))
  -- Part 2: Strictly intermediate closed S-invariant subspace M.
  obtain ⟨θ, hθ_in, hdet_not_mem⟩ := exists_inner_not_mem_innerRange hadj_ne
  let M : Submodule ℂ (HardySum d) :=
    (innerRange θ).comap (detOp B 0 J_c).toLinearMap
  have hM_inv : IsShiftInvariant M :=
    isShiftInvariant_comap_detOp B 0 J_c (isClosed_innerRange hθ_in)
      (fun _ hf ↦ hardyShift_mem_innerRange θ hf)
  have hR_le_M : rankSubspace A k ≤ M := by
    intro F hF
    rw [Submodule.mem_comap]
    change detOp B 0 J_c F ∈ innerRange θ
    rw [(mem_rankSubspace_iff.mp hF) S J_c]
    exact Submodule.zero_mem _
  have hθ_ne : hInftyToHardy θ ≠ 0 := by
    intro h0
    have hnorm := norm_analyticToeplitz_apply_of_isInner hθ_in (TauCeti.hardyBasis 0)
    rw [← hInftyToHardy_def, h0, norm_zero, TauCeti.hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  have hmem_M : singleHardy d c₀ (hInftyToHardy θ) ∈ M := by
    rw [Submodule.mem_comap]
    change detOp B 0 J_c (singleHardy d c₀ (hInftyToHardy θ)) ∈ innerRange θ
    rw [hdetOp_single, ← hInftyToHardy_mul, mul_comm, hInftyToHardy_mul, mem_innerRange_iff]
    exact ⟨hInftyToHardy (B.adjugate p₀ 0), rfl⟩
  have hnot_R : singleHardy d c₀ (hInftyToHardy θ) ∉ rankSubspace A k := fun h ↦
    hθ_ne (hsingle_mem_R _ h)
  have hR_lt_M : rankSubspace A k < M :=
    lt_of_le_of_ne hR_le_M fun hEq ↦ hnot_R (hEq ▸ hmem_M)
  have hNAJ_lt_M : subspaceNAJ A J < M :=
    lt_of_le_of_lt (subspaceNAJ_le_rankSubspace A J) hR_lt_M
  have hM_lt_top : M < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ hdet_not_mem ?_
    have he : eBasis d c₀ ∈ M := htop ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at he
    change detOp B 0 J_c (eBasis d c₀) ∈ innerRange θ at he
    rw [eBasis_def, hdetOp_single, ← hInftyToHardy_def] at he
    exact he
  exact ⟨hrank_NAJ, M, hM_inv, hNAJ_lt_M, hM_lt_top⟩

/-! ### 3. Helpers for Proposition 4.2 -/

/-- Factoring an inner function `φ` and an arbitrary `c ∈ H^∞` by their common inner factor `θt`:
`φ = θt * θ`, `c = θt * r`, with `θ` and `I(r)` coprime whenever `c ≠ 0` (and `θ = 1` if `c = 0`).
-/
private lemma exists_inner_coprime_decomp {φ c : HInfty} (hφ : Complex.IsInnerElement φ) :
    ∃ (θt θ r : HInfty),
      Complex.IsInnerElement θt ∧ Complex.IsInnerElement θ ∧
      φ = θt * θ ∧ c = θt * r ∧
      (c = 0 → θ = 1) ∧
      (c ≠ 0 → r ≠ 0 ∧ AreCoprimeInner θ (innerPart (hInftyToHardy r))) := by
  by_cases hc : c = 0
  · refine ⟨φ, 1, 0, hφ, isInnerElement_one, (mul_one φ).symm, by rw [hc, mul_zero],
      fun _ ↦ rfl, fun hne ↦ absurd hc hne⟩
  · have hc2 : hInftyToHardy c ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hc
    let Ic := innerPart (hInftyToHardy c)
    have hIc : Complex.IsInnerElement Ic := isInnerElement_innerPart hc2
    let θt := innerGcd ![φ, Ic]
    have hgcd : IsInnerGcd ![φ, Ic] θt :=
      isInnerGcd_innerGcd (fun i : Fin 2 ↦ by fin_cases i <;> assumption)
    have hθt : Complex.IsInnerElement θt := (isInnerGcd_iff.mp hgcd).1
    have hdvd_φ : InnerDivides θt φ := (isInnerGcd_iff.mp hgcd).2.1 0
    have hdvd_Ic : InnerDivides θt Ic := (isInnerGcd_iff.mp hgcd).2.1 1
    rcases innerDivides_iff.mp hdvd_φ with ⟨_, _, θ, hθ, hφ_eq⟩
    have hc_mem : hInftyToHardy c ∈ innerRange θt :=
      (innerDivides_innerPart_iff hc2 hθt).mp hdvd_Ic
    obtain ⟨r, hc_eq⟩ := exists_hInfty_eq_mul_of_mem_innerRange hθt hc_mem
    have hr_ne : r ≠ 0 := fun hr0 ↦ hc (by rw [hc_eq, hr0, mul_zero])
    have hr2 : hInftyToHardy r ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hr_ne
    let Ir := innerPart (hInftyToHardy r)
    have hIr : Complex.IsInnerElement Ir := isInnerElement_innerPart hr2
    have hcop : AreCoprimeInner θ Ir := by
      rw [areCoprimeInner_iff, isInnerGcd_iff]
      refine ⟨hθ, hIr, isInnerElement_one, fun i ↦ ?_, fun u hu ↦ ?_⟩
      · fin_cases i
        · exact InnerDivides.one_left hθ
        · exact InnerDivides.one_left hIr
      · have hu_θ : InnerDivides u θ := hu 0
        have hu_Ir : InnerDivides u Ir := hu 1
        have hu_in : Complex.IsInnerElement u := (innerDivides_iff.mp hu_θ).1
        have hθtu_in : Complex.IsInnerElement (θt * u) := isInnerElement_mul hθt hu_in
        have hdvd_φ' : InnerDivides (θt * u) φ := by
          rcases innerDivides_iff.mp hu_θ with ⟨_, _, v, hv, hv_eq⟩
          exact innerDivides_iff.mpr ⟨hθtu_in, hφ, v, hv, by rw [hφ_eq, hv_eq, mul_assoc]⟩
        have hdvd_Ic' : InnerDivides (θt * u) Ic := by
          rw [innerDivides_innerPart_iff hc2 hθtu_in, mem_innerRange_iff]
          have hr_mem : hInftyToHardy r ∈ innerRange u :=
            (innerDivides_innerPart_iff hr2 hu_in).mp hu_Ir
          rcases mem_innerRange_iff.mp hr_mem with ⟨h, hh⟩
          refine ⟨h, ?_⟩
          rw [analyticToeplitz_mul, ContinuousLinearMap.comp_apply, hh,
            ← hInftyToHardy_mul, ← hc_eq]
        have hdvd_θt : InnerDivides (θt * u) θt :=
          (isInnerGcd_iff.mp hgcd).2.2 (θt * u) (fun i : Fin 2 ↦ by fin_cases i <;> assumption)
        rcases innerDivides_iff.mp hdvd_θt with ⟨_, _, w, hw, hw_eq⟩
        have huw : u * w = 1 := mul_left_cancel_of_isInner hθt (by
          rw [mul_one, ← mul_assoc, ← hw_eq])
        exact innerDivides_iff.mpr ⟨hu_in, isInnerElement_one, w, hw, huw.symm⟩
    exact ⟨θt, θ, r, hθt, hθ, hφ_eq, hc_eq, fun hc0 ↦ absurd hc0 hc, fun _ ↦ ⟨hr_ne, hcop⟩⟩

/-- If `V` is `S*`-invariant then `Vᗮ` is closed and `S`-invariant. -/
private lemma isShiftInvariant_orthogonal_of_adjoint_invariant {d : ℕ}
    {V : Submodule ℂ (HardySum d)}
    (hV : ∀ x ∈ V, ContinuousLinearMap.adjoint (shiftOp d) x ∈ V) :
    IsShiftInvariant Vᗮ := by
  rw [isShiftInvariant_iff]
  refine ⟨V.isClosed_orthogonal, fun F hF ↦ ?_⟩
  rw [Submodule.mem_orthogonal] at hF ⊢
  intro x hx
  rw [← ContinuousLinearMap.adjoint_inner_left (shiftOp d) F x]
  exact hF _ (hV x hx)

/-- `⊤ : Submodule ℂ (HardySum d)` is closed and `S`-invariant. -/
private lemma isShiftInvariant_top (d : ℕ) :
    IsShiftInvariant (⊤ : Submodule ℂ (HardySum d)) := by
  rw [isShiftInvariant_iff]
  exact ⟨by simp, fun _ _ ↦ Submodule.mem_top⟩

/-- A `ℂ`-module whose `Module.rank` is `< 2` is finite-dimensional. -/
private lemma finiteDimensional_of_rank_lt_two {E : Type*} [AddCommGroup E] [Module ℂ E]
    (h : Module.rank ℂ E < 2) : FiniteDimensional ℂ E :=
  Module.rank_lt_aleph0_iff.mp (h.trans Cardinal.ofNat_lt_aleph0)

/-- For `d = 1`, the map `F ↦ F.ofLp 0` is a linear isometry equivalence `HardySum 1 ≃ₗᵢ[ℂ] H²`. -/
private def hardySumOneEquiv : HardySum 1 ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun F := F.ofLp 0
  invFun f := singleHardy 1 0 f
  left_inv F := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp
  right_inv f := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    change ‖F.ofLp 0‖ = ‖F‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-! ### 4. Proposition 4.2: $\mathcal{N}_A$ is not maximal when $\dim \mathcal{N}_A^\perp \ge 2$ -/

/-- **Proposition 4.2** (`Prop:NA-no-maximal2`, `arXiv:2411.01933`): if $A \in \mathcal{M}_\infty(d
\times d)$ has $\det A \not\equiv 0$ and $\dim (\mathcal{N}_A)^\perp \ge 2$, then there exists a
closed $S$-invariant subspace $M$ with $\mathcal{N}_A \subsetneq M \subsetneq \mathbb{H}$. -/
theorem exists_strictly_between_subspaceNA {d : ℕ} (hd : 1 ≤ d)
    {A : MatrixHInfty d d} (hdet : A.det ≠ 0)
    (hdim : 2 ≤ Module.rank ℂ ↥(subspaceNA A)ᗮ) :
    ∃ M : Submodule ℂ (HardySum d), IsShiftInvariant M ∧ subspaceNA A < M ∧ M < ⊤ := by
  classical
  set φ_A : HInfty := detInnerPart A
  set ψ_A : HInfty := matrixInnerGcd A
  have hφ_A : Complex.IsInnerElement φ_A := isInnerElement_detInnerPart hdet
  have hψ_A : Complex.IsInnerElement ψ_A := isInnerElement_matrixInnerGcd A
  let Q : Submodule ℂ (HardySum d) :=
    ⨅ j : Fin d, (innerRange φ_A).comap (detOpFull (reducedMatrix A) j).toLinearMap
  have hNA_eq : subspaceNA A = Q.map (mulOp d ψ_A).toLinearMap := subspaceNA_def A
  -- Subcase A: Q = ⊤, so subspaceNA A = ψ_A · ℍ.
  by_cases hQ_top : Q = ⊤
  · have hNA_mul : subspaceNA A = (⊤ : Submodule ℂ (HardySum d)).map (mulOp d ψ_A).toLinearMap := by
      rw [hNA_eq, hQ_top]
    have hψ_not_inv : ¬ IsInvertibleInner ψ_A := by
      rw [isInvertibleInner_iff]
      rintro ⟨u, hu⟩
      have htop : subspaceNA A = ⊤ := by
        rw [hNA_mul, eq_top_iff]
        intro F _
        refine ⟨((u⁻¹ : Circle) : ℂ) • F, Submodule.mem_top, ?_⟩
        refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
        simp only [ContinuousLinearMap.coe_coe, mulOp_apply, hu, analyticToeplitz_smul,
          analyticToeplitz_one, smul_apply, one_apply_eq_self, WithLp.ofLp_smul, Pi.smul_apply,
          smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]
      have hbot : (subspaceNA A)ᗮ = ⊥ := by rw [htop, Submodule.top_orthogonal_eq_bot]
      have h0 : Module.rank ℂ ↥(subspaceNA A)ᗮ = 0 := by
        rw [hbot]; exact rank_subsingleton' ℂ _
      rw [h0] at hdim
      exact absurd hdim (by norm_num)
    have h1_not_mem : TauCeti.hardyBasis 0 ∉ innerRange ψ_A := by
      intro hmem
      have hdvd : InnerDivides ψ_A 1 :=
        (innerDivides_iff_mem_innerRange hψ_A isInnerElement_one).mpr (by simpa using hmem)
      have h1_top : innerRange (1 : HInfty) = ⊤ :=
        (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
      have hle : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ innerRange ψ_A :=
        h1_top ▸ (innerDivides_iff_innerRange_le hψ_A isInnerElement_one).mp hdvd
      exact hψ_not_inv ((isInvertibleInner_iff_innerRange_eq_top hψ_A).mpr (top_le_iff.mp hle))
    rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · -- d = 1: apply Lemma 2.1 (`exists_proper_inner_divisor`) to `ψ_A`.
      have hmem_iff : ∀ F : HardySum 1,
          F ∈ subspaceNA A ↔ hardySumOneEquiv F ∈ innerRange ψ_A := by
        intro F
        rw [hNA_mul, Submodule.mem_map, mem_innerRange_iff]
        constructor
        · rintro ⟨G, _, rfl⟩
          exact ⟨G.ofLp 0, by
            change DeBrangesRovnyak.analyticToeplitz ψ_A (G.ofLp 0) = (mulOp 1 ψ_A G).ofLp 0
            rw [mulOp_apply]⟩
        · rintro ⟨g, hg⟩
          refine ⟨singleHardy 1 0 g, Submodule.mem_top, WithLp.ofLp_injective 2 (funext fun j ↦ ?_)⟩
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          change DeBrangesRovnyak.analyticToeplitz ψ_A g = F.ofLp 0 at hg
          simpa using hg
      have horth_iff : ∀ F : HardySum 1,
          F ∈ (subspaceNA A)ᗮ ↔ hardySumOneEquiv F ∈ (innerRange ψ_A)ᗮ := by
        intro F
        rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
        constructor
        · intro h g hg
          have hG : hardySumOneEquiv.symm g ∈ subspaceNA A := by
            rw [hmem_iff, LinearIsometryEquiv.apply_symm_apply]; exact hg
          have hi := h _ hG
          rw [← hardySumOneEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at hi
          exact hi
        · intro h G hG
          rw [← hardySumOneEquiv.inner_map_map]
          exact h _ ((hmem_iff G).mp hG)
      let eOrth : ↥(subspaceNA A)ᗮ ≃ₗ[ℂ] ↥(innerRange ψ_A)ᗮ :=
        { toFun := fun F ↦ ⟨hardySumOneEquiv F.1, (horth_iff F.1).mp F.2⟩
          invFun := fun f ↦ ⟨hardySumOneEquiv.symm f.1,
            (horth_iff _).mpr (by simp [f.2])⟩
          left_inv := fun F ↦ Subtype.ext (hardySumOneEquiv.symm_apply_apply F.1)
          right_inv := fun f ↦ Subtype.ext (hardySumOneEquiv.apply_symm_apply f.1)
          map_add' := fun _ _ ↦ Subtype.ext (map_add hardySumOneEquiv _ _)
          map_smul' := fun c F ↦ Subtype.ext (map_smul hardySumOneEquiv c F.1) }
      have hdim_ψ : 2 ≤ Module.rank ℂ ↥(innerRange ψ_A)ᗮ := by
        rwa [← eOrth.rank_eq]
      obtain ⟨ψ, hψ_in, _, _, _, hlt1, hlt2⟩ := exists_proper_inner_divisor hψ_A hdim_ψ
      let M : Submodule ℂ (HardySum 1) :=
        (⊤ : Submodule ℂ (HardySum 1)).map (mulOp 1 ψ).toLinearMap
      have hM_iff : ∀ F : HardySum 1, F ∈ M ↔ hardySumOneEquiv F ∈ innerRange ψ := by
        intro F
        rw [Submodule.mem_map, mem_innerRange_iff]
        constructor
        · rintro ⟨G, _, rfl⟩
          exact ⟨G.ofLp 0, by
            change DeBrangesRovnyak.analyticToeplitz ψ (G.ofLp 0) = (mulOp 1 ψ G).ofLp 0
            rw [mulOp_apply]⟩
        · rintro ⟨g, hg⟩
          refine ⟨singleHardy 1 0 g, Submodule.mem_top, WithLp.ofLp_injective 2 (funext fun j ↦ ?_)⟩
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          change DeBrangesRovnyak.analyticToeplitz ψ g = F.ofLp 0 at hg
          simpa using hg
      refine ⟨M, (isShiftInvariant_top 1).map_mulOp_of_isInner hψ_in, ?_, ?_⟩
      · refine lt_of_le_of_ne (fun F hF ↦ (hM_iff F).mpr (hlt1.le ((hmem_iff F).mp hF))) ?_
        intro hEq
        have hnot : ¬ innerRange ψ ≤ innerRange ψ_A := not_le_of_gt hlt1
        apply hnot
        intro f hf
        have hF : hardySumOneEquiv.symm f ∈ M :=
          (hM_iff _).mpr (by simpa using hf)
        have hF' : hardySumOneEquiv.symm f ∈ subspaceNA A := hEq ▸ hF
        simpa using (hmem_iff _).mp hF'
      · refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
        have htop_ψ : innerRange ψ = ⊤ := eq_top_iff.mpr fun f _ ↦ by
          have hF : hardySumOneEquiv.symm f ∈ M := htop ▸ Submodule.mem_top
          simpa using (hM_iff _).mp hF
        exact hlt2.ne htop_ψ
    · -- d ≥ 2: take M = {F | F_0 ∈ ψ_A H^2}.
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      let M : Submodule ℂ (HardySum d) :=
        (innerRange ψ_A).comap (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) i0).toLinearMap
      have hM_inv : IsShiftInvariant M := by
        rw [isShiftInvariant_iff]
        refine ⟨(isClosed_innerRange hψ_A).preimage
          (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) i0).continuous, fun F hF ↦ ?_⟩
        rw [Submodule.mem_comap] at hF ⊢
        change (shiftOp d F).ofLp i0 ∈ innerRange ψ_A
        rw [shiftOp_apply]
        exact hardyShift_mem_innerRange ψ_A hF
      have hNA_le_M : subspaceNA A ≤ M := by
        rw [hNA_mul]
        rintro _ ⟨G, _, rfl⟩
        rw [Submodule.mem_comap, mem_innerRange_iff]
        exact ⟨G.ofLp i0, by
          change DeBrangesRovnyak.analyticToeplitz ψ_A (G.ofLp i0) = (mulOp d ψ_A G).ofLp i0
          rw [mulOp_apply]⟩
      have he1_mem : eBasis d i1 ∈ M := by
        rw [Submodule.mem_comap]
        change (eBasis d i1).ofLp i0 ∈ innerRange ψ_A
        simp [hi01]
      have he1_not : eBasis d i1 ∉ subspaceNA A := by
        rw [hNA_mul, Submodule.mem_map]
        rintro ⟨G, _, hG⟩
        have hcoord := congrArg (fun F : HardySum d ↦ F.ofLp i1) hG
        simp only [ContinuousLinearMap.coe_coe, mulOp_apply, eBasis_apply, ↓reduceIte] at hcoord
        exact h1_not_mem (mem_innerRange_iff.mpr ⟨G.ofLp i1, hcoord⟩)
      have he0_not : eBasis d i0 ∉ M := by
        rw [Submodule.mem_comap]
        change (eBasis d i0).ofLp i0 ∉ innerRange ψ_A
        simpa using h1_not_mem
      refine ⟨M, hM_inv, lt_of_le_of_ne hNA_le_M fun hEq ↦ he1_not (hEq ▸ he1_mem),
        lt_top_iff_ne_top.mpr fun htop ↦ he0_not (htop ▸ Submodule.mem_top)⟩
  -- Subcase B: Q ≠ ⊤.
  · have hex_j : ∃ j₀ : Fin d,
        (innerRange φ_A).comap (detOpFull (reducedMatrix A) j₀).toLinearMap ≠ ⊤ := by
      by_contra hall
      push Not at hall
      apply hQ_top
      exact eq_top_iff.mpr fun F _ ↦
        (Submodule.mem_iInf _).mpr fun j ↦ hall j ▸ Submodule.mem_top
    rcases hex_j with ⟨j₀, hQ₀_ne⟩
    let Q₀ : Submodule ℂ (HardySum d) :=
      (innerRange φ_A).comap (detOpFull (reducedMatrix A) j₀).toLinearMap
    have hQ₀_inv : IsShiftInvariant Q₀ := by
      dsimp only [Q₀]
      rw [detOpFull_def]
      exact isShiftInvariant_comap_detOp (reducedMatrix A) j₀ (strictlyIncRefl d)
        (isClosed_innerRange hφ_A) (fun _ hf ↦ hardyShift_mem_innerRange φ_A hf)
    have hNA_le_Q₀ : subspaceNA A ≤ Q₀ := by
      rw [hNA_eq]
      rintro _ ⟨G, hG, rfl⟩
      have hGj₀ : detOpFull (reducedMatrix A) j₀ G ∈ innerRange φ_A :=
        (Submodule.mem_iInf _).mp hG j₀
      rcases mem_innerRange_iff.mp hGj₀ with ⟨h, hh⟩
      rw [Submodule.mem_comap]
      change detOpFull (reducedMatrix A) j₀ (mulOp d ψ_A G) ∈ innerRange φ_A
      rw [detOpFull_def, detOp_mulOp, ← detOpFull_def, ← hh, ← ContinuousLinearMap.comp_apply,
        ← analyticToeplitz_mul, mul_comm ψ_A φ_A, analyticToeplitz_mul,
        ContinuousLinearMap.comp_apply, mem_innerRange_iff]
      exact ⟨DeBrangesRovnyak.analyticToeplitz ψ_A h, rfl⟩
    -- If subspaceNA A < Q₀, take M = Q₀.
    by_cases hNA_ne_Q₀ : subspaceNA A ≠ Q₀
    · exact ⟨Q₀, hQ₀_inv, lt_of_le_of_ne hNA_le_Q₀ hNA_ne_Q₀, lt_top_iff_ne_top.mpr hQ₀_ne⟩
    push Not at hNA_ne_Q₀
    -- Now subspaceNA A = Q₀.
    have hdim_Q₀ : 2 ≤ Module.rank ℂ ↥Q₀ᗮ := hNA_ne_Q₀ ▸ hdim
    let c : Fin d → HInfty := fun k ↦ (reducedMatrix A).adjugate k j₀
    have hdecomp := fun k : Fin d ↦ exists_inner_coprime_decomp (c := c k) hφ_A
    choose θt θ r hθt hθ hφ_fac hc_fac hc0 hcne using hdecomp
    let Z : Submodule ℂ (HardySum d) :=
      ⨅ k : Fin d, (innerRange (θ k)).comap
        (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) k).toLinearMap
    have hZ_le_Q₀ : Z ≤ Q₀ := by
      intro F hF
      rw [Submodule.mem_comap]
      change detOpFull (reducedMatrix A) j₀ F ∈ innerRange φ_A
      have hFk : ∀ k : Fin d, ∃ h : TauCeti.HardySpace,
          DeBrangesRovnyak.analyticToeplitz (θ k) h = F.ofLp k := fun k ↦
        mem_innerRange_iff.mp ((Submodule.mem_iInf _).mp hF k)
      choose h hh using hFk
      rw [detOpFull_apply, mem_innerRange_iff]
      refine ⟨∑ k : Fin d, DeBrangesRovnyak.analyticToeplitz (r k) (h k), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change DeBrangesRovnyak.analyticToeplitz φ_A (DeBrangesRovnyak.analyticToeplitz (r k) (h k)) =
        DeBrangesRovnyak.analyticToeplitz (c k) (F.ofLp k)
      rw [← hh k, hφ_fac k, hc_fac k, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, ← analyticToeplitz_mul]
      have hmul : θt k * θ k * r k = θt k * r k * θ k := by ring
      rw [hmul]
    -- Split into Case 1 (some θ_k has orthogonal complement of rank ≥ 2) and Case 2 (all < 2).
    by_cases hcase1 : ∃ k : Fin d, 2 ≤ Module.rank ℂ ↥(innerRange (θ k))ᗮ
    · -- Case 1: apply Lemma 2.1 to θ_k and lift by θt_k.
      rcases hcase1 with ⟨k, hdim_k⟩
      have hck_ne : c k ≠ 0 := by
        intro hc_zero
        have hθ1 : θ k = 1 := hc0 k hc_zero
        have htop : innerRange (θ k) = ⊤ :=
          hθ1 ▸ (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp
            isInvertibleInner_one
        have h0 : Module.rank ℂ ↥(innerRange (θ k))ᗮ = 0 := by
          rw [htop, Submodule.top_orthogonal_eq_bot]; exact rank_subsingleton' ℂ _
        rw [h0] at hdim_k
        exact absurd hdim_k (by norm_num)
      obtain ⟨hrk_ne, hcop_k⟩ := hcne k hck_ne
      obtain ⟨φ₁, hφ₁_in, hφ₁_not_inv, hdvd_φ₁, hndvd_φ₁, _, _⟩ :=
        exists_proper_inner_divisor (hθ k) hdim_k
      have hθtφ₁_in : Complex.IsInnerElement (θt k * φ₁) := isInnerElement_mul (hθt k) hφ₁_in
      let M : Submodule ℂ (HardySum d) :=
        (innerRange (θt k * φ₁)).comap (detOpFull (reducedMatrix A) j₀).toLinearMap
      have hM_inv : IsShiftInvariant M := by
        dsimp only [M]
        rw [detOpFull_def]
        exact isShiftInvariant_comap_detOp (reducedMatrix A) j₀ (strictlyIncRefl d)
          (isClosed_innerRange hθtφ₁_in) (fun _ hf ↦ hardyShift_mem_innerRange _ hf)
      have hQ₀_le_M : Q₀ ≤ M := by
        rcases innerDivides_iff.mp hdvd_φ₁ with ⟨_, _, u, hu, hu_eq⟩
        have hdvd_A : InnerDivides (θt k * φ₁) φ_A :=
          innerDivides_iff.mpr ⟨hθtφ₁_in, hφ_A, u, hu, by rw [hφ_fac k, hu_eq, mul_assoc]⟩
        have hle_rng : innerRange φ_A ≤ innerRange (θt k * φ₁) :=
          (innerDivides_iff_innerRange_le hθtφ₁_in hφ_A).mp hdvd_A
        exact fun F hF ↦ hle_rng hF
      have hdetOp_k : ∀ f : TauCeti.HardySpace,
          detOpFull (reducedMatrix A) j₀ (singleHardy d k f) =
            DeBrangesRovnyak.analyticToeplitz (c k) f := fun f ↦ by
        rw [detOpFull_def]
        exact detOp_singleHardy_mem (reducedMatrix A) j₀ k (strictlyIncRefl d) f
      have hmem_M : singleHardy d k (hInftyToHardy φ₁) ∈ M := by
        rw [Submodule.mem_comap]
        change detOpFull (reducedMatrix A) j₀ (singleHardy d k (hInftyToHardy φ₁)) ∈
          innerRange (θt k * φ₁)
        rw [hdetOp_k, ← hInftyToHardy_mul, hc_fac k]
        have hmul : θt k * r k * φ₁ = θt k * φ₁ * r k := by ring
        rw [hmul, hInftyToHardy_mul, mem_innerRange_iff]
        exact ⟨hInftyToHardy (r k), rfl⟩
      have hnot_Q₀ : singleHardy d k (hInftyToHardy φ₁) ∉ Q₀ := by
        intro hmem
        rw [Submodule.mem_comap] at hmem
        change detOpFull (reducedMatrix A) j₀ (singleHardy d k (hInftyToHardy φ₁)) ∈
          innerRange φ_A at hmem
        rw [hdetOp_k, ← hInftyToHardy_mul, hc_fac k, hφ_fac k, mem_innerRange_iff] at hmem
        rcases hmem with ⟨h, hh⟩
        have hcancel : DeBrangesRovnyak.analyticToeplitz (θ k) h =
            DeBrangesRovnyak.analyticToeplitz φ₁ (hInftyToHardy (r k)) := by
          apply (isometry_analyticToeplitz_of_isInner (hθt k)).injective
          rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, hh,
            mul_assoc, hInftyToHardy_mul, ← hInftyToHardy_mul, mul_comm (r k) φ₁,
            hInftyToHardy_mul, hInftyToHardy_mul]
        have hrk2 : hInftyToHardy (r k) ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hrk_ne
        have hφ₁r_ne : DeBrangesRovnyak.analyticToeplitz φ₁ (hInftyToHardy (r k)) ≠ 0 :=
          fun h0 ↦ hrk2 ((isometry_analyticToeplitz_of_isInner hφ₁_in).injective
            (h0.trans (map_zero _).symm))
        have hdvd1 : InnerDivides (θ k)
            (innerPart (DeBrangesRovnyak.analyticToeplitz φ₁ (hInftyToHardy (r k)))) :=
          (innerDivides_innerPart_iff hφ₁r_ne (hθ k)).mpr (mem_innerRange_iff.mpr ⟨h, hcancel⟩)
        have hdvd2 : InnerDivides
            (innerPart (DeBrangesRovnyak.analyticToeplitz φ₁ (hInftyToHardy (r k))))
            (φ₁ * innerPart (hInftyToHardy (r k))) :=
          (innerPart_mul_inner_antisymm hφ₁_in hrk2).2
        exact hndvd_φ₁ (innerDivides_of_coprime_mul hcop_k hφ₁_in (hdvd1.trans hdvd2))
      have he_not_M : eBasis d k ∉ M := by
        intro hmem
        rw [Submodule.mem_comap] at hmem
        change detOpFull (reducedMatrix A) j₀ (eBasis d k) ∈ innerRange (θt k * φ₁) at hmem
        rw [eBasis_def, hdetOp_k, ← hInftyToHardy_def, hc_fac k, mem_innerRange_iff] at hmem
        rcases hmem with ⟨h, hh⟩
        have hcancel : DeBrangesRovnyak.analyticToeplitz φ₁ h = hInftyToHardy (r k) := by
          apply (isometry_analyticToeplitz_of_isInner (hθt k)).injective
          rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, hh, hInftyToHardy_mul]
        have hrk2 : hInftyToHardy (r k) ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hrk_ne
        have hdvd_Ir : InnerDivides φ₁ (innerPart (hInftyToHardy (r k))) :=
          (innerDivides_innerPart_iff hrk2 hφ₁_in).mpr (mem_innerRange_iff.mpr ⟨h, hcancel⟩)
        have hdvd_1 : InnerDivides φ₁ 1 :=
          (isInnerGcd_iff.mp (areCoprimeInner_iff.mp hcop_k).2.2).2.2 φ₁
            (fun i : Fin 2 ↦ by fin_cases i <;> assumption)
        have h1_top : innerRange (1 : HInfty) = ⊤ :=
          (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
        have hle : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ innerRange φ₁ :=
          h1_top ▸ (innerDivides_iff_innerRange_le hφ₁_in isInnerElement_one).mp hdvd_1
        exact hφ₁_not_inv ((isInvertibleInner_iff_innerRange_eq_top hφ₁_in).mpr (top_le_iff.mp hle))
      refine ⟨M, hM_inv, ?_, lt_top_iff_ne_top.mpr fun htop ↦ he_not_M (htop ▸ Submodule.mem_top)⟩
      rw [hNA_ne_Q₀]
      exact lt_of_le_of_ne hQ₀_le_M fun hEq ↦ hnot_Q₀ (hEq ▸ hmem_M)
    · -- Case 2: every θ_k has rank((θ_k H^2)ᗮ) < 2, so Q₀ᗮ is finite-dimensional of dim ≥ 2.
      push Not at hcase1
      have : ∀ k : Fin d, FiniteDimensional ℂ ↥(innerRange (θ k))ᗮ := fun k ↦
        finiteDimensional_of_rank_lt_two (hcase1 k)
      have : ∀ k : Fin d, CompleteSpace ↥(innerRange (θ k))ᗮ := fun k ↦
        (innerRange (θ k)).isClosed_orthogonal.completeSpace_coe
      let Φ : ↥Zᗮ →ₗ[ℂ] (∀ k : Fin d, ↥(innerRange (θ k))ᗮ) :=
        { toFun := fun v k ↦ (innerRange (θ k))ᗮ.orthogonalProjectionOnto (v.1.ofLp k)
          map_add' := fun v w ↦ funext fun k ↦ map_add _ _ _
          map_smul' := fun c v ↦ funext fun k ↦ by
            change (innerRange (θ k))ᗮ.orthogonalProjectionOnto (c • v.1.ofLp k) =
              c • (innerRange (θ k))ᗮ.orthogonalProjectionOnto (v.1.ofLp k)
            exact map_smul _ c (v.1.ofLp k) }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hvZ : v.1 ∈ Z := (Submodule.mem_iInf _).mpr fun k ↦ by
          have hk0 : (innerRange (θ k))ᗮ.orthogonalProjectionOnto (v.1.ofLp k) = 0 := congrFun hv k
          exact (orthogonalProjectionOnto_orth_eq_zero_iff (isClosed_innerRange (hθ k)) _).mp hk0
        have h0 : ⟪v.1, v.1⟫_ℂ = 0 := (Submodule.mem_orthogonal Z v.1).mp v.2 v.1 hvZ
        exact Subtype.ext (inner_self_eq_zero.mp h0)
      have : FiniteDimensional ℂ ↥Zᗮ := Module.Finite.of_injective Φ hΦ_inj
      have : FiniteDimensional ℂ ↥Q₀ᗮ :=
        Module.Finite.of_injective (Submodule.inclusion (Submodule.orthogonal_le hZ_le_Q₀))
          (Submodule.inclusion_injective _)
      have hfinrank_ge : 2 ≤ Module.finrank ℂ ↥Q₀ᗮ := by
        have hEq : (Module.finrank ℂ ↥Q₀ᗮ : Cardinal) = Module.rank ℂ ↥Q₀ᗮ :=
          Module.finrank_eq_rank ℂ ↥Q₀ᗮ
        rw [← hEq] at hdim_Q₀
        exact_mod_cast hdim_Q₀
      have : Nontrivial ↥Q₀ᗮ :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ ↥Q₀ᗮ)
      -- S* preserves Q₀ᗮ.
      let Sstar := ContinuousLinearMap.adjoint (shiftOp d)
      have hSstar_inv : ∀ v ∈ Q₀ᗮ, Sstar v ∈ Q₀ᗮ := by
        intro v hv
        rw [Submodule.mem_orthogonal] at hv ⊢
        intro w hw
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact hv _ ((isShiftInvariant_iff.mp hQ₀_inv).2 w hw)
      let T : Module.End ℂ ↥Q₀ᗮ :=
        { toFun := fun v ↦ ⟨Sstar v.1, hSstar_inv v.1 v.2⟩
          map_add' := fun v w ↦ Subtype.ext (map_add Sstar v.1 w.1)
          map_smul' := fun c v ↦ Subtype.ext (map_smul Sstar c v.1) }
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
      have hv_ne : v.1 ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
      have hv_Sstar : Sstar v.1 = μ • v.1 := congrArg Subtype.val hv_eig.apply_eq_smul
      -- Take V = span ℂ {v.1} < Q₀ᗮ, and M = Vᗮ.
      let V : Submodule ℂ (HardySum d) := Submodule.span ℂ {v.1}
      have hV_le : V ≤ Q₀ᗮ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)
      have hV_inv : ∀ x ∈ V, Sstar x ∈ V := by
        intro x hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [map_smul, hv_Sstar, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * μ, rfl⟩
      have hV_closed : IsClosed (V : Set (HardySum d)) := by
        have : FiniteDimensional ℂ ↥V :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v.1)
        exact V.isClosed_of_finiteDimensional
      have hV_ne_Q₀ : V ≠ Q₀ᗮ := by
        intro hEq
        have hfr1 : Module.finrank ℂ ↥V = 1 := finrank_span_singleton hv_ne
        rw [hEq] at hfr1
        omega
      let M : Submodule ℂ (HardySum d) := Vᗮ
      have hM_inv : IsShiftInvariant M :=
        isShiftInvariant_orthogonal_of_adjoint_invariant hV_inv
      have : CompleteSpace ↥Q₀ := (isShiftInvariant_iff.mp hQ₀_inv).1.completeSpace_coe
      have : CompleteSpace ↥V := hV_closed.completeSpace_coe
      have hQ₀_le_M : Q₀ ≤ M := by
        rw [← Submodule.orthogonal_orthogonal Q₀]
        exact Submodule.orthogonal_le hV_le
      have hQ₀_ne_M : Q₀ ≠ M := by
        intro hEq
        have hV_eq : Q₀ᗮ = V := by
          rw [hEq, Submodule.orthogonal_orthogonal V]
        exact hV_ne_Q₀ hV_eq.symm
      have hM_lt_top : M < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop ↦ hv_ne ?_
        have hvM : v.1 ∈ M := htop ▸ Submodule.mem_top
        have h0 : ⟪v.1, v.1⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal V v.1).mp hvM v.1 (Submodule.subset_span (Set.mem_singleton _))
        exact inner_self_eq_zero.mp h0
      refine ⟨M, hM_inv, ?_, hM_lt_top⟩
      rw [hNA_ne_Q₀]
      exact lt_of_le_of_ne hQ₀_le_M hQ₀_ne_M

end Papers.arxiv_2411_01933

end
end
