module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic
public import Papers.arxiv_2402_19130.RankOneRays
public import Papers.arxiv_2402_19130.SemilinearDuality

import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Classification of Adjacency-Preserving Maps on Rank-One Nilpotents

Formalization of Step 5 of Proposition 2.13 of Hosseinzadeh and Petek
(`arXiv:2402.19130`, Section 2), deriving the direct and dual semilinear/linear/conjugate-linear
forms on $\mathcal{N}_1(\mathcal{X})$ in infinite-dimensional Banach spaces, finite-dimensional
spaces, and $n \times n$ matrices, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19130.prop_DHB_infiniteDim`:
  infinite-dimensional Banach space classification into direct and dual linear/conjugate-linear
  forms (with reflexivity in the dual case).
- `Papers.arxiv_2402_19130.prop_DHB_finDim`:
  finite-dimensional ($\dim \mathcal{X} \ge 3$) classification into direct and dual semilinear
  forms over an arbitrary field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$.
- `Papers.arxiv_2402_19130.IsRankOneNilpMat`, `Papers.arxiv_2402_19130.prop_DHB_matrix`:
  $n \times n$ matrix ($n \ge 3$) classification into $\lambda(T) A \tau(T) A^{-1}$ and
  $\lambda(T) A \tau(T)^{\mathrm{tr}} A^{-1}$.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Proposition 2.13, Step 5:
  `prop_DHB_infiniteDim`, `prop_DHB_finDim`, `IsRankOneNilpMat`, `prop_DHB_matrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section MainProposition

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma ringHomInvPairOfEquiv {R : Type*} [Field R] (τ : R ≃+* R) :
    RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
  ⟨RingHom.ext fun x ↦ τ.symm_apply_apply x, RingHom.ext fun x ↦ τ.apply_symm_apply x⟩

private lemma ringHomInvPairSymmOfEquiv {R : Type*} [Field R] (τ : R ≃+* R) :
    RingHomInvPair τ.symm.toRingHom τ.toRingHom :=
  ⟨RingHom.ext fun x ↦ τ.apply_symm_apply x, RingHom.ext fun x ↦ τ.symm_apply_apply x⟩

attribute [local instance] ringHomInvPairOfEquiv ringHomInvPairSymmOfEquiv

private lemma choose_lam_of_exists {P : (X →L[𝕜] X) → 𝕜 → Prop}
    (hhex : ∀ T ∈ rankOneNilpotents 𝕜 X, ∃ c : 𝕜, c ≠ 0 ∧ P T c) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ T ∈ rankOneNilpotents 𝕜 X, P T (lam T) := by
  classical
  refine ⟨fun T ↦ if hT : T ∈ rankOneNilpotents 𝕜 X then
      Classical.choose (hhex T hT) else 1, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · simp only [hT, ↓reduceDIte]; exact (Classical.choose_spec (hhex T hT)).1
  · simp only [hT, ↓reduceDIte]; exact (Classical.choose_spec (hhex T hT)).2

private lemma direct_conj_witness {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    {τ : 𝕜 ≃+* 𝕜} (A : X ≃ₛₗ[τ.toRingHom] X)
    (hA_ray : ∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = leftRay 𝕜 (A x))
    (hfg : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ψ '' rightRay 𝕜 f = rightRay 𝕜 g ∧
        ∀ z : X, f z = 0 ↔ g (A z) = 0)
    (conjTarget : (X →L[𝕜] X) → X →L[𝕜] X)
    (hconj : ∀ (x : X) (f : StrongDual 𝕜 X), f ≠ 0 → ∀ (g : StrongDual 𝕜 X),
      (∀ z : X, f z = 0 ↔ g (A z) = 0) →
      ∃ c : 𝕜, c ≠ 0 ∧ conjTarget (rankOneOp x f) = c • rankOneOp (A x) g) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ T ∈ rankOneNilpotents 𝕜 X, ψ T = lam T • conjTarget T := by
  refine choose_lam_of_exists (𝕜 := 𝕜) (X := X) (P := fun T c ↦ ψ T = c • conjTarget T)
    fun T hT ↦ ?_
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hT.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hT).2.2
  obtain ⟨g, hg, hRg, hker⟩ := hfg f hf
  obtain ⟨c, hc, hc_eq⟩ := hconj x f hf g hker
  have hAx : A x ≠ 0 := by rwa [map_ne_zero_iff A A.injective]
  have hmem : ψ (rankOneOp x f) ∈ leftRay 𝕜 (A x) ∩ rightRay 𝕜 g :=
    ⟨hA_ray x hx ▸ ⟨rankOneOp x f, (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩, rfl⟩,
      hRg ▸ ⟨rankOneOp x f, (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩, rfl⟩⟩
  obtain ⟨d, hd, hψeq⟩ := (mem_leftRay_inter_rightRay_iff hAx hg ((hker x).mp hfx) _).mp hmem
  refine ⟨d * c⁻¹, mul_ne_zero hd (inv_ne_zero hc), ?_⟩
  rw [hψeq, hc_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private lemma dual_conj_witness
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)} {τ₁ : 𝕜 ≃+* 𝕜} (σ : 𝕜 →+* 𝕜)
    (B : X ≃ₛₗ[τ₁.toRingHom] StrongDual 𝕜 X)
    (hB_ray : ∀ x : X, x ≠ 0 → ψ '' leftRay 𝕜 x = rightRay 𝕜 (B x))
    (hfy : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ y : X, y ≠ 0 ∧ ψ '' rightRay 𝕜 f = leftRay 𝕜 y ∧ ∀ z : X, f z = 0 ↔ (B z) y = 0)
    (E : StrongDual 𝕜 X → X)
    (hBE : ∀ (x : X) (f : StrongDual 𝕜 X), (B x) (E f) = σ (f x))
    (hscale : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∀ y : X,
      (∀ z : X, f z = 0 ↔ (B z) y = 0) → ∃ c : 𝕜, c ≠ 0 ∧ y = c • E f)
    (conjTarget : (X →L[𝕜] X) → X →L[𝕜] X)
    (hconj : ∀ (x : X) (f : StrongDual 𝕜 X), conjTarget (rankOneOp x f) = rankOneOp (E f) (B x)) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ T ∈ rankOneNilpotents 𝕜 X, ψ T = lam T • conjTarget T := by
  refine choose_lam_of_exists (𝕜 := 𝕜) (X := X) (P := fun T c ↦ ψ T = c • conjTarget T)
    fun T hT ↦ ?_
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hT.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hT).2.2
  obtain ⟨y, hy, hLy, hker⟩ := hfy f hf
  obtain ⟨c, hc, hy_eq⟩ := hscale f hf y hker
  have hEf : E f ≠ 0 := fun h0 ↦ hy (by rw [hy_eq, h0, smul_zero])
  have hBx : B x ≠ 0 := by rwa [map_ne_zero_iff B B.injective]
  have hBxEf : (B x) (E f) = 0 := by rw [hBE x f, hfx, map_zero σ]
  have hray_eq : leftRay 𝕜 y = leftRay 𝕜 (E f) := leftRay_eq_of_eq_smul hc hy_eq
  have hmem : ψ (rankOneOp x f) ∈ leftRay 𝕜 (E f) ∩ rightRay 𝕜 (B x) :=
    ⟨hray_eq ▸ hLy ▸ ⟨rankOneOp x f, (mem_rightRay_iff hf _).mpr ⟨x, hx, hfx, rfl⟩, rfl⟩,
      hB_ray x hx ▸ ⟨rankOneOp x f, (mem_leftRay_iff hx _).mpr ⟨f, hf, hfx, rfl⟩, rfl⟩⟩
  obtain ⟨d, hd, hψeq⟩ := (mem_leftRay_inter_rightRay_iff hEf hBx hBxEf _).mp hmem
  exact ⟨d, hd, by rw [hψeq, hconj x f]⟩

private lemma exists_li_rankOneNilpotent (hX : 3 ≤ Module.rank 𝕜 X)
    {M : X →L[𝕜] X} (hM : M ∈ rankOneNilpotents 𝕜 X) :
    ∃ N ∈ rankOneNilpotents 𝕜 X, LinearIndependent 𝕜 ![M, N] := by
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
  have hex_y₀ : ∃ y₀ : X, f y₀ = 1 := by
    have hex : ∃ w : X, f w ≠ 0 := by
      by_contra! hall; exact hf (ContinuousLinearMap.ext hall)
    obtain ⟨w, hw⟩ := hex
    exact ⟨(f w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  have hex_y : ∃ y : X, f y = 0 ∧ y ∉ 𝕜 ∙ x := by
    by_contra! hall
    have htop : (⊤ : Submodule 𝕜 X) ≤ Submodule.span 𝕜 ({x, y₀} : Set X) := by
      intro v _
      have hv_mem : v - f v • y₀ ∈ 𝕜 ∙ x := hall (v - f v • y₀) (by simp [hy₀])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
      refine Submodule.mem_span_pair.mpr ⟨c, f v, ?_⟩
      rw [hc]; abel
    have hle : Module.rank 𝕜 X ≤ 2 := by
      rw [← rank_top]
      exact (Submodule.rank_mono htop).trans ((rank_span_le _).trans (Cardinal.mk_insert_le.trans
        (by rw [Cardinal.mk_singleton]; exact one_add_one_eq_two.le)))
    exact absurd (hX.trans hle) (by norm_num)
  obtain ⟨y, hfy, hy_span⟩ := hex_y
  have hy : y ≠ 0 := fun h0 ↦ hy_span (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨rankOneOp y f, (rankOneOp_mem_rankOneNilpotents_iff y f).mpr ⟨hy, hf, hfy⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro a ha
  have ha0 : a 0 • x + a 1 • y = 0 := by
    have h1 := DFunLike.congr_fun ha y₀
    simpa [Fin.sum_univ_two, rankOneOp_apply, hy₀] using h1
  have ha1 : a 1 = 0 := by
    by_contra h1
    refine hy_span (Submodule.mem_span_singleton.mpr ⟨-(a 1)⁻¹ * a 0, ?_⟩)
    have h2 : a 1 • y = -(a 0 • x) := eq_neg_of_add_eq_zero_right ha0
    calc (-(a 1)⁻¹ * a 0) • x = (a 1)⁻¹ • (-(a 0 • x)) := by
          simp only [neg_mul, neg_smul, smul_neg, smul_smul]
      _ = (a 1)⁻¹ • (a 1 • y) := by rw [← h2]
      _ = y := inv_smul_smul₀ h1 y
  have ha0' : a 0 = 0 := by
    rw [ha1, zero_smul, add_zero, smul_eq_zero] at ha0
    exact ha0.resolve_right hx
  intro i; fin_cases i <;> [exact ha0'; exact ha1]

private lemma rankOneNilpotents_mapsTo_and_surjOn (hX : 3 ≤ Module.rank 𝕜 X)
    {ψ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hψ0 : ψ 0 = 0)
    (hψ_maps : Set.MapsTo ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_surj : Set.SurjOn ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N])) :
    Set.MapsTo ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) ∧
      Set.SurjOn ψ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) := by
  refine ⟨fun M hM ↦ ?_, fun S hS ↦ ?_⟩
  · rcases hψ_maps (Set.mem_insert_of_mem 0 hM) with h0 | hmem
    · exfalso
      obtain ⟨N, hN, hli⟩ := exists_li_rankOneNilpotent hX hM
      have hdep : ¬ LinearIndependent 𝕜 ![ψ M, ψ N] := fun hli' ↦ by
        have h1 := Fintype.linearIndependent_iff.mp hli' ![(1 : 𝕜), 0]
          (by simp [Fin.sum_univ_two, h0]) 0
        exact one_ne_zero h1
      exact ((hψ_dep M N hM hN).mpr hdep) hli
    · exact hmem
  · obtain ⟨T, hT, hψT⟩ := hψ_surj (Set.mem_insert_of_mem 0 hS)
    rcases hT with rfl | hTmem
    · exfalso
      have hS0 : S = 0 := by rw [← hψT, hψ0]
      have hrk := hS.1; rw [isRankOneOp_def, hS0] at hrk; simp at hrk
    · exact ⟨T, hTmem, hψT⟩

/-- **Adjacency-preserving maps on rank-one nilpotents (infinite-dimensional case)**: on an
infinite-dimensional real or complex Banach space $\mathcal{X}$, every surjective map
$\psi : \mathcal{N}_1(\mathcal{X}) \cup \{0\} \to \mathcal{N}_1(\mathcal{X}) \cup \{0\}$ with
$\psi(0) = 0$ preserving linear dependence and rank-one adjacency $\sim$ in both directions has
either the direct form $\psi(T) = \lambda(T) A T A^{-1}$ with
$A : \mathcal{X} \simeq \mathcal{X}$ bounded linear or conjugate-linear, or $\mathcal{X}$ is
reflexive and $\psi$ has the dual form $\psi(T) = \lambda(T) A T' A^{-1}$ with
$A : \mathcal{X}^* \simeq \mathcal{X}$ bounded linear or conjugate-linear. -/
theorem prop_DHB_infiniteDim [CompleteSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (ψ : (X →L[𝕜] X) → (X →L[𝕜] X))
    (hψ0 : ψ 0 = 0)
    (hψ_maps : Set.MapsTo ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_surj : Set.SurjOn ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N))) :
    (∃ (A : X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ T ∈ rankOneNilpotents 𝕜 X,
        ψ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
    (∃ (A : X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ T ∈ rankOneNilpotents 𝕜 X,
        ψ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      ((∃ (A : StrongDual 𝕜 X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
        ∀ T ∈ rankOneNilpotents 𝕜 X,
          ψ T = lam T • (A.toContinuousLinearMap.comp
            ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))) ∨
       (∃ (A : StrongDual 𝕜 X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
        ∀ T ∈ rankOneNilpotents 𝕜 X,
          ψ T = lam T • (A.toContinuousLinearMap.comp
            ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))))) := by
  have hX : 3 ≤ Module.rank 𝕜 X := three_le_rank_of_not_finiteDimensional hinf
  obtain ⟨hψ_maps', hψ_surj'⟩ :=
    rankOneNilpotents_mapsTo_and_surjOn hX hψ0 hψ_maps hψ_surj hψ_dep
  rcases step3_dichotomy hX hψ_maps' hψ_surj' hψ_dep hψ_adj with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
  · obtain ⟨τ, A, hA_ray, hfg, hgf⟩ := direct_semilinear_data hX hψ_surj' hψ_dep hLL hRR
    rcases upgrade_direct_semilinear_banach hinf A
      (fun f hf ↦ let ⟨g, hg, _, hker⟩ := hfg f hf; ⟨g, hg, hker⟩) hgf with ⟨E, hEA⟩ | ⟨E, hEA⟩
    · refine Or.inl ⟨E, direct_conj_witness A hA_ray hfg
        (fun T ↦ E.toContinuousLinearMap.comp (T.comp E.symm.toContinuousLinearMap))
        fun x f hf g hker ↦ ?_⟩
      obtain ⟨c, hc, hce⟩ := direct_linear_rankOne_conj E hf fun z ↦ by rw [hEA z]; exact hker z
      have h1 := hce x; rw [hEA x, ← rankOneOp_def, ← rankOneOp_def] at h1; exact ⟨c, hc, h1⟩
    · refine Or.inr (Or.inl ⟨E, direct_conj_witness A hA_ray hfg
        (fun T ↦ E.toContinuousLinearMap.comp (T.comp E.symm.toContinuousLinearMap))
        fun x f hf g hker ↦ ?_⟩)
      obtain ⟨c, hc, hce⟩ := direct_antilinear_rankOne_conj E hf fun z ↦ by rw [hEA z]; exact hker z
      have h1 := hce x; rw [hEA x, ← rankOneOp_def, ← rankOneOp_def] at h1; exact ⟨c, hc, h1⟩
  · obtain ⟨τ₁, B, hB_ray, hfy, hyf⟩ := dual_semilinear_data hX hψ_surj' hψ_dep hLR hRL
    obtain ⟨hrefl, hE⟩ := upgrade_dual_semilinear_banach hinf B
      (fun f hf ↦ let ⟨y, hy, _, hker⟩ := hfy f hf; ⟨y, hy, hker⟩) hyf
    refine Or.inr (Or.inr ⟨hrefl, ?_⟩)
    rcases hE with ⟨E, hBE, hscale, hconj⟩ | ⟨E, hBE, hscale, hconj⟩
    · exact Or.inl ⟨E, dual_conj_witness (RingHom.id 𝕜) B hB_ray hfy E hBE hscale
        (fun T ↦ E.toContinuousLinearMap.comp ((T.precomp 𝕜).comp E.symm.toContinuousLinearMap))
        fun x f ↦ by simpa only [rankOneOp_def] using hconj x f⟩
    · exact Or.inr ⟨E, dual_conj_witness (starRingEnd 𝕜) B hB_ray hfy E hBE hscale
        (fun T ↦ E.toContinuousLinearMap.comp ((T.precomp 𝕜).comp E.symm.toContinuousLinearMap))
        fun x f ↦ by simpa only [rankOneOp_def] using hconj x f⟩

/-- **Adjacency-preserving maps on rank-one nilpotents (finite-dimensional case)**: on a
finite-dimensional real or complex normed space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$, every
surjective map $\psi : \mathcal{N}_1(\mathcal{X}) \cup \{0\} \to \mathcal{N}_1(\mathcal{X}) \cup
\{0\}$ with $\psi(0) = 0$ preserving linear dependence and rank-one adjacency $\sim$ in both
directions has either the direct semilinear form $\psi(T) w = \lambda(T) A (T (A^{-1} w))$ with
$A : \mathcal{X} \simeq_{\tau} \mathcal{X}$, or the dual semilinear form
$\psi(T) w = \lambda(T) A (T' (A^{-1} w))$ with $A : \mathcal{X}^* \simeq_{\tau} \mathcal{X}$,
for a field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$. -/
theorem prop_DHB_finDim [FiniteDimensional 𝕜 X] (hX : 3 ≤ Module.finrank 𝕜 X)
    (ψ : (X →L[𝕜] X) → (X →L[𝕜] X))
    (hψ0 : ψ 0 = 0)
    (hψ_maps : Set.MapsTo ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_surj : Set.SurjOn ψ (insert 0 (rankOneNilpotents 𝕜 X)) (insert 0 (rankOneNilpotents 𝕜 X)))
    (hψ_dep : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : X →L[𝕜] X, M ∈ rankOneNilpotents 𝕜 X → N ∈ rankOneNilpotents 𝕜 X →
      (RankOneAdj M N ↔ RankOneAdj (ψ M) (ψ N))) :
    (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
      (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
      (A : X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ (T : X →L[𝕜] X) (v : X), T ∈ rankOneNilpotents 𝕜 X →
        (ψ T) (A v) = lam T • A (T v)) ∨
    (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
      (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
      (A : StrongDual 𝕜 X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T ∈ rankOneNilpotents 𝕜 X, lam T ≠ 0) ∧
      ∀ (T : X →L[𝕜] X) (f : StrongDual 𝕜 X), T ∈ rankOneNilpotents 𝕜 X →
        (ψ T) (A f) = lam T • A ((T.precomp 𝕜) f)) := by
  have hXr : 3 ≤ Module.rank 𝕜 X := three_le_rank_of_three_le_finrank hX
  obtain ⟨hψ_maps', hψ_surj'⟩ :=
    rankOneNilpotents_mapsTo_and_surjOn hXr hψ0 hψ_maps hψ_surj hψ_dep
  rcases step3_dichotomy hXr hψ_maps' hψ_surj' hψ_dep hψ_adj with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
  · obtain ⟨τ, A, hA_ray, hfg, _⟩ := direct_semilinear_data hXr hψ_surj' hψ_dep hLL hRR
    have := ringHomInvPairOfEquiv τ; have := ringHomInvPairSymmOfEquiv τ
    let conjOp : (X →L[𝕜] X) → X →L[𝕜] X := fun T ↦
      { toLinearMap := (A.toLinearMap.comp T.toLinearMap).comp A.symm.toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional _ }
    obtain ⟨lam, hlam, hψ⟩ := direct_conj_witness A hA_ray hfg conjOp fun x f hf g hker ↦ by
      obtain ⟨c, hc, hconj⟩ := direct_semilinear_rankOne_conj_finDim A hf hker
      refine ⟨c, hc, ContinuousLinearMap.ext fun w ↦ ?_⟩
      change A ((rankOneOp x f) (A.symm w)) = c • (rankOneOp (A x) g) w
      simpa only [rankOneOp_def] using hconj x w
    exact Or.inl ⟨τ, ringHomInvPairOfEquiv τ, ringHomInvPairSymmOfEquiv τ, A, lam, hlam,
      fun T v hT ↦ by
        have h1 := congrArg (· (A v)) (hψ T hT)
        simp only [conjOp, smul_apply, ContinuousLinearMap.coe_mk',
          LinearMap.comp_apply, LinearEquiv.coe_coe, A.symm_apply_apply] at h1
        exact h1⟩
  · obtain ⟨τ₁, B, hB_ray, hfy, _⟩ := dual_semilinear_data hXr hψ_surj' hψ_dep hLR hRL
    have := ringHomInvPairOfEquiv τ₁; have := ringHomInvPairSymmOfEquiv τ₁
    obtain ⟨E, hBE, hscale, htr⟩ := dual_semilinear_preAdjoint_finDim B
    let conjOp : (X →L[𝕜] X) → X →L[𝕜] X := fun T ↦
      { toLinearMap := (E.toLinearMap.comp (T.precomp 𝕜).toLinearMap).comp E.symm.toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional _ }
    obtain ⟨lam, hlam, hψ⟩ := dual_conj_witness τ₁.toRingHom B hB_ray hfy E hBE hscale
      conjOp fun x f ↦ ContinuousLinearMap.ext fun w ↦ by
        change E (((rankOneOp x f).precomp 𝕜) (E.symm w)) = (rankOneOp (E f) (B x)) w
        simpa only [rankOneOp_def] using htr x f w
    exact Or.inr ⟨τ₁, ringHomInvPairOfEquiv τ₁, ringHomInvPairSymmOfEquiv τ₁, E, lam, hlam,
      fun T f hT ↦ by
        have h1 := congrArg (· (E f)) (hψ T hT)
        simp only [conjOp, smul_apply, ContinuousLinearMap.coe_mk',
          LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply] at h1
        exact h1⟩

end MainProposition

/-! ### 6. Finite-Dimensional Matrix Corollary (`prop:DHB`, Matrix Part) -/

section MatrixProposition

/-- A square matrix $M \in M_n(K)$ is a rank-one nilpotent if $\mathrm{rank}(M) = 1$ and $M$
is nilpotent. -/
@[expose] def IsRankOneNilpMat {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  M.rank = 1 ∧ IsNilpotent M

/-- Definitional expansion of `IsRankOneNilpMat`. -/
theorem isRankOneNilpMat_def {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    IsRankOneNilpMat M = (M.rank = 1 ∧ IsNilpotent M) := rfl

/-- Characterization of `IsRankOneNilpMat`. -/
@[simp, grind =] theorem isRankOneNilpMat_iff {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    IsRankOneNilpMat M ↔ M.rank = 1 ∧ IsNilpotent M := Iff.rfl

private noncomputable def matCLMEquiv (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
  Matrix.toLin'.trans LinearMap.toContinuousLinearMap

private lemma matCLMEquiv_pow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    (matCLMEquiv 𝕜 n M) ^ k = matCLMEquiv 𝕜 n (M ^ k) := by
  ext1 v
  have hpow : ∀ m : ℕ,
      (((matCLMEquiv 𝕜 n M) ^ m : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : Module.End 𝕜 (Fin n → 𝕜)) =
        (Matrix.toLin' M) ^ m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, ih]; rfl
  change (((matCLMEquiv 𝕜 n M) ^ k : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : Module.End 𝕜 (Fin n → 𝕜)) v =
    (Matrix.toLin' (M ^ k)) v
  rw [hpow k, matrixToLin'_pow]

private lemma isRankOneNilpMat_iff_mem_rankOneNilpotents {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    IsRankOneNilpMat M ↔ matCLMEquiv 𝕜 n M ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := by
  rw [isRankOneNilpMat_iff, mem_rankOneNilpotents_iff, isRankOneOp_def]
  refine and_congr ?_ ?_
  · have hlin : ((matCLMEquiv 𝕜 n M : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
        Module.End 𝕜 (Fin n → 𝕜)) = Matrix.toLin' M := rfl
    rw [hlin, ← Module.finrank_eq_rank, Nat.cast_eq_one (R := Cardinal)]; rfl
  · refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [matCLMEquiv_pow, hk, map_zero]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, (matCLMEquiv 𝕜 n).injective (by rw [← matCLMEquiv_pow, hk, map_zero])⟩⟩

/-- **Adjacency-preserving maps on rank-one nilpotent matrices**: for $n \ge 3$ and
$\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, every surjective map
$\psi : \mathcal{N}_1 \cup \{0\} \to \mathcal{N}_1 \cup \{0\}$ (with $\psi(0) = 0$) preserving
linear dependence and rank-one adjacency $\sim$ in both directions has either the form
$\psi(T) = \lambda(T) A \tau(T) A^{-1}$ or
$\psi(T) = \lambda(T) A \tau(T)^{\mathrm{tr}} A^{-1}$ for an invertible $A \in M_n(\mathbb{F})$,
a field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$, and
$\lambda : \mathcal{N}_1 \to \mathbb{F}^\times$. -/
theorem prop_DHB_matrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 3 ≤ n)
    (ψ : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hψ0 : ψ 0 = 0)
    (hψ_maps : Set.MapsTo ψ (insert 0 {M | IsRankOneNilpMat M})
      (insert 0 {M | IsRankOneNilpMat M}))
    (hψ_surj : Set.SurjOn ψ (insert 0 {M | IsRankOneNilpMat M})
      (insert 0 {M | IsRankOneNilpMat M}))
    (hψ_dep : ∀ M N : Matrix (Fin n) (Fin n) 𝕜, IsRankOneNilpMat M → IsRankOneNilpMat N →
      (¬ LinearIndependent 𝕜 ![M, N] ↔ ¬ LinearIndependent 𝕜 ![ψ M, ψ N]))
    (hψ_adj : ∀ M N : Matrix (Fin n) (Fin n) 𝕜, IsRankOneNilpMat M → IsRankOneNilpMat N →
      (RankOneAdj (Matrix.toLin' M).toContinuousLinearMap
        (Matrix.toLin' N).toContinuousLinearMap ↔
       RankOneAdj (Matrix.toLin' (ψ M)).toContinuousLinearMap
        (Matrix.toLin' (ψ N)).toContinuousLinearMap)) :
    (∃ (A : Matrix (Fin n) (Fin n) 𝕜) (τ : 𝕜 ≃+* 𝕜)
      (lam : Matrix (Fin n) (Fin n) 𝕜 → 𝕜),
      IsUnit A ∧ (∀ T, IsRankOneNilpMat T → lam T ≠ 0) ∧
      ∀ T, IsRankOneNilpMat T → ψ T = lam T • (A * T.map τ * A⁻¹)) ∨
    (∃ (A : Matrix (Fin n) (Fin n) 𝕜) (τ : 𝕜 ≃+* 𝕜)
      (lam : Matrix (Fin n) (Fin n) 𝕜 → 𝕜),
      IsUnit A ∧ (∀ T, IsRankOneNilpMat T → lam T ≠ 0) ∧
      ∀ T, IsRankOneNilpMat T → ψ T = lam T • (A * (T.map τ).transpose * A⁻¹)) := by
  let E := matCLMEquiv 𝕜 n
  let ψ_op : ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
    fun T ↦ E (ψ (E.symm T))
  have hM_of : ∀ T, T ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) → IsRankOneNilpMat (E.symm T) :=
    fun T hT ↦ by rwa [isRankOneNilpMat_iff_mem_rankOneNilpotents, E.apply_symm_apply]
  have hli_iff : ∀ M N : Matrix (Fin n) (Fin n) 𝕜,
      LinearIndependent 𝕜 ![M, N] ↔ LinearIndependent 𝕜 ![E M, E N] := fun M N ↦ by
    rw [show ![E M, E N] = E.toLinearMap ∘ ![M, N] by ext i; fin_cases i <;> rfl]
    exact (E.toLinearMap.linearIndependent_iff E.ker).symm
  have hmat_rep : ∀ {τ : 𝕜 ≃+* 𝕜} [RingHomInvPair τ.toRingHom τ.symm.toRingHom]
      [RingHomInvPair τ.symm.toRingHom τ.toRingHom]
      (L : (Fin n → 𝕜) ≃ₛₗ[τ.toRingHom] (Fin n → 𝕜)),
      ∃ A : Matrix (Fin n) (Fin n) 𝕜, IsUnit A ∧
        (∀ v : Fin n → 𝕜, L v = A.mulVec (τ ∘ v)) ∧
        (∀ w : Fin n → 𝕜, τ ∘ L.symm w = A⁻¹.mulVec w) := by
    intro τ _ _ L
    let e := Pi.basisFun 𝕜 (Fin n)
    let A : Matrix (Fin n) (Fin n) 𝕜 := fun i j ↦ L (e j) i
    let B : Matrix (Fin n) (Fin n) 𝕜 := fun i j ↦ L.symm (e j) i
    have hA : ∀ v : Fin n → 𝕜, L v = A.mulVec (τ ∘ v) := fun v ↦ by
      conv_lhs => rw [← e.sum_repr v]
      rw [map_sum]; ext i
      simp only [Finset.sum_apply, L.map_smulₛₗ, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Function.comp_apply, A]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hB : ∀ w : Fin n → 𝕜, τ ∘ L.symm w = (B.map τ).mulVec w := fun w ↦ by
      have hsymm : L.symm w = ∑ j : Fin n, τ.symm (w j) • L.symm (e j) := by
        conv_lhs => rw [← e.sum_repr w]
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ L.symm.map_smulₛₗ (w j) (e j)
      ext i
      simp only [Function.comp_apply, hsymm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, τ.apply_symm_apply, Matrix.mulVec, dotProduct, B]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hAB : A * B.map τ = 1 := by
      ext i j
      have h2 := congrFun (show A.mulVec ((B.map τ).mulVec (e j)) = e j by
        rw [← hB (e j), ← hA (L.symm (e j)), L.apply_symm_apply]) i
      rw [Matrix.mulVec_mulVec] at h2
      simpa [e, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    exact ⟨A, isUnit_iff_exists_inv.mpr ⟨B.map τ, hAB⟩, hA, fun w ↦ by
      rw [hB w, ← Matrix.inv_eq_right_inv hAB]⟩
  rcases prop_DHB_finDim (by simpa using hn) ψ_op (by simp [ψ_op, hψ0])
    (by
      rintro T (rfl | hT)
      · left; simp [ψ_op, hψ0]
      · rcases hψ_maps (Set.mem_insert_of_mem 0 (hM_of T hT)) with h0 | hmem
        · left; simp [ψ_op, h0]
        · right; exact (isRankOneNilpMat_iff_mem_rankOneNilpotents _).mp hmem)
    (by
      rintro S (rfl | hS)
      · exact ⟨0, Set.mem_insert _ _, by simp [ψ_op, hψ0]⟩
      · obtain ⟨M, hM, hψM⟩ := hψ_surj (Set.mem_insert_of_mem 0 (hM_of S hS))
        rcases hM with rfl | hMmem
        · refine ⟨0, Set.mem_insert _ _, ?_⟩
          dsimp only [ψ_op]; rw [map_zero, hψM, E.apply_symm_apply]
        · refine ⟨E M, Set.mem_insert_of_mem 0
              ((isRankOneNilpMat_iff_mem_rankOneNilpotents M).mp hMmem), ?_⟩
          dsimp only [ψ_op]; rw [E.symm_apply_apply, hψM, E.apply_symm_apply])
    (fun T S hT hS ↦ by
      have h1 := hψ_dep (E.symm T) (E.symm S) (hM_of T hT) (hM_of S hS)
      rwa [hli_iff, hli_iff, E.apply_symm_apply, E.apply_symm_apply] at h1)
    (fun T S hT hS ↦ by
      have h1 := hψ_adj (E.symm T) (E.symm S) (hM_of T hT) (hM_of S hS)
      have hET : (Matrix.toLin' (E.symm T)).toContinuousLinearMap = T := E.apply_symm_apply T
      have hES : (Matrix.toLin' (E.symm S)).toContinuousLinearMap = S := E.apply_symm_apply S
      rwa [hET, hES] at h1) with
    ⟨τ, _, _, A_op, lam_op, hlam_ne, hform⟩ | ⟨τ, _, _, E_op, lam_op, hlam_ne, hform⟩
  · have := ringHomInvPairOfEquiv τ; have := ringHomInvPairSymmOfEquiv τ
    obtain ⟨A, hAunit, hA_apply, hA_symm⟩ := hmat_rep (τ := τ) A_op
    refine Or.inl ⟨A, τ, fun T ↦ lam_op (E T), hAunit, fun T hT ↦
        hlam_ne (E T) ((isRankOneNilpMat_iff_mem_rankOneNilpotents T).mp hT), fun T hT ↦ ?_⟩
    apply Matrix.toLin'.injective; refine LinearMap.ext fun w ↦ ?_
    have h1 := hform (E T) (A_op.symm w) ((isRankOneNilpMat_iff_mem_rankOneNilpotents T).mp hT)
    rw [A_op.apply_symm_apply] at h1
    have hlhs : (ψ_op (E T)) w = (Matrix.toLin' (ψ T)) w := by
      dsimp only [ψ_op]; rw [E.symm_apply_apply]; rfl
    have hTmap : τ ∘ T.mulVec (A_op.symm w) = (T.map τ).mulVec (τ ∘ A_op.symm w) := by
      ext i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply]
    rw [hlhs] at h1
    rw [h1, show (E T) (A_op.symm w) = T.mulVec (A_op.symm w) from rfl, hA_apply, hTmap, hA_symm]
    simp only [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec, mul_assoc]
  · have := ringHomInvPairOfEquiv τ; have := ringHomInvPairSymmOfEquiv τ
    let e := Pi.basisFun 𝕜 (Fin n)
    let eDual : (Fin n → 𝕜) ≃ₗ[𝕜] StrongDual 𝕜 (Fin n → 𝕜) :=
      { toFun := fun v ↦ (∑ j : Fin n, v j • e.coord j).toContinuousLinearMap
        invFun := fun f j ↦ f (e j)
        left_inv := fun v ↦ by ext j; simp [e, Pi.single_apply]
        right_inv := fun f ↦ by
          ext v
          change (∑ j : Fin n, f (e j) • e.coord j) v = f v
          conv_rhs => rw [← e.sum_repr v]
          simp [e, mul_comm]
        map_add' := fun u v ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by ext w; simp [mul_assoc, Finset.mul_sum] }
    let L_dual : (Fin n → 𝕜) ≃ₛₗ[τ.toRingHom] (Fin n → 𝕜) :=
      { toFun := fun u ↦ E_op (eDual u)
        invFun := fun v ↦ eDual.symm (E_op.symm v)
        left_inv := fun u ↦ by dsimp only; rw [E_op.symm_apply_apply, eDual.symm_apply_apply]
        right_inv := fun v ↦ by dsimp only; rw [eDual.apply_symm_apply, E_op.apply_symm_apply]
        map_add' := fun u v ↦ by rw [map_add, map_add]
        map_smul' := fun c u ↦ by rw [eDual.map_smul, E_op.map_smulₛₗ] }
    obtain ⟨A, hAunit, hE_apply, hE_symm⟩ := hmat_rep L_dual
    refine Or.inr ⟨A, τ, fun T ↦ lam_op (E T), hAunit, fun T hT ↦
        hlam_ne (E T) ((isRankOneNilpMat_iff_mem_rankOneNilpotents T).mp hT), fun T hT ↦ ?_⟩
    apply Matrix.toLin'.injective; refine LinearMap.ext fun w ↦ ?_
    have h1 := hform (E T) (E_op.symm w) ((isRankOneNilpMat_iff_mem_rankOneNilpotents T).mp hT)
    rw [E_op.apply_symm_apply] at h1
    have hlhs : (ψ_op (E T)) w = (Matrix.toLin' (ψ T)) w := by
      dsimp only [ψ_op]; rw [E.symm_apply_apply]; rfl
    have hvec : τ ∘ eDual.symm (((E T).precomp 𝕜) (E_op.symm w)) =
        (T.map τ).transpose.mulVec (A⁻¹.mulVec w) := by
      ext j
      have hTej : T.mulVec (e j) = ∑ k : Fin n, T k j • e k := by
        ext k; simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply, e]
      have hsymm_k : ∀ k : Fin n, τ ((E_op.symm w) (e k)) = (A⁻¹.mulVec w) k := fun k ↦
        congrFun (hE_symm w) k
      change τ ((E_op.symm w) (T.mulVec (e j))) = _
      rw [hTej, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, map_mul, hsymm_k, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.map_apply]
    have heqE : E_op (((E T).precomp 𝕜) (E_op.symm w)) =
        L_dual (eDual.symm (((E T).precomp 𝕜) (E_op.symm w))) :=
      congrArg E_op (eDual.apply_symm_apply _).symm
    rw [hlhs, heqE] at h1
    rw [h1, hE_apply, hvec]
    simp only [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec, mul_assoc]

end MatrixProposition

end Papers.arxiv_2402_19130
