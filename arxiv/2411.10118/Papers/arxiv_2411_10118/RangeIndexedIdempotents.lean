module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2411_10118.ComplementedSandwiches

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Range-Indexed Idempotents, Canonical Block Operators, and Semigroup-Bimodule Structure

This module formalizes Section 3.1 (Lemma 3.1, Lemma 3.2, and Theorem 3.3) of Surender K. Jain,
André Leroy, and Ajit Iqbal Singh, *Products of Idempotents in Banach Algebras of Operators*
(`arXiv:2411.10118v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10118.exists_properComplemented_ge_topologicalClosure_range`,
  `Papers.arxiv_2411_10118.exists_isLocalBlockRep`: proper complemented superspace above
  $\overline{\mathcal{R}(T)}$ and existence of local block representations.
* `Papers.arxiv_2411_10118.localBlockIdemp`, `Papers.arxiv_2411_10118.localBlockResidual`,
  `Papers.arxiv_2411_10118.isIdempotentElem_iff_blocks`,
  `Papers.arxiv_2411_10118.blocks_of_isIdempotentElem_of_le_range`,
  `Papers.arxiv_2411_10118.ker_coe_eq_sup_add_of_range_le`,
  `Papers.arxiv_2411_10118.mem_idempotentsRangeLe_iff_blocks`,
  `Papers.arxiv_2411_10118.idempotent_upper_range_tfae`, and
  `Papers.arxiv_2411_10118.mem_idempotentsWithRange_iff_blocks`: $2 \times 2$ block calculus of
  idempotents, ranges, and nullspaces.
* `Papers.arxiv_2411_10118.idempotentsWithRangeSubsemigroup`,
  `Papers.arxiv_2411_10118.exists_mul_ne_comm_in_idempotentsWithRange`,
  `Papers.arxiv_2411_10118.mul_mem_idempotentsRangeLe_of_left`,
  `Papers.arxiv_2411_10118.mul_mem_idempotentsRangeLe_of_right`,
  `Papers.arxiv_2411_10118.biUnion_closedComplemented_idempotentsRangeLe`, and
  `Papers.arxiv_2411_10118.biUnion_properComplementedSubspaces_idempotentsRangeLe`: right-zero
  non-commutative semigroup $\mathcal{E}_K$, bimodule stability of $\widetilde{\mathcal{E}_K}$,
  and increasing union structure.

## Source correspondence

* Section 3.1 (`\ref{subsec:2}`, lines 496–677): Lemma 3.1,
  `\label{classification of idempotent according to range}` (Lemma 3.2), and `\label{tm:1}`
  (Theorem 3.3 and the union identity for $\{\widetilde{\mathcal{E}_{\mathcal{K}}}\}$).

## Formalization Notes

* Section 3.1, line 677 in `arXiv:2411.10118v1`:
  $\bigcup_{\mathcal{K} \in \widehat{\mathcal{K}}} \widetilde{\mathcal{E}_{\mathcal{K}}} =
  \mathcal{E} \setminus \{I_X\}$ since every $\mathcal{K} \in \widehat{\mathcal{K}}$ is a proper
  subspace (`one_notMem_biUnion_properComplementedSubspaces_idempotentsRangeLe`), whereas union
  over all complemented subspaces equals $\mathcal{E}$
  (`biUnion_closedComplemented_idempotentsRangeLe`).
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped Pointwise

/-! ### 1. Proper Complemented Superspaces and Local Block Representations (Lemma 3.1) -/

section Lemma31

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Any nonzero continuous linear operator has a nonzero range. -/
theorem range_ne_bot_of_ne_zero {T : X →L[ℂ] X} (hT : T ≠ 0) :
    LinearMap.range (T : X →ₗ[ℂ] X) ≠ ⊥ :=
  fun hbot => hT (ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, rfl⟩))

/-- If `T` has a nonzero left annihilator, the closure of its range is a proper subspace. -/
theorem topologicalClosure_range_ne_top_of_hasNonzeroLeftAnnihilator {T : X →L[ℂ] X}
    (hT : HasNonzeroLeftAnnihilator T) :
    (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ := by
  rcases hasNonzeroLeftAnnihilator_iff.mp hT with ⟨A, hA0, hAT⟩
  intro htop
  have hle_ker : LinearMap.range (T : X →ₗ[ℂ] X) ≤ LinearMap.ker (A : X →ₗ[ℂ] X) := by
    rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAT x
  have hcl_le := Submodule.topologicalClosure_minimal _ hle_ker A.isClosed_ker
  rw [htop] at hcl_le
  exact hA0 (ContinuousLinearMap.ext fun x => hcl_le trivial)

private lemma exists_hyperplane_isTopCompl_ge_of_isClosed_ne_top {M : Submodule ℂ X}
    (hM_closed : IsClosed (M : Set X)) (hM_top : M ≠ ⊤) :
    ∃ (K L : Submodule ℂ X), M ≤ K ∧ K ≠ ⊤ ∧ K.IsTopCompl L := by
  have h_not_univ : (M : Set X) ≠ Set.univ := fun huniv => hM_top <| Submodule.ext fun x =>
    ⟨fun _ => trivial, fun _ => show x ∈ (M : Set X) by rw [huniv]; trivial⟩
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr h_not_univ
  have hx₀M : x₀ ∉ M := hx₀
  have : IsClosed (M : Set X) := hM_closed
  let q : X ⧸ M := Submodule.Quotient.mk x₀
  have hq0 : q ≠ 0 := fun h0 => hx₀M ((Submodule.Quotient.mk_eq_zero M).mp h0)
  obtain ⟨g, -, hgq⟩ := exists_dual_vector ℂ q (norm_ne_zero_iff.mpr hq0)
  let f : StrongDual ℂ X := g.comp M.mkQL
  have hfx₀ : f x₀ ≠ 0 := by
    change g q ≠ 0; rw [hgq]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq0)
  let u : X := (f x₀)⁻¹ • x₀
  have hfu : f u = 1 := by simp [u, map_smul, inv_mul_cancel₀ hfx₀]
  have hu0 : u ≠ 0 := fun hu => zero_ne_one ((map_zero f).symm.trans (hu ▸ hfu))
  let P : X →L[ℂ] X := f.smulRight u
  have hP_idem : IsIdempotentElem P := by
    ext x; change f (f x • u) • u = f x • u; rw [map_smul, hfu, smul_eq_mul, mul_one]
  have hP_ker : LinearMap.ker (P : X →ₗ[ℂ] X) = LinearMap.ker (f : X →ₗ[ℂ] ℂ) := by
    ext x; change f x • u = 0 ↔ f x = 0; simp [smul_eq_zero, hu0]
  refine ⟨LinearMap.ker (f : X →ₗ[ℂ] ℂ), LinearMap.range (P : X →ₗ[ℂ] X), ?_, ?_, ?_⟩
  · intro y hy; change g (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hy, map_zero]
  · intro hker_top
    have hx₀_ker : x₀ ∈ LinearMap.ker (f : X →ₗ[ℂ] ℂ) := by rw [hker_top]; trivial
    exact hfx₀ hx₀_ker
  · rw [← hP_ker]; exact hP_idem.isTopCompl.symm

/-- For any nonzero operator `T` on a complex normed space with a nonzero left annihilator, its
range is nonzero, the closure of its range is proper, and there exists a proper complemented
subspace containing that closure. -/
theorem exists_properComplemented_ge_topologicalClosure_range {T : X →L[ℂ] X}
    (hT0 : T ≠ 0) (hT_left : HasNonzeroLeftAnnihilator T) :
    LinearMap.range (T : X →ₗ[ℂ] X) ≠ ⊥ ∧
      (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ ∧
      ∃ K ∈ properComplementedSubspaces ℂ X,
        (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≤ K := by
  have hK₀ := range_ne_bot_of_ne_zero hT0
  have hK₁ := topologicalClosure_range_ne_top_of_hasNonzeroLeftAnnihilator hT_left
  obtain ⟨K, L, hle, hK_top, hKL⟩ := exists_hyperplane_isTopCompl_ge_of_isClosed_ne_top
    (LinearMap.range (T : X →ₗ[ℂ] X)).isClosed_topologicalClosure hK₁
  have hK_bot : K ≠ ⊥ := fun hbot => hK₀ <| le_bot_iff.mp <|
    (LinearMap.range (T : X →ₗ[ℂ] X)).le_topologicalClosure.trans (hle.trans hbot.le)
  exact ⟨hK₀, hK₁, K, mem_properComplementedSubspaces_iff.mpr
    ⟨hK_bot, hK_top, hKL.closedComplemented⟩, hle⟩

/-- Every nonzero continuous linear operator on a complex normed space with a nonzero left
annihilator admits a local block representation. -/
theorem exists_isLocalBlockRep {T : X →L[ℂ] X}
    (hT0 : T ≠ 0) (hT_left : HasNonzeroLeftAnnihilator T) :
    ∃ K L : Submodule ℂ X, IsLocalBlockRep T K L := by
  obtain ⟨-, -, K, hK, hle⟩ := exists_properComplemented_ge_topologicalClosure_range hT0 hT_left
  obtain ⟨L, hKL⟩ := mem_properComplementedSubspaces_iff_exists_isProperTopCompl.mp hK
  exact ⟨K, L, isLocalBlockRep_iff.mpr ⟨hT0, hT_left, hKL, hle⟩⟩

end Lemma31

/-! ### 2. Block Classification of Idempotents by Range and Canonical Block Operators -/

section CanonicalBlockOps

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {K L : Submodule 𝕜 X}

/-- The canonical idempotent $Q_B = \begin{bmatrix} I_K & B \\ 0 & 0 \end{bmatrix}$ with range `K`
associated to `B : L →L[𝕜] K` on `X = K ⊕ L`. -/
noncomputable def localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) : X →L[𝕜] X :=
  blockOp hKL (.id 𝕜 K) B 0 0

theorem localBlockIdemp_def (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    localBlockIdemp hKL B = blockOp hKL (.id 𝕜 K) B 0 0 := by rfl

@[simp, grind =] theorem block11_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    block11 hKL (localBlockIdemp hKL B) = .id 𝕜 K := by rw [localBlockIdemp_def, block11_blockOp]

@[simp, grind =] theorem block12_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    block12 hKL (localBlockIdemp hKL B) = B := by rw [localBlockIdemp_def, block12_blockOp]

@[simp, grind =] theorem block21_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    block21 hKL (localBlockIdemp hKL B) = 0 := by rw [localBlockIdemp_def, block21_blockOp]

@[simp, grind =] theorem block22_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    block22 hKL (localBlockIdemp hKL B) = 0 := by rw [localBlockIdemp_def, block22_blockOp]

@[simp] theorem localBlockIdemp_apply_left (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) (k : K) :
    localBlockIdemp hKL B (k : X) = (k : X) := by rw [localBlockIdemp_def]; simp

@[simp] theorem localBlockIdemp_apply_right (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) (l : L) :
    localBlockIdemp hKL B (l : X) = (B l : X) := by rw [localBlockIdemp_def]; simp

theorem mem_idempotentsWithRange_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    localBlockIdemp hKL B ∈ idempotentsWithRange K := by
  rw [localBlockIdemp_def, mem_idempotentsWithRange_blockOp_iff]; exact ⟨rfl, rfl, rfl⟩

@[simp] theorem isIdempotentElem_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    IsIdempotentElem (localBlockIdemp hKL B) :=
  (mem_idempotentsWithRange_iff.mp (mem_idempotentsWithRange_localBlockIdemp hKL B)).1

@[simp] theorem range_localBlockIdemp (hKL : K.IsTopCompl L) (B : L →L[𝕜] K) :
    LinearMap.range (localBlockIdemp hKL B : X →ₗ[𝕜] X) = K :=
  (mem_idempotentsWithRange_iff.mp (mem_idempotentsWithRange_localBlockIdemp hKL B)).2

@[simp, grind =]
theorem localBlockIdemp_comp_localBlockIdemp (hKL : K.IsTopCompl L) (B₁ B₂ : L →L[𝕜] K) :
    localBlockIdemp hKL B₁ ∘L localBlockIdemp hKL B₂ = localBlockIdemp hKL B₂ := by
  rw [localBlockIdemp_def, localBlockIdemp_def, blockOp_comp]; simp

@[simp, grind =]
theorem localBlockIdemp_mul_localBlockIdemp (hKL : K.IsTopCompl L) (B₁ B₂ : L →L[𝕜] K) :
    localBlockIdemp hKL B₁ * localBlockIdemp hKL B₂ = localBlockIdemp hKL B₂ :=
  localBlockIdemp_comp_localBlockIdemp hKL B₁ B₂

@[simp, grind =] theorem localBlockIdemp_comp_upper (hKL : K.IsTopCompl L) (B : L →L[𝕜] K)
    (T₁ : K →L[𝕜] K) (T₂ : L →L[𝕜] K) :
    localBlockIdemp hKL B ∘L blockOp hKL T₁ T₂ 0 0 = blockOp hKL T₁ T₂ 0 0 := by
  rw [localBlockIdemp_def, blockOp_comp]; simp

@[simp, grind =] theorem localBlockIdemp_mul_upper (hKL : K.IsTopCompl L) (B : L →L[𝕜] K)
    (T₁ : K →L[𝕜] K) (T₂ : L →L[𝕜] K) :
    localBlockIdemp hKL B * blockOp hKL T₁ T₂ 0 0 = blockOp hKL T₁ T₂ 0 0 :=
  localBlockIdemp_comp_upper hKL B T₁ T₂

/-- The residual block operator
$T_{B,C,D} = \begin{bmatrix} T_1 - BC & T_2 - BD \\ C & D \end{bmatrix}$. -/
noncomputable def localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) : X →L[𝕜] X :=
  blockOp hKL (T₁ - B ∘L C) (T₂ - B ∘L D) C D

theorem localBlockResidual_def (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    localBlockResidual hKL T₁ T₂ B C D = blockOp hKL (T₁ - B ∘L C) (T₂ - B ∘L D) C D := by rfl

@[simp, grind =] theorem block11_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    block11 hKL (localBlockResidual hKL T₁ T₂ B C D) = T₁ - B ∘L C := by
  rw [localBlockResidual_def, block11_blockOp]

@[simp, grind =] theorem block12_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    block12 hKL (localBlockResidual hKL T₁ T₂ B C D) = T₂ - B ∘L D := by
  rw [localBlockResidual_def, block12_blockOp]

@[simp, grind =] theorem block21_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    block21 hKL (localBlockResidual hKL T₁ T₂ B C D) = C := by
  rw [localBlockResidual_def, block21_blockOp]

@[simp, grind =] theorem block22_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    block22 hKL (localBlockResidual hKL T₁ T₂ B C D) = D := by
  rw [localBlockResidual_def, block22_blockOp]

@[simp] theorem localBlockResidual_zero_zero (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) :
    localBlockResidual hKL T₁ T₂ B 0 0 = blockOp hKL T₁ T₂ 0 0 := by
  rw [localBlockResidual_def]; simp

@[simp, grind =] theorem localBlockIdemp_comp_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    localBlockIdemp hKL B ∘L localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0 := by
  rw [localBlockIdemp_def, localBlockResidual_def, blockOp_comp]; simp

@[simp, grind =] theorem localBlockIdemp_mul_localBlockResidual (hKL : K.IsTopCompl L)
    (T₁ : K →L[𝕜] K) (T₂ B : L →L[𝕜] K) (C : K →L[𝕜] L) (D : L →L[𝕜] L) :
    localBlockIdemp hKL B * localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0 :=
  localBlockIdemp_comp_localBlockResidual hKL T₁ T₂ B C D

end CanonicalBlockOps

section Lemma32

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- Characterization of idempotent operators in $2 \times 2$ block form on `X = K ⊕ L`. -/
theorem isIdempotentElem_iff_blocks (hKL : K.IsTopCompl L) (T : X →L[ℂ] X) :
    IsIdempotentElem T ↔
      block11 hKL T ∘L block11 hKL T + block12 hKL T ∘L block21 hKL T = block11 hKL T ∧
      block11 hKL T ∘L block12 hKL T + block12 hKL T ∘L block22 hKL T = block12 hKL T ∧
      block21 hKL T ∘L block11 hKL T + block22 hKL T ∘L block21 hKL T = block21 hKL T ∧
      block21 hKL T ∘L block12 hKL T + block22 hKL T ∘L block22 hKL T = block22 hKL T := by
  conv_lhs => rw [← blockOp_blocks hKL T]
  exact blockOp_isIdempotentElem_iff hKL _ _ _ _

/-- Sharp characterization of idempotents whose range contains `K`. -/
theorem isIdempotentElem_and_left_le_range_iff (hKL : K.IsTopCompl L) (T : X →L[ℂ] X) :
    IsIdempotentElem T ∧ K ≤ LinearMap.range (T : X →ₗ[ℂ] X) ↔
      block11 hKL T = .id ℂ K ∧ block12 hKL T ∘L block22 hKL T = 0 ∧
        block21 hKL T = 0 ∧ IsIdempotentElem (block22 hKL T) := by
  constructor
  · rintro ⟨hidem, hK⟩
    have hfix : ∀ k : K, T (k : X) = (k : X) := fun k => by
      rcases hK k.2 with ⟨x, hx⟩
      change T x = (k : X) at hx; rw [← hx]; exact DFunLike.congr_fun hidem x
    have h11 : block11 hKL T = .id ℂ K := by ext k; simp [block11_apply, hfix k]
    have h21 : block21 hKL T = 0 := by
      ext k; simp [block21_apply, hfix k, Submodule.projectionOntoL_apply_right hKL.symm k]
    obtain ⟨-, h2, -, h4⟩ := (isIdempotentElem_iff_blocks hKL T).mp hidem
    rw [h11, id_comp] at h2; rw [h21, zero_comp, zero_add] at h4
    exact ⟨h11, add_eq_left.mp h2, h21, h4⟩
  · rintro ⟨h11, h12_22, h21, h22⟩
    have h22' : block22 hKL T ∘L block22 hKL T = block22 hKL T := h22
    refine ⟨by rw [isIdempotentElem_iff_blocks hKL T, h11, h21]; simp [h12_22, h22'],
      fun x hx => ?_⟩
    let k : K := ⟨x, hx⟩
    refine ⟨(k : X), ?_⟩; change T (k : X) = (k : X)
    conv_lhs => rw [← blockOp_blocks hKL T, h11, h21]
    simp

/-- Block identities satisfied by any idempotent `T` with `K ≤ range T`. -/
theorem blocks_of_isIdempotentElem_of_le_range (hKL : K.IsTopCompl L) {T : X →L[ℂ] X}
    (hT : IsIdempotentElem T) (hK : K ≤ LinearMap.range (T : X →ₗ[ℂ] X)) :
    block11 hKL T = .id ℂ K ∧ block12 hKL T ∘L block21 hKL T = 0 ∧
      block12 hKL T ∘L block22 hKL T = 0 ∧ block22 hKL T ∘L block21 hKL T = 0 ∧
      block21 hKL T ∘L block12 hKL T = block22 hKL T - block22 hKL T ∘L block22 hKL T ∧
      block21 hKL T = 0 ∧ IsIdempotentElem (block22 hKL T) := by
  obtain ⟨h11, h12_22, h21, h22⟩ := (isIdempotentElem_and_left_le_range_iff hKL T).mp ⟨hT, hK⟩
  have h22' : block22 hKL T ∘L block22 hKL T = block22 hKL T := h22
  exact ⟨h11, by simp [h21], h12_22, by simp [h21], by simp [h21, h22'], h21, h22⟩

/-- Vanishing of the lower blocks characterizes `range T ≤ K`. -/
theorem range_le_iff_lower_blocks_eq_zero (hKL : K.IsTopCompl L) (T : X →L[ℂ] X) :
    LinearMap.range (T : X →ₗ[ℂ] X) ≤ K ↔ block21 hKL T = 0 ∧ block22 hKL T = 0 :=
  range_le_left_iff_blocks_eq_zero hKL T

/-- Decomposition of `range T` when `range T ≤ K`. -/
theorem range_eq_sup_of_range_le (hKL : K.IsTopCompl L) {T : X →L[ℂ] X}
    (hT : LinearMap.range (T : X →ₗ[ℂ] X) ≤ K) :
    LinearMap.range (T : X →ₗ[ℂ] X) =
      (LinearMap.range (block11 hKL T : K →ₗ[ℂ] K)).map K.subtype ⊔
        (LinearMap.range (block12 hKL T : L →ₗ[ℂ] K)).map K.subtype := by
  obtain ⟨h3, h4⟩ := (range_le_left_iff_blocks_eq_zero hKL T).mp hT
  conv_lhs => rw [← blockOp_blocks hKL T, h3, h4]
  exact range_blockOp_upper hKL (block11 hKL T) (block12 hKL T)

/-- Exact set-sum decomposition of the nullspace `ker T` when `range T ≤ K`. -/
theorem ker_coe_eq_sup_add_of_range_le (hKL : K.IsTopCompl L) {T : X →L[ℂ] X}
    (hT : LinearMap.range (T : X →ₗ[ℂ] X) ≤ K) :
    (LinearMap.ker (T : X →ₗ[ℂ] X) : Set X) =
      (((LinearMap.ker (block11 hKL T : K →ₗ[ℂ] K)).map K.subtype ⊔
          (LinearMap.ker (block12 hKL T : L →ₗ[ℂ] K)).map L.subtype : Submodule ℂ X) : Set X) +
        {x : X | ∃ (k : K) (l : L),
          ((k, l) = (0, 0) ∨ (block11 hKL T k = -block12 hKL T l ∧ block11 hKL T k ≠ 0)) ∧
            (k : X) + (l : X) = x} := by
  set T₁ := block11 hKL T; set T₂ := block12 hKL T
  obtain ⟨h3, h4⟩ := (range_le_left_iff_blocks_eq_zero hKL T).mp hT
  have hT_eq : T = blockOp hKL T₁ T₂ 0 0 := by conv_lhs => rw [← blockOp_blocks hKL T, h3, h4]
  ext x; simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Set.mem_add]
  constructor
  · intro hx
    let k : K := K.projectionOntoL L hKL x; let l : L := L.projectionOntoL K hKL.symm x
    have hx_decomp : (k : X) + (l : X) = x := Submodule.projectionL_add_projectionL_eq_self hKL x
    have hkl0 : T₁ k + T₂ l = 0 := by
      rw [hT_eq, ← hx_decomp, blockOp_apply_add_eq_zero_iff] at hx; exact hx.1
    by_cases hk0 : T₁ k = 0
    · have hl0 : T₂ l = 0 := by simpa [hk0] using hkl0
      exact ⟨x, hx_decomp ▸ Submodule.add_mem_sup ⟨k, hk0, rfl⟩ ⟨l, hl0, rfl⟩,
        0, ⟨0, 0, Or.inl rfl, by simp⟩, add_zero x⟩
    · exact ⟨0, zero_mem _, x, ⟨k, l, Or.inr ⟨eq_neg_of_add_eq_zero_left hkl0, hk0⟩, hx_decomp⟩,
        zero_add x⟩
  · rintro ⟨u, hu, v, ⟨k, l, hkl, rfl⟩, rfl⟩
    have hsup : (LinearMap.ker (T₁ : K →ₗ[ℂ] K)).map K.subtype ⊔
        (LinearMap.ker (T₂ : L →ₗ[ℂ] K)).map L.subtype ≤ LinearMap.ker (T : X →ₗ[ℂ] X) := by
      rw [sup_le_iff]; refine ⟨?_, ?_⟩
      · rintro _ ⟨k', hk', rfl⟩; have hk0 : T₁ k' = 0 := hk'
        change T (k' : X) = 0; rw [hT_eq, blockOp_apply_left]; simp [hk0]
      · rintro _ ⟨l', hl', rfl⟩; have hl0 : T₂ l' = 0 := hl'
        change T (l' : X) = 0; rw [hT_eq, blockOp_apply_right]; simp [hl0]
    have hu_ker : T u = 0 := hsup hu
    have hv_ker : T ((k : X) + (l : X)) = 0 := by
      rw [hT_eq, blockOp_apply_add_eq_zero_iff]
      rcases hkl with h00 | ⟨heq, -⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00; simp
      · exact ⟨add_eq_zero_iff_eq_neg.mpr heq, by simp⟩
    rw [map_add, hu_ker, hv_ker, add_zero]

/-- Characterization of `idempotentsRangeLe K` in terms of the four operator blocks. -/
theorem mem_idempotentsRangeLe_iff_blocks (hKL : K.IsTopCompl L) (T : X →L[ℂ] X) :
    T ∈ idempotentsRangeLe K ↔
      block21 hKL T = 0 ∧ block22 hKL T = 0 ∧
        IsIdempotentElem (block11 hKL T) ∧ block11 hKL T ∘L block12 hKL T = block12 hKL T := by
  conv_lhs => rw [← blockOp_blocks hKL T]
  rw [mem_idempotentsRangeLe_blockOp_iff]; tauto

/-- Four-way equivalence of the upper-right compatibility conditions for an operator `T` with
`block21 = 0`, `block22 = 0`, and idempotent `block11`. -/
theorem idempotent_upper_range_tfae (hKL : K.IsTopCompl L) {T : X →L[ℂ] X}
    (h3 : block21 hKL T = 0) (h4 : block22 hKL T = 0) (h1 : IsIdempotentElem (block11 hKL T)) :
    List.TFAE
      [block11 hKL T ∘L block12 hKL T = block12 hKL T,
       ∃ B : L →L[ℂ] K, block12 hKL T = block11 hKL T ∘L B,
       LinearMap.range (block12 hKL T : L →ₗ[ℂ] K) ≤
         LinearMap.range (block11 hKL T : K →ₗ[ℂ] K),
       LinearMap.range (T : X →ₗ[ℂ] X) =
         (LinearMap.range (block11 hKL T : K →ₗ[ℂ] K)).map K.subtype] := by
  set T₁ := block11 hKL T; set T₂ := block12 hKL T
  have hrange_eq := range_eq_sup_of_range_le hKL
    ((range_le_left_iff_blocks_eq_zero hKL T).mpr ⟨h3, h4⟩)
  tfae_have 1 → 2 := fun h => ⟨T₂, h.symm⟩
  tfae_have 2 → 3 := by rintro ⟨B, hB⟩ _ ⟨l, rfl⟩; change T₂ l ∈ _; rw [hB]; exact ⟨B l, rfl⟩
  tfae_have 3 → 1 := by
    intro hle; apply ContinuousLinearMap.ext; intro l
    rcases hle ⟨l, rfl⟩ with ⟨k, hk⟩
    change T₁ (T₂ l) = T₂ l; change T₁ k = T₂ l at hk; rw [← hk]; exact DFunLike.congr_fun h1 k
  tfae_have 3 ↔ 4 := by
    rw [hrange_eq, sup_eq_left, Submodule.map_le_map_iff_of_injective K.injective_subtype]
  tfae_finish

/-- Characterization of `idempotentsWithRange K` in terms of the four operator blocks. -/
theorem mem_idempotentsWithRange_iff_blocks (hKL : K.IsTopCompl L) (T : X →L[ℂ] X) :
    T ∈ idempotentsWithRange K ↔
      block21 hKL T = 0 ∧ block22 hKL T = 0 ∧ block11 hKL T = .id ℂ K := by
  conv_lhs => rw [← blockOp_blocks hKL T]
  rw [mem_idempotentsWithRange_blockOp_iff]; tauto

/-- `T ∈ idempotentsWithRange K` iff `T = localBlockIdemp hKL B` for some `B`. -/
theorem mem_idempotentsWithRange_iff_exists_localBlockIdemp (hKL : K.IsTopCompl L)
    (T : X →L[ℂ] X) :
    T ∈ idempotentsWithRange K ↔ ∃ B : L →L[ℂ] K, T = localBlockIdemp hKL B := by
  rw [mem_idempotentsWithRange_iff_blocks hKL T]
  refine ⟨fun ⟨h3, h4, h1⟩ => ⟨block12 hKL T, ?_⟩, fun ⟨B, hB⟩ => by subst hB; simp⟩
  conv_lhs => rw [← blockOp_blocks hKL T, h1, h3, h4]
  rw [localBlockIdemp_def]

end Lemma32

/-! ### 3. Semigroup, Bimodule, and Union Structure of $\mathcal{E}_K$ and
$\widetilde{\mathcal{E}_K}$ -/

section Theorem33

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Left multiplication by any `P ∈ idempotentsWithRange K` fixes every `Q` with `range Q ≤ K`. -/
theorem mul_eq_right_of_mem_idempotentsWithRange {K : Submodule ℂ X} {P Q : X →L[ℂ] X}
    (hP : P ∈ idempotentsWithRange K) (hQ : LinearMap.range (Q : X →ₗ[ℂ] X) ≤ K) :
    P * Q = Q := by
  obtain ⟨hP_idem, hP_range⟩ := mem_idempotentsWithRange_iff.mp hP
  ext x
  rcases (hP_range.symm ▸ hQ ⟨x, rfl⟩ : Q x ∈ LinearMap.range (P : X →ₗ[ℂ] X)) with ⟨y, hy⟩
  change P (Q x) = Q x; change P y = Q x at hy; rw [← hy]; exact DFunLike.congr_fun hP_idem y

/-- Every pair in `idempotentsWithRange K` satisfies the right-zero law `P * Q = Q`. -/
theorem mul_eq_right_in_idempotentsWithRange {K : Submodule ℂ X} {P Q : X →L[ℂ] X}
    (hP : P ∈ idempotentsWithRange K) (hQ : Q ∈ idempotentsWithRange K) :
    P * Q = Q :=
  mul_eq_right_of_mem_idempotentsWithRange hP (mem_idempotentsWithRange_iff.mp hQ).2.le

/-- `idempotentsWithRange K` bundled as a `Subsemigroup` of `X →L[ℂ] X`. -/
def idempotentsWithRangeSubsemigroup (K : Submodule ℂ X) : Subsemigroup (X →L[ℂ] X) where
  carrier := idempotentsWithRange K
  mul_mem' {P Q} hP hQ := by rw [mul_eq_right_in_idempotentsWithRange hP hQ]; exact hQ

theorem idempotentsWithRangeSubsemigroup_def (K : Submodule ℂ X) :
    (idempotentsWithRangeSubsemigroup K : Set (X →L[ℂ] X)) = idempotentsWithRange K := by rfl

@[simp, grind =]
theorem mem_idempotentsWithRangeSubsemigroup_iff {K : Submodule ℂ X} {P : X →L[ℂ] X} :
    P ∈ idempotentsWithRangeSubsemigroup K ↔ P ∈ idempotentsWithRange K := by rfl

/-- For any proper complemented subspace `K`, `idempotentsWithRange K` is non-commutative. -/
theorem exists_mul_ne_comm_in_idempotentsWithRange {K : Submodule ℂ X}
    (hK : K ∈ properComplementedSubspaces ℂ X) :
    ∃ P ∈ idempotentsWithRange K, ∃ Q ∈ idempotentsWithRange K, P * Q ≠ Q * P := by
  obtain ⟨L, hKL_prop⟩ := mem_properComplementedSubspaces_iff_exists_isProperTopCompl.mp hK
  let hKL := hKL_prop.isTopCompl
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKL_prop.ne_bot_left
  obtain ⟨l₀, hl₀_mem, hl₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKL_prop.ne_bot_right
  let k : K := ⟨k₀, hk₀_mem⟩; let l : L := ⟨l₀, hl₀_mem⟩
  have hl_norm : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hl₀_ne (congrArg Subtype.val h)
  obtain ⟨φ, -, hφl⟩ := exists_dual_vector ℂ l hl_norm
  let B : L →L[ℂ] K := φ.smulRight k
  have hB_ne : B ≠ 0 := fun hB0 => by
    have hBl : B l = 0 := by simp [hB0]
    change φ l • k = 0 at hBl; rw [hφl, smul_eq_zero] at hBl
    exact hBl.elim (fun h0 => hl_norm (Complex.ofReal_eq_zero.mp h0))
      (fun hk => hk₀_ne (congrArg Subtype.val hk))
  refine ⟨localBlockIdemp hKL 0, mem_idempotentsWithRange_localBlockIdemp hKL 0,
    localBlockIdemp hKL B, mem_idempotentsWithRange_localBlockIdemp hKL B, ?_⟩
  rw [localBlockIdemp_mul_localBlockIdemp, localBlockIdemp_mul_localBlockIdemp]
  exact fun heq => hB_ne (by simpa using congrArg (block12 hKL) heq)

/-- `idempotentsRangeLe K` is stable under left multiplication by `idempotentsWithRange K`. -/
theorem mul_mem_idempotentsRangeLe_of_left {K : Submodule ℂ X} {P Q : X →L[ℂ] X}
    (hP : P ∈ idempotentsWithRange K) (hQ : Q ∈ idempotentsRangeLe K) :
    P * Q = Q ∧ P * Q ∈ idempotentsRangeLe K := by
  have hmul := mul_eq_right_of_mem_idempotentsWithRange hP (mem_idempotentsRangeLe_iff.mp hQ).2
  exact ⟨hmul, hmul.symm ▸ hQ⟩

/-- `idempotentsRangeLe K` is stable under right multiplication by `idempotentsWithRange K`. -/
theorem mul_mem_idempotentsRangeLe_of_right {K : Submodule ℂ X} {P Q : X →L[ℂ] X}
    (hP : P ∈ idempotentsWithRange K) (hQ : Q ∈ idempotentsRangeLe K) :
    Q * P ∈ idempotentsRangeLe K := by
  have hPQ : P * Q = Q := (mul_mem_idempotentsRangeLe_of_left hP hQ).1
  obtain ⟨hQ_idem, hQ_range⟩ := mem_idempotentsRangeLe_iff.mp hQ
  refine mem_idempotentsRangeLe_iff.mpr ⟨?_, by rintro _ ⟨x, rfl⟩; exact hQ_range ⟨P x, rfl⟩⟩
  change (Q * P) * (Q * P) = Q * P
  rw [mul_assoc, ← mul_assoc P Q P, hPQ, ← mul_assoc, hQ_idem.eq]

/-- Right action formula of `localBlockIdemp` on an upper-row block operator. -/
theorem blockOp_upper_mul_localBlockIdemp {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) :
    blockOp hKL T₁ T₂ 0 0 * localBlockIdemp hKL B = blockOp hKL T₁ (T₁ ∘L B) 0 0 := by
  rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Union of `idempotentsRangeLe K` over all complemented subspaces `K` equals `idempotents`. -/
theorem biUnion_closedComplemented_idempotentsRangeLe :
    (⋃ (K : Submodule ℂ X) (_ : K.ClosedComplemented), idempotentsRangeLe K) =
      idempotents (X →L[ℂ] X) := by
  ext Q; simp only [mem_iUnion, exists_prop, mem_idempotents_iff]
  exact ⟨fun ⟨_, _, hQ⟩ => (mem_idempotentsRangeLe_iff.mp hQ).1,
    fun hQ => ⟨LinearMap.range (Q : X →ₗ[ℂ] X), hQ.isTopCompl.closedComplemented,
      mem_idempotentsRangeLe_iff.mpr ⟨hQ, le_rfl⟩⟩⟩

/-- `1` never belongs to the union of `idempotentsRangeLe K` over proper complemented `K`. -/
theorem one_notMem_biUnion_properComplementedSubspaces_idempotentsRangeLe :
    (1 : X →L[ℂ] X) ∉ ⋃ K ∈ properComplementedSubspaces ℂ X, idempotentsRangeLe K := by
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  intro K hK h1
  exact (mem_properComplementedSubspaces_iff.mp hK).2.1
    (top_unique fun x _ => (mem_idempotentsRangeLe_iff.mp h1).2 ⟨x, rfl⟩)

/-- When `2 ≤ topDim ℂ X`, the union over `properComplementedSubspaces` is `idempotents \ {1}`. -/
theorem biUnion_properComplementedSubspaces_idempotentsRangeLe
    (hdim : (2 : Cardinal.{u}) ≤ topDim ℂ X) :
    (⋃ K ∈ properComplementedSubspaces ℂ X, idempotentsRangeLe K) =
      idempotents (X →L[ℂ] X) \ {(1 : X →L[ℂ] X)} := by
  ext Q; simp only [mem_iUnion, exists_prop, Set.mem_sdiff, mem_idempotents_iff, mem_singleton_iff]
  constructor
  · rintro ⟨K, hK, hQ⟩
    refine ⟨(mem_idempotentsRangeLe_iff.mp hQ).1, ?_⟩
    rintro rfl
    exact one_notMem_biUnion_properComplementedSubspaces_idempotentsRangeLe
      (mem_iUnion₂.mpr ⟨K, hK, hQ⟩)
  · rintro ⟨hQ_idem, hQ1⟩
    by_cases hQ0 : Q = 0
    · subst hQ0
      have : Nontrivial X := by
        by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
        rw [topDim_subsingleton ℂ X] at hdim; exact absurd hdim (by norm_num)
      obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
      have hspan_ne_top : (ℂ ∙ x₁) ≠ (⊤ : Submodule ℂ X) := fun htop => by
        have hd : Dense ((Submodule.span ℂ ({x₁} : Set X) : Submodule ℂ X) : Set X) :=
          htop.symm ▸ dense_univ
        have hle1 : topDim ℂ X ≤ 1 := by simpa using topDim_le_of_dense_span hd
        exact not_lt_of_ge (hdim.trans hle1) (by norm_num : (1 : Cardinal.{u}) < 2)
      obtain ⟨f, -, hfx₁⟩ := exists_dual_vector ℂ x₁ (norm_ne_zero_iff.mpr hx₁)
      have hfx₁0 : f x₁ ≠ 0 := hfx₁ ▸ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₁)
      let P : X →L[ℂ] X := f.smulRight ((f x₁)⁻¹ • x₁)
      have hP_idem : IsIdempotentElem P := by
        ext x; change f (f x • ((f x₁)⁻¹ • x₁)) • ((f x₁)⁻¹ • x₁) = f x • ((f x₁)⁻¹ • x₁)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hfx₁0, mul_one]
      have hP_range : LinearMap.range (P : X →ₗ[ℂ] X) = ℂ ∙ x₁ := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩; change f x • ((f x₁)⁻¹ • x₁) ∈ ℂ ∙ x₁
          rw [smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨f x * (f x₁)⁻¹, rfl⟩
        · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨x₁, ?_⟩
          change f x₁ • ((f x₁)⁻¹ • x₁) = x₁; rw [smul_smul, mul_inv_cancel₀ hfx₁0, one_smul]
      refine ⟨ℂ ∙ x₁, mem_properComplementedSubspaces_iff.mpr ⟨by simp [hx₁], hspan_ne_top, ?_⟩,
        mem_idempotentsRangeLe_iff.mpr ⟨IsIdempotentElem.zero, by simp⟩⟩
      rw [← hP_range]; exact hP_idem.isTopCompl.closedComplemented
    · refine ⟨LinearMap.range (Q : X →ₗ[ℂ] X), ?_,
        mem_idempotentsRangeLe_iff.mpr ⟨hQ_idem, le_rfl⟩⟩
      refine mem_properComplementedSubspaces_iff.mpr
        ⟨range_ne_bot_of_ne_zero hQ0, fun htop => hQ1 ?_, hQ_idem.isTopCompl.closedComplemented⟩
      ext x; rcases (show x ∈ LinearMap.range (Q : X →ₗ[ℂ] X) by rw [htop]; trivial) with ⟨y, rfl⟩
      exact DFunLike.congr_fun hQ_idem y

end Theorem33

end Papers.arxiv_2411_10118
