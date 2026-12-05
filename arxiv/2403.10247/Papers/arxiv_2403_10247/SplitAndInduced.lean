module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_10247.Defs
import PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder
import Papers.arxiv_2403_10247.Preliminaries

/-!
# Splittings for Split Operators and Induced Proper Splittings

Convergence criteria for the oblique `Q_T`-proper splitting and the group proper splitting of
split operators, split-operator characterizations for operator product classes, star- and
sharp-order convergence inheritance, and induced proper splittings under right multiplication and
unitary conjugation for *Proper splittings of Hilbert space operators* by Guillermina Fongi and
María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under standard Lean axioms.

## Main declarations

- `moorePenrose_rangeKerProj`, `moorePenrose_rangeKerProj_comp_qSplittingRest`,
  `qSplittingConverges_iff_opNorm_lt_one_of_isSelfAdjoint`: iteration-operator identity and
  operator-norm convergence criteria for the `Q_T`-proper splitting.
- `memProjMulPositive_iff_isSplitOperator_and_nonneg`,
  `MemProjMulProj.isSplitOperator_iff_isClosed_range`,
  `MemProjMulHermitian.exists_ker_eq_iff_isSplitOperator`,
  `qSplittingConverges_iff_of_memProjMulHermitian_adjoint`,
  `qSplittingConverges_iff_of_memProjMulPositive_adjoint`,
  `qSplittingConverges_of_memProjMulProj`: product-class characterizations and `Q_T`-splitting
  convergence.
- `moorePenrose_groupInverse_comp_groupSplittingRest`,
  `groupSplittingConverges_iff_opNorm_lt_one_of_isSelfAdjoint`,
  `qSplittingConverges_of_starOrder`, `qSplittingConverges_of_sharpOrder`,
  `groupSplittingConverges_of_starOrder`, `groupSplittingConverges_of_sharpOrder`: group proper
  splitting convergence and star/sharp-order inheritance.
- `isClosed_range_of_eq_comp_isUnit`, `projSplittingConverges_iff_induced_comp_isUnit`,
  `properSplittingConverges_iff_comp_unitary`, `polarFactor_of_eq_comp_unitary`,
  `moorePenrose_of_eq_comp_unitary_of_isSelfAdjoint`,
  `polarSplittingConverges_iff_of_eq_comp_unitary`, `mpSplittingConverges_iff_of_eq_comp_unitary`,
  `polarSplittingConverges_iff_of_eq_unitary_conj`: induced proper splittings and unitary-orbit
  invariance.
- `exists_strict_inclusions_and_not_splitOperator_productClasses`,
  `exists_oblique_splitOperator_q_and_group_converges_finTwo`: concrete `2 × 2` witnesses.

## Source correspondence

- `main.tex`, Section 5 (*Splittings for split operators*,
  lines 565–660): Definition 5.1 (lines 571–577), Proposition 5.2 (`\label{Q-proper}`,
  lines 579–585), product-class characterizations (lines 587–590), Corollary 5.3 (lines 592–606),
  Proposition 5.4 (`\label{group-proper}`, lines 619–625), Proposition 5.5 (lines 629–640), and
  Proposition 5.6 (lines 644–659).
- `main.tex`, Section 7 (*A few more on induced splittings*,
  lines 940–998): Proposition 7.1 (lines 945–951), Proposition 7.2 (`\label{splitting inducido}`,
  lines 953–959), Corollary 7.3 (`\label{coro splitting inducido}`, lines 961–974), Corollary 7.4
  (lines 976–986), and Proposition 7.5 (lines 992–998).
-/

public section

open scoped ComplexOrder InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

private lemma comp_one_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : A ∘L (1 : E →L[ℂ] E) = A := by
  rw [← ContinuousLinearMap.mul_def, mul_one]

private lemma one_comp_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : (1 : E →L[ℂ] E) ∘L A = A := by
  rw [← ContinuousLinearMap.mul_def, one_mul]

private lemma starProjection_congr_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

private lemma rangeProj_of_range_eq_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (h : A.range = ⊤) : rangeProj A = 1 := by
  rw [rangeProj_def]
  have hcl : A.range.topologicalClosure = ⊤ := by
    rw [h]; exact isClosed_univ.submodule_topologicalClosure_eq
  rw [starProjection_congr_local hcl, Submodule.starProjection_top]; rfl

section SplitOperatorSplittings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_eq_self_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A.adjoint = A := by
  rw [← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

private lemma isSelfAdjoint_of_adjoint_eq_self {A : H →L[ℂ] H} (hA : A.adjoint = A) :
    IsSelfAdjoint A := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hA]

private lemma nonneg_adjoint_comp_self (M : H →L[ℂ] H) : 0 ≤ M.adjoint ∘L M := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
  exact star_mul_self_nonneg M

private lemma rangeProj_apply_of_mem_range {T : H →L[ℂ] H} {y : H} (hy : y ∈ T.range) :
    rangeProj T y = y := by
  rw [rangeProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr (T.range.le_topologicalClosure hy)

private lemma rangeProj_comp_one_sub_rangeProj (T : H →L[ℂ] H) :
    rangeProj T ∘L (1 - rangeProj T) = 0 := by
  rw [ContinuousLinearMap.comp_sub, comp_one_eq, rangeProj_comp_rangeProj, sub_self]

private lemma opNorm_rangeProj_apply_le (T : H →L[ℂ] H) (x : H) : ‖rangeProj T x‖ ≤ ‖x‖ :=
  ((rangeProj T).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right (opNorm_rangeProj_le_one T) (norm_nonneg x)).trans_eq (one_mul _))

private lemma range_comp_rangeProj_of_isSplitOperator {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    (T ∘L rangeProj T).range = T.range := by
  refine le_antisymm (fun _ ⟨z, hz⟩ ↦ ⟨rangeProj T z, hz⟩) ?_
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ T.range ⊔ T.ker := ((T.isSplitOperator_iff).mp hT).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨r, hr, k, hk, rfl⟩ := Submodule.mem_sup.mp hu
  refine ⟨r, ?_⟩
  have hk0 : T k = 0 := LinearMap.mem_ker.mp hk
  change T (rangeProj T r) = T (r + k)
  rw [rangeProj_apply_of_mem_range hr, map_add, hk0, add_zero]

/-! ### 1. The `Q_T`-proper splitting and operator-norm convergence criteria -/

/-- The Moore–Penrose pseudoinverse of the oblique projection `T.rangeKerProj hT` onto `T.range`
along `T.ker` factors as `rangeProj T.adjoint ∘L rangeProj T`. -/
theorem moorePenrose_rangeKerProj {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hcl : IsClosed ((T.rangeKerProj hT).range : Set H)) :
    (T.rangeKerProj hT).moorePenrose hcl = rangeProj T.adjoint ∘L rangeProj T := by
  let Q := T.rangeKerProj hT
  have hQ : IsIdempotentElem Q := T.isIdempotentElem_rangeKerProj hT
  have : Q.range.HasOrthogonalProjection :=
    ContinuousLinearMap.hasOrthogonalProjection_range_of_isIdempotentElem hQ
  have : T.range.HasOrthogonalProjection := hT.hasOrthogonalProjection_range
  have hmp : Q.moorePenrose hcl = Q.kerᗮ.starProjection ∘L Q.range.starProjection :=
    ContinuousLinearMap.moorePenrose_of_isIdempotentElem hQ
  have hker : Q.kerᗮ.starProjection = rangeProj T.adjoint := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact starProjection_congr_local (congrArg Submodule.orthogonal (T.ker_rangeKerProj hT))
  have hran : Q.range.starProjection = rangeProj T := by
    rw [rangeProj_eq_starProjection_of_hasOrthogonalProjection hT.isClosed_range]
    exact starProjection_congr_local (T.range_rangeKerProj hT)
  rw [hmp, hker, hran]

private lemma rangeProj_adjoint_comp_rangeKerProj {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    rangeProj T.adjoint ∘L T.rangeKerProj hT = rangeProj T.adjoint := by
  rw [← moorePenrose_comp_eq_rangeProj_adjoint hT.isClosed_range,
    ContinuousLinearMap.comp_assoc, T.comp_rangeKerProj hT]

/-- For any split operator `T`, the iteration operator `(T.rangeKerProj hT)⁺ ∘L qSplittingRest T hT`
of the `Q_T`-proper splitting equals `rangeProj T.adjoint ∘L (1 - T)`. -/
theorem moorePenrose_rangeKerProj_comp_qSplittingRest {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hcl : IsClosed ((T.rangeKerProj hT).range : Set H)) :
    (T.rangeKerProj hT).moorePenrose hcl ∘L qSplittingRest T hT =
      rangeProj T.adjoint ∘L (1 - T) := by
  have hran_Q : rangeProj T ∘L T.rangeKerProj hT = T.rangeKerProj hT := by
    ext x; exact rangeProj_apply_of_mem_range (T.rangeKerProj_apply_mem_range hT x)
  have hran_V : rangeProj T ∘L qSplittingRest T hT = qSplittingRest T hT := by
    rw [qSplittingRest_def, ContinuousLinearMap.comp_sub, hran_Q, rangeProj_comp_self]
  rw [moorePenrose_rangeKerProj hT hcl, ContinuousLinearMap.comp_assoc, hran_V,
    qSplittingRest_def, ContinuousLinearMap.comp_sub, rangeProj_adjoint_comp_rangeKerProj hT,
    ContinuousLinearMap.comp_sub, comp_one_eq]

/-- If `T` is a split operator satisfying `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`, then the
`Q_T`-proper splitting of `T` converges. -/
theorem qSplittingConverges_of_opNorm_lt_one {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hnorm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1) :
    QSplittingConverges T hT := by
  rw [qSplittingConverges_iff, moorePenrose_rangeKerProj_comp_qSplittingRest hT]
  exact (opSpectralRadius_le_opNorm _).trans_lt hnorm

/-- If `T` is a split operator such that `rangeProj T.adjoint ∘L T` is self-adjoint and the
`Q_T`-proper splitting of `T` converges, then `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`. -/
theorem opNorm_lt_one_of_qSplittingConverges {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hsa : IsSelfAdjoint (rangeProj T.adjoint ∘L T)) (hconv : QSplittingConverges T hT) :
    ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 := by
  rw [qSplittingConverges_iff, moorePenrose_rangeKerProj_comp_qSplittingRest hT] at hconv
  have hsa_diff : IsSelfAdjoint (rangeProj T.adjoint ∘L (1 - T)) := by
    rw [ContinuousLinearMap.comp_sub, comp_one_eq]
    exact (isSelfAdjoint_rangeProj T.adjoint).sub hsa
  rwa [← opSpectralRadius_eq_opNorm_of_isSelfAdjoint hsa_diff]

/-- When `rangeProj T.adjoint ∘L T` is self-adjoint, the `Q_T`-proper splitting of a split operator
`T` converges if and only if `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`. -/
theorem qSplittingConverges_iff_opNorm_lt_one_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : T.IsSplitOperator) (hsa : IsSelfAdjoint (rangeProj T.adjoint ∘L T)) :
    QSplittingConverges T hT ↔ ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 :=
  ⟨opNorm_lt_one_of_qSplittingConverges hT hsa, qSplittingConverges_of_opNorm_lt_one hT⟩

/-! ### 2. Operator product classes and Corollary 5.3 -/

private lemma rangeProj_comp_of_isStarProjection_of_eq_comp {S P B : H →L[ℂ] H}
    (hP : IsStarProjection P) (hS : S = P ∘L B) :
    rangeProj S ∘L P = rangeProj S := by
  have hPcl : IsClosed (P.range : Set H) :=
    (ContinuousLinearMap.IsIdempotentElem.isTopCompl hP.isIdempotentElem).isClosed
  have hle : S.range.topologicalClosure ≤ P.range := by
    refine S.range.topologicalClosure_minimal ?_ hPcl
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hS, ContinuousLinearMap.comp_apply]
    exact ⟨B x, rfl⟩
  have hleft : P ∘L rangeProj S = rangeProj S := by
    ext x
    have hmem : rangeProj S x ∈ P.range := by
      rw [rangeProj_def]; exact hle (Submodule.starProjection_apply_mem _ x)
    rcases hmem with ⟨y, hy⟩
    change P (rangeProj S x) = rangeProj S x
    rw [← hy]; exact DFunLike.congr_fun hP.isIdempotentElem y
  have hPadj : P.adjoint = P := adjoint_eq_self_of_isSelfAdjoint hP.isSelfAdjoint
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hPadj] using
    congrArg ContinuousLinearMap.adjoint hleft

/-- Every operator `S` in `MemProjMulHermitian` admits a factorization `S = rangeProj S ∘L B` for a
self-adjoint operator `B`. -/
theorem MemProjMulHermitian.exists_eq_rangeProj_comp {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ S = rangeProj S ∘L B := by
  rw [memProjMulHermitian_iff] at h
  rcases h with ⟨P, B, hP, hB, hS⟩
  refine ⟨B, hB, ?_⟩
  calc
    S = rangeProj S ∘L S := (rangeProj_comp_self S).symm
    _ = (rangeProj S ∘L P) ∘L B := by rw [hS, ← ContinuousLinearMap.comp_assoc]
    _ = rangeProj S ∘L B := by rw [rangeProj_comp_of_isStarProjection_of_eq_comp hP hS]

/-- If `MemProjMulHermitian S`, then `S ∘L rangeProj S` is self-adjoint. -/
theorem MemProjMulHermitian.isSelfAdjoint_comp_rangeProj {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    IsSelfAdjoint (S ∘L rangeProj S) := by
  obtain ⟨B, hB, hS⟩ := h.exists_eq_rangeProj_comp
  have hBadj : B.adjoint = B := adjoint_eq_self_of_isSelfAdjoint hB
  have hSR : S ∘L rangeProj S = rangeProj S ∘L B ∘L rangeProj S := by
    conv_lhs => lhs; rw [hS]
    rw [ContinuousLinearMap.comp_assoc]
  rw [hSR]
  apply isSelfAdjoint_of_adjoint_eq_self
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hBadj,
    ContinuousLinearMap.comp_assoc]

/-- Dual form: if `MemProjMulHermitian T.adjoint`, then `rangeProj T.adjoint ∘L T` is
self-adjoint. -/
theorem MemProjMulHermitian.isSelfAdjoint_rangeProj_adjoint_comp {T : H →L[ℂ] H}
    (h : MemProjMulHermitian T.adjoint) :
    IsSelfAdjoint (rangeProj T.adjoint ∘L T) := by
  have hsa := h.isSelfAdjoint_comp_rangeProj
  have hadj := adjoint_eq_self_of_isSelfAdjoint hsa
  rw [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj,
    ContinuousLinearMap.adjoint_adjoint] at hadj
  rwa [← hadj] at hsa

/-- Every operator `T` in `MemProjMulProj` equals `rangeProj T ∘L rangeProj T.adjoint`. -/
theorem MemProjMulProj.eq_rangeProj_comp_rangeProj_adjoint {T : H →L[ℂ] H}
    (h : MemProjMulProj T) :
    T = rangeProj T ∘L rangeProj T.adjoint := by
  rw [memProjMulProj_iff] at h
  rcases h with ⟨P, Q, hP, hQ, hT⟩
  have h1 : T = rangeProj T ∘L Q := by
    calc
      T = rangeProj T ∘L T := (rangeProj_comp_self T).symm
      _ = (rangeProj T ∘L P) ∘L Q := by rw [hT, ← ContinuousLinearMap.comp_assoc]
      _ = rangeProj T ∘L Q := by rw [rangeProj_comp_of_isStarProjection_of_eq_comp hP hT]
  have hQadj : Q.adjoint = Q := adjoint_eq_self_of_isSelfAdjoint hQ.isSelfAdjoint
  have hTadj : T.adjoint = Q ∘L rangeProj T := by
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hQadj] using
      congrArg ContinuousLinearMap.adjoint h1
  have h2 : T.adjoint = rangeProj T.adjoint ∘L rangeProj T := by
    calc
      T.adjoint = rangeProj T.adjoint ∘L T.adjoint := (rangeProj_comp_self T.adjoint).symm
      _ = (rangeProj T.adjoint ∘L Q) ∘L rangeProj T := by
        rw [hTadj, ← ContinuousLinearMap.comp_assoc]
      _ = rangeProj T.adjoint ∘L rangeProj T := by
        rw [rangeProj_comp_of_isStarProjection_of_eq_comp hQ hTadj]
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj,
    ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint h2

private lemma range_self_comp_adjoint_of_isClosed_range {C : H →L[ℂ] H}
    (hC : IsClosed (C.range : Set H)) :
    (C ∘L C.adjoint).range = C.range := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨C.adjoint x, hx⟩) ?_
  rintro _ ⟨x, rfl⟩
  have hCadj_cl : IsClosed (C.adjoint.range : Set H) :=
    C.isClosed_range_adjoint_of_isClosed_range hC
  have hker_orth : C.kerᗮ = C.adjoint.range := by
    rw [C.orthogonal_ker, hCadj_cl.submodule_topologicalClosure_eq]
  have hmem : C.kerᗮ.starProjection x ∈ C.adjoint.range := by
    rw [← hker_orth]
    exact Submodule.starProjection_apply_mem _ x
  rcases hmem with ⟨w, hw⟩
  have hw' : C.adjoint w = C.kerᗮ.starProjection x := hw
  refine ⟨w, ?_⟩
  have hsub : x - C.kerᗮ.starProjection x ∈ C.ker := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := C.kerᗮ) x
    rwa [C.ker.orthogonal_orthogonal] at horth
  have hCsub : C x = C (C.kerᗮ.starProjection x) := by
    have h0 : C (x - C.kerᗮ.starProjection x) = 0 := LinearMap.mem_ker.mp hsub
    rwa [map_sub, sub_eq_zero] at h0
  change C (C.adjoint w) = C x
  rw [hw', hCsub]

/-- For a closed-range operator `S`, membership in `MemProjMulPositive S` holds if and only if `S`
is a split operator and `0 ≤ S ∘L rangeProj S`. -/
theorem memProjMulPositive_iff_isSplitOperator_and_nonneg {S : H →L[ℂ] H}
    (hcl : IsClosed (S.range : Set H)) :
    MemProjMulPositive S ↔ S.IsSplitOperator ∧ 0 ≤ S ∘L rangeProj S := by
  let P := rangeProj S
  have hPrange : P.range = S.range := range_rangeProj_of_isClosed_range hcl
  constructor
  · intro h
    rw [memProjMulPositive_iff] at h
    rcases h with ⟨Q, A, hQ, hA0, hS_QA⟩
    have hS_PA : S = P ∘L A := by
      calc
        S = P ∘L S := (rangeProj_comp_self S).symm
        _ = (P ∘L Q) ∘L A := by rw [hS_QA, ← ContinuousLinearMap.comp_assoc]
        _ = P ∘L A := by rw [rangeProj_comp_of_isStarProjection_of_eq_comp hQ hS_QA]
    let R := CFC.sqrt A
    have hR_adj : R.adjoint = R :=
      adjoint_eq_self_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
    have hRR : R ∘L R = A := by
      rw [← ContinuousLinearMap.mul_def]
      exact CFC.sqrt_mul_sqrt_self A hA0
    let C := P ∘L R
    have hS_CR : S = C ∘L R := by rw [hS_PA, ← hRR, ← ContinuousLinearMap.comp_assoc]
    have hCC : C ∘L C.adjoint = S ∘L P := by
      calc
        C ∘L C.adjoint = P ∘L (R ∘L R) ∘L P := by
          simp only [C, ContinuousLinearMap.adjoint_comp, hR_adj, P, adjoint_rangeProj,
            ContinuousLinearMap.comp_assoc]
        _ = (P ∘L A) ∘L P := by rw [hRR, ContinuousLinearMap.comp_assoc]
        _ = S ∘L P := by rw [← hS_PA]
    have hpos : 0 ≤ S ∘L P := by
      rw [← hCC]
      simpa only [ContinuousLinearMap.adjoint_adjoint] using nonneg_adjoint_comp_self C.adjoint
    have hC_range : C.range = S.range := by
      refine le_antisymm ?_ (fun y hy ↦ ?_)
      · rintro _ ⟨x, rfl⟩
        rw [← hPrange]
        exact ⟨R x, rfl⟩
      · rcases hy with ⟨x, rfl⟩
        rw [ContinuousLinearMap.coe_coe, hS_CR]
        exact ⟨R x, rfl⟩
    have hCcl : IsClosed (C.range : Set H) := hC_range.symm ▸ hcl
    have hSP_range : (S ∘L P).range = S.range := by
      rw [← hCC, range_self_comp_adjoint_of_isClosed_range hCcl, hC_range]
    have hdisj : Disjoint S.range S.ker := by
      rw [Submodule.disjoint_def]
      intro y hy_ran hy_ker
      have hCCy : C (C.adjoint y) = 0 := by
        have h1 := DFunLike.congr_fun hCC y
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [h1, rangeProj_apply_of_mem_range hy_ran]
        exact LinearMap.mem_ker.mp hy_ker
      have hnorm : ⟪C.adjoint y, C.adjoint y⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hCCy, inner_zero_right]
      have hCad_y : C.adjoint y = 0 := inner_self_eq_zero.mp hnorm
      have hy_orth : y ∈ S.rangeᗮ := by
        rw [← hC_range, C.orthogonal_range]
        exact LinearMap.mem_ker.mpr hCad_y
      have hy_bot : y ∈ S.range ⊓ S.rangeᗮ := ⟨hy_ran, hy_orth⟩
      rwa [S.range.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hy_bot
    have hsup : S.range ⊔ S.ker = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro z
      have hSz : S z ∈ (S ∘L P).range := hSP_range ▸ ⟨z, rfl⟩
      rcases hSz with ⟨w, hw⟩
      refine Submodule.mem_sup.mpr ⟨P w, hPrange ▸ ⟨w, rfl⟩, z - P w, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe]
      have hw' : S (P w) = S z := hw; rw [hw', sub_self]
    exact ⟨(S.isSplitOperator_iff).mpr ⟨hdisj, codisjoint_iff.mpr hsup⟩, hpos⟩
  · rintro ⟨hS_split, hpos⟩
    let X := S ∘L P
    have hX_range : X.range = S.range := range_comp_rangeProj_of_isSplitOperator hS_split
    have hXcl : IsClosed (X.range : Set H) := hX_range.symm ▸ hcl
    let RX := CFC.sqrt X
    have hRX_adj : RX.adjoint = RX :=
      adjoint_eq_self_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X))
    have hRX_sq : RX ∘L RX = X := by
      rw [← ContinuousLinearMap.mul_def]; exact CFC.sqrt_mul_sqrt_self X hpos
    have hRXcl : IsClosed (RX.range : Set H) :=
      ContinuousLinearMap.isClosed_range_sqrt_of_isClosed_range hpos hXcl
    have hX_adj : X.adjoint = X := adjoint_eq_self_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg hpos)
    have hRX_ker : RX.ker = X.ker := by
      ext z; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hsq := DFunLike.congr_fun hRX_sq z
        simp only [ContinuousLinearMap.comp_apply] at hsq; rw [← hsq, hz, map_zero]
      · have hsq := DFunLike.congr_fun hRX_sq z
        simp only [ContinuousLinearMap.comp_apply] at hsq
        have h0 : ⟪RX z, RX z⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hRX_adj, hsq, hz, inner_zero_left]
        exact inner_self_eq_zero.mp h0
    have hRX_range : RX.range = S.range := by
      have h1 : RX.range = RX.kerᗮ := by
        rw [← hRXcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
        exact congrArg Submodule.orthogonal (by simpa only [hRX_adj] using RX.orthogonal_range)
      have h2 : X.range = X.kerᗮ := by
        rw [← hXcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
        exact congrArg Submodule.orthogonal (by simpa only [hX_adj] using X.orthogonal_range)
      rw [h1, hRX_ker, ← h2, hX_range]
    have hPRX : P ∘L RX = RX := by ext z; exact rangeProj_apply_of_mem_range (hRX_range ▸ ⟨z, rfl⟩)
    let G := RX.moorePenrose hRXcl
    have hRXG : RX ∘L G = P := by
      rw [comp_moorePenrose_eq_rangeProj hRXcl, rangeProj_def, hRX_range, ← rangeProj_def]
    let D := G ∘L S ∘L (1 - P)
    let A := (RX + D).adjoint ∘L (RX + D)
    have hPDadj : P ∘L D.adjoint = 0 := by
      have hDadj : D.adjoint = (1 - P) ∘L S.adjoint ∘L G.adjoint := by
        simp only [D, ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
          P, adjoint_rangeProj, ContinuousLinearMap.comp_assoc]
      rw [hDadj, ← ContinuousLinearMap.comp_assoc, rangeProj_comp_one_sub_rangeProj S,
        ContinuousLinearMap.zero_comp]
    have hPA : P ∘L A = S := by
      have hleft : P ∘L (RX + D).adjoint = RX := by
        rw [map_add, ContinuousLinearMap.comp_add, hRX_adj, hPRX, hPDadj, add_zero]
      calc
        P ∘L A = (P ∘L (RX + D).adjoint) ∘L (RX + D) := (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = RX ∘L RX + (RX ∘L G) ∘L (S ∘L (1 - P)) := by
          rw [hleft, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc]
        _ = S ∘L P + S ∘L (1 - P) := by
          rw [hRX_sq, hRXG, ← ContinuousLinearMap.comp_assoc, rangeProj_comp_self]
        _ = S := by rw [← ContinuousLinearMap.comp_add, add_sub_cancel, comp_one_eq]
    exact (memProjMulPositive_iff S).mpr
      ⟨P, A, isStarProjection_rangeProj S, nonneg_adjoint_comp_self (RX + D), hPA.symm⟩

/-- An operator `T` in `MemProjMulProj` is a split operator if and only if `T` has closed range. -/
theorem MemProjMulProj.isSplitOperator_iff_isClosed_range {T : H →L[ℂ] H}
    (h : MemProjMulProj T) :
    T.IsSplitOperator ↔ IsClosed (T.range : Set H) :=
  ⟨fun hT ↦ hT.isClosed_range,
    fun hcl ↦ ((memProjMulPositive_iff_isSplitOperator_and_nonneg hcl).mp h.memProjMulPositive).1⟩

/-- For a closed-range operator `T` in `MemProjMulHermitian`, there exists a self-adjoint operator
`B` with `B.ker = T.ker` and `T = rangeProj T ∘L B` if and only if `T` is a split operator. -/
theorem MemProjMulHermitian.exists_ker_eq_iff_isSplitOperator {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hmem : MemProjMulHermitian T) :
    (∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ B.ker = T.ker ∧ T = rangeProj T ∘L B) ↔
      T.IsSplitOperator := by
  let P := rangeProj T
  have hPrange : P.range = T.range := range_rangeProj_of_isClosed_range hcl
  constructor
  · rintro ⟨B, hB, hBker, hT_PB⟩
    have hBadj : B.adjoint = B := adjoint_eq_self_of_isSelfAdjoint hB
    have hdisj : Disjoint T.range T.ker := by
      rw [Submodule.disjoint_def]; intro y hy_ran hy_ker
      rcases hy_ran with ⟨x, hx⟩
      have hx' : T x = y := hx
      have hBy : B y = 0 := LinearMap.mem_ker.mp (hBker.symm ▸ hy_ker)
      have hy_PBx : P (B x) = y := by rw [← hx', hT_PB, ContinuousLinearMap.comp_apply]
      have hinner : ⟪y, y⟫_ℂ = 0 := calc
        ⟪y, y⟫_ℂ = ⟪y, P (B x)⟫_ℂ := by rw [hy_PBx]
        _ = ⟪P.adjoint y, B x⟫_ℂ := (P.adjoint_inner_left (B x) y).symm
        _ = ⟪y, B x⟫_ℂ := by rw [adjoint_rangeProj, rangeProj_apply_of_mem_range ⟨x, hx⟩]
        _ = ⟪B.adjoint y, x⟫_ℂ := (B.adjoint_inner_left x y).symm
        _ = 0 := by rw [hBadj, hBy, inner_zero_left]
      exact inner_self_eq_zero.mp hinner
    have hTadj_cl : IsClosed (T.adjoint.range : Set H) :=
      T.isClosed_range_adjoint_of_isClosed_range hcl
    have hTadj_eq : T.adjoint = B ∘L P := by
      simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hBadj] using
        congrArg ContinuousLinearMap.adjoint hT_PB
    have hBP_range : (B ∘L P).range = B.kerᗮ := by
      rw [← hTadj_eq, ← hTadj_cl.submodule_topologicalClosure_eq, ← T.orthogonal_ker, hBker]
    have hsup : T.range ⊔ T.ker = ⊤ := by
      rw [Submodule.eq_top_iff']; intro z
      have hBz : B z ∈ (B ∘L P).range := by
        rw [hBP_range, B.orthogonal_ker, hBadj]; exact B.range.le_topologicalClosure ⟨z, rfl⟩
      rcases hBz with ⟨w, hw⟩
      refine Submodule.mem_sup.mpr ⟨P w, hPrange ▸ ⟨w, rfl⟩, z - P w, ?_, add_sub_cancel _ _⟩
      rw [← hBker, LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe]
      have hw' : B (P w) = B z := hw; rw [hw', sub_self]
    exact (T.isSplitOperator_iff).mpr ⟨hdisj, codisjoint_iff.mpr hsup⟩
  · intro hT_split
    let X := T ∘L P
    have hXsa : IsSelfAdjoint X := hmem.isSelfAdjoint_comp_rangeProj
    have hX_range : X.range = T.range := range_comp_rangeProj_of_isSplitOperator hT_split
    have hXcl : IsClosed (X.range : Set H) := hX_range.symm ▸ hcl
    let G := X.moorePenrose hXcl
    have hGsa : IsSelfAdjoint G := ContinuousLinearMap.isSelfAdjoint_moorePenrose hXcl hXsa
    have hXG : X ∘L G = P := by
      rw [comp_moorePenrose_eq_rangeProj hXcl, rangeProj_def, hX_range, ← rangeProj_def]
    let Y := T ∘L (1 - P)
    let L := 1 + Y.adjoint ∘L G
    let R := 1 - Y.adjoint ∘L G
    have hG_orth : G ∘L (1 - P) = 0 := by
      ext z; rw [ContinuousLinearMap.comp_apply, zero_apply]
      refine X.moorePenrose_apply_of_mem_orthogonal_range hXcl ?_
      rw [hX_range, ← ker_rangeProj_of_isClosed_range hcl, LinearMap.mem_ker]
      exact DFunLike.congr_fun (rangeProj_comp_one_sub_rangeProj T) z
    have hsq_zero : (Y.adjoint ∘L G) ∘L (Y.adjoint ∘L G) = 0 := by
      have hYadj : Y.adjoint = (1 - P) ∘L T.adjoint := by
        simp only [Y, ContinuousLinearMap.adjoint_comp, map_sub,
          ContinuousLinearMap.adjoint_one, P, adjoint_rangeProj]
      have hassoc : (Y.adjoint ∘L G) ∘L (Y.adjoint ∘L G) =
          Y.adjoint ∘L ((G ∘L (1 - P)) ∘L (T.adjoint ∘L G)) := by
        nth_rw 2 [hYadj]; simp only [ContinuousLinearMap.comp_assoc]
      rw [hassoc, hG_orth, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have hRL : R ∘L L = 1 := by
      ext z
      have hz0 := DFunLike.congr_fun hsq_zero z
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hz0
      change (z + Y.adjoint (G z)) - Y.adjoint (G (z + Y.adjoint (G z))) = z
      rw [map_add, map_add, hz0, add_zero, add_sub_cancel_right]
    let B := L ∘L T
    have hX_1GY : X ∘L (1 + G ∘L Y) = T := calc
      X ∘L (1 + G ∘L Y) = X + (X ∘L G) ∘L Y := by
        rw [ContinuousLinearMap.comp_add, comp_one_eq, ← ContinuousLinearMap.comp_assoc]
      _ = T ∘L P + (P ∘L T) ∘L (1 - P) := by
        simp only [X, Y, hXG, ContinuousLinearMap.comp_assoc]
      _ = T := by
        rw [rangeProj_comp_self, ← ContinuousLinearMap.comp_add, add_sub_cancel, comp_one_eq]
    have hB_sym : B = (1 + G ∘L Y).adjoint ∘L (X ∘L (1 + G ∘L Y)) := by
      have hGadj : G.adjoint = G := adjoint_eq_self_of_isSelfAdjoint hGsa
      have hL_eq : (1 + G ∘L Y).adjoint = L := by
        simp only [L, map_add, ContinuousLinearMap.adjoint_one,
          ContinuousLinearMap.adjoint_comp, hGadj]
      rw [hL_eq, hX_1GY]
    have hBsa : IsSelfAdjoint B := by
      apply isSelfAdjoint_of_adjoint_eq_self
      rw [hB_sym]
      have hXadj : X.adjoint = X := adjoint_eq_self_of_isSelfAdjoint hXsa
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        hXadj, ContinuousLinearMap.comp_assoc]
    have hPB : P ∘L B = T := by
      have hPYadj : P ∘L Y.adjoint = 0 := calc
        P ∘L Y.adjoint = (P ∘L (1 - P)) ∘L T.adjoint := by
          simp only [Y, ContinuousLinearMap.adjoint_comp, map_sub,
            ContinuousLinearMap.adjoint_one, P, adjoint_rangeProj, ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [rangeProj_comp_one_sub_rangeProj T, ContinuousLinearMap.zero_comp]
      have hPL : P ∘L L = P := by
        rw [ContinuousLinearMap.comp_add, comp_one_eq, ← ContinuousLinearMap.comp_assoc,
          hPYadj, ContinuousLinearMap.zero_comp, add_zero]
      rw [← ContinuousLinearMap.comp_assoc, hPL, rangeProj_comp_self]
    have hBker : B.ker = T.ker := by
      ext z; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      refine ⟨fun hz ↦ ?_, fun hz ↦ by change L (T z) = 0; rw [hz, map_zero]⟩
      have h1 : (R ∘L L) (T z) = 0 := by change R (B z) = 0; rw [hz, map_zero]
      rwa [hRL, one_apply_eq_self] at h1
    exact ⟨B, hBsa, hBker, hPB.symm⟩

/-- If `T` is a split operator with `MemProjMulHermitian T.adjoint`, then the `Q_T`-proper
splitting of `T` converges if and only if `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`. -/
theorem qSplittingConverges_iff_of_memProjMulHermitian_adjoint {T : H →L[ℂ] H}
    (hT : T.IsSplitOperator) (hmem : MemProjMulHermitian T.adjoint) :
    QSplittingConverges T hT ↔ ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 :=
  qSplittingConverges_iff_opNorm_lt_one_of_isSelfAdjoint hT
    hmem.isSelfAdjoint_rangeProj_adjoint_comp

/-- Every closed-range operator `T` satisfying `MemProjMulPositive T.adjoint` is a split
operator. -/
theorem isSplitOperator_of_memProjMulPositive_adjoint {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hpos : MemProjMulPositive T.adjoint) :
    T.IsSplitOperator :=
  T.isSplitOperator_adjoint_iff.mp
    (((memProjMulPositive_iff_isSplitOperator_and_nonneg
      (T.isClosed_range_adjoint_of_isClosed_range hcl)).mp hpos).1)

/-- If `T` has closed range and `MemProjMulPositive T.adjoint`, then the `Q_T`-proper splitting of
`T` converges if and only if `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`. -/
theorem qSplittingConverges_iff_of_memProjMulPositive_adjoint {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hpos : MemProjMulPositive T.adjoint) :
    QSplittingConverges T (isSplitOperator_of_memProjMulPositive_adjoint hcl hpos) ↔
      ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 :=
  qSplittingConverges_iff_of_memProjMulHermitian_adjoint
    (isSplitOperator_of_memProjMulPositive_adjoint hcl hpos) hpos.memProjMulHermitian

/-- Every closed-range operator `T` in `MemProjMulProj` is a split operator. -/
theorem isSplitOperator_of_memProjMulProj {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hproj : MemProjMulProj T) :
    T.IsSplitOperator :=
  hproj.isSplitOperator_iff_isClosed_range.mpr hcl

/-- If `T` has closed range and belongs to `MemProjMulProj`, then
`‖rangeProj T.adjoint ∘L (1 - T)‖ < 1`. -/
theorem opNorm_rangeProj_adjoint_comp_one_sub_lt_one_of_memProjMulProj {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hproj : MemProjMulProj T) :
    ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 := by
  by_cases hT0 : T = 0
  · subst hT0; simp
  · let P := rangeProj T
    let Q := rangeProj T.adjoint
    have hT_PQ : T = P ∘L Q := hproj.eq_rangeProj_comp_rangeProj_adjoint
    let M := (1 - P) ∘L Q
    have h1P_idem : (1 - P) ∘L (1 - P) = 1 - P := by
      ext x; change (x - P x) - P (x - P x) = x - P x
      have hPPx := DFunLike.congr_fun (rangeProj_comp_rangeProj T) x
      simp only [ContinuousLinearMap.comp_apply] at hPPx; rw [map_sub, hPPx, sub_self, sub_zero]
    have h1P_adj : (1 - P).adjoint = 1 - P := by
      rw [map_sub, ContinuousLinearMap.adjoint_one, adjoint_rangeProj]
    have hGram : star M * M = Q ∘L (1 - T) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc
        M.adjoint ∘L M = Q.adjoint ∘L (((1 - P).adjoint ∘L (1 - P)) ∘L Q) := by
          simp only [M, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
        _ = Q ∘L Q - Q ∘L (P ∘L Q) := by
          rw [adjoint_rangeProj, h1P_adj, h1P_idem, ContinuousLinearMap.sub_comp,
            one_comp_eq, ContinuousLinearMap.comp_sub]
        _ = Q ∘L (1 - T) := by
          rw [rangeProj_comp_rangeProj, ← hT_PQ, ContinuousLinearMap.comp_sub, comp_one_eq]
    have hnorm_sq_eq : ‖Q ∘L (1 - T)‖ = ‖M‖ ^ 2 := by
      rw [← hGram, CStarRing.norm_star_mul_self, sq]
    let G := T.moorePenrose hcl
    have hGT : G ∘L (P ∘L Q) = Q := hT_PQ ▸ moorePenrose_comp_eq_rangeProj_adjoint hcl
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hT0 <| by
      rw [← self_comp_rangeProj_adjoint T]; change T ∘L Q = 0
      rw [hQ0, ContinuousLinearMap.comp_zero]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, Q x₀ ≠ 0 := by
      by_contra! hall; exact hQ_ne (ContinuousLinearMap.ext hall)
    have hQx₀_pos : 0 < ‖Q x₀‖ := norm_pos_iff.mpr hx₀
    have hG_ge_one : 1 ≤ ‖G‖ := by
      have h := DFunLike.congr_fun hGT x₀
      simp only [ContinuousLinearMap.comp_apply] at h
      have h1 : ‖Q x₀‖ ≤ ‖G‖ * ‖P (Q x₀)‖ :=
        (congrArg norm h.symm).le.trans (G.le_opNorm (P (Q x₀)))
      nlinarith [norm_nonneg G, opNorm_rangeProj_apply_le T (Q x₀)]
    have hG_pos : 0 < ‖G‖ := zero_lt_one.trans_le hG_ge_one
    let c : ℝ := 1 - (‖G‖ ^ 2)⁻¹
    have hc_nonneg : 0 ≤ c := by
      linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ ‖G‖ ^ 2 by nlinarith)]
    have hc_lt_one : c < 1 := by linarith [inv_pos.mpr (sq_pos_of_pos hG_pos)]
    have hpyth : ∀ y : H, ‖(1 - P) y‖ ^ 2 + ‖P y‖ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
      have horth : ⟪P y, (1 - P) y⟫_ℂ = 0 := calc
        ⟪P y, (1 - P) y⟫_ℂ = ⟪y, P.adjoint ((1 - P) y)⟫_ℂ := (P.adjoint_inner_right y _).symm
        _ = ⟪y, (P ∘L (1 - P)) y⟫_ℂ := by rw [adjoint_rangeProj, ContinuousLinearMap.comp_apply]
        _ = 0 := by rw [rangeProj_comp_one_sub_rangeProj T, zero_apply, inner_zero_right]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P y) ((1 - P) y) horth
      have hsum : P y + (1 - P) y = y := by simp
      rw [hsum] at h; linarith
    have hM_bound : ‖M‖ ≤ Real.sqrt c := by
      refine ContinuousLinearMap.opNorm_le_bound M (Real.sqrt_nonneg c) fun x ↦ ?_
      have h := DFunLike.congr_fun hGT x
      simp only [ContinuousLinearMap.comp_apply] at h
      have hQx_le_GP : ‖Q x‖ ≤ ‖G‖ * ‖P (Q x)‖ :=
        (congrArg norm h.symm).le.trans (G.le_opNorm (P (Q x)))
      have hGP_sq : (‖G‖ ^ 2)⁻¹ * ‖Q x‖ ^ 2 ≤ ‖P (Q x)‖ ^ 2 :=
        (inv_mul_le_iff₀ (sq_pos_of_pos hG_pos)).mpr
          (by have : 0 ≤ ‖G‖ * ‖P (Q x)‖ := by positivity
              nlinarith [norm_nonneg (Q x)])
      have hQx_le_x : ‖Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        nlinarith [opNorm_rangeProj_apply_le T.adjoint x, norm_nonneg (Q x), norm_nonneg x]
      have hMx_sq : ‖M x‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2 := by
        have hp := hpyth (Q x)
        change ‖(1 - P) (Q x)‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2
        rw [mul_pow, Real.sq_sqrt hc_nonneg]
        have hstep : ‖(1 - P) (Q x)‖ ^ 2 ≤ c * ‖Q x‖ ^ 2 := by dsimp [c]; nlinarith
        nlinarith
      have : 0 ≤ Real.sqrt c * ‖x‖ := by positivity
      nlinarith [norm_nonneg (M x)]
    rw [hnorm_sq_eq]
    have hsq_le : ‖M‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by nlinarith [norm_nonneg M, Real.sqrt_nonneg c]
    rw [Real.sq_sqrt hc_nonneg] at hsq_le
    exact hsq_le.trans_lt hc_lt_one

/-- Unconditional convergence of the `Q_T`-proper splitting for any closed-range product of two
orthogonal projections (`MemProjMulProj T`). -/
theorem qSplittingConverges_of_memProjMulProj {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hproj : MemProjMulProj T) :
    QSplittingConverges T (isSplitOperator_of_memProjMulProj hcl hproj) :=
  qSplittingConverges_of_opNorm_lt_one (isSplitOperator_of_memProjMulProj hcl hproj)
    (opNorm_rangeProj_adjoint_comp_one_sub_lt_one_of_memProjMulProj hcl hproj)

/-! ### 3. The group proper splitting -/

/-- For any split operator `T`, the iteration operator
`(T.groupInverse hT)⁺ ∘L groupSplittingRest T hT` of the group proper splitting equals
`rangeProj T.adjoint ∘L (1 - T ^ 2)`. -/
theorem moorePenrose_groupInverse_comp_groupSplittingRest {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hcl : IsClosed ((T.groupInverse hT).range : Set H)) :
    (T.groupInverse hT).moorePenrose hcl ∘L groupSplittingRest T hT =
      rangeProj T.adjoint ∘L (1 - T ^ 2) := by
  let G := T.groupInverse hT
  have hGmp_G : G.moorePenrose hcl ∘L G = rangeProj T.adjoint := by
    rw [moorePenrose_comp_eq_rangeProj_adjoint hcl,
      rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact starProjection_congr_local (congrArg Submodule.orthogonal (T.ker_groupInverse hT))
  have hGT2 : G ∘L (T ^ 2) = T := by
    rw [sq, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
      T.groupInverse_comp_eq_rangeKerProj hT, T.rangeKerProj_comp hT]
  calc
    G.moorePenrose hcl ∘L groupSplittingRest T hT
        = G.moorePenrose hcl ∘L G - G.moorePenrose hcl ∘L (G ∘L (T ^ 2)) := by
          rw [groupSplittingRest_def, ContinuousLinearMap.comp_sub, hGT2]
    _ = rangeProj T.adjoint - rangeProj T.adjoint ∘L (T ^ 2) := by
          rw [← ContinuousLinearMap.comp_assoc, hGmp_G]
    _ = rangeProj T.adjoint ∘L (1 - T ^ 2) := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq]

/-- If `T` is a split operator satisfying `‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1`, then the
group proper splitting of `T` converges. -/
theorem groupSplittingConverges_of_opNorm_lt_one {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hnorm : ‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1) :
    GroupSplittingConverges T hT := by
  rw [groupSplittingConverges_iff, moorePenrose_groupInverse_comp_groupSplittingRest hT]
  exact (opSpectralRadius_le_opNorm _).trans_lt hnorm

/-- If `T` is a split operator such that `rangeProj T.adjoint ∘L (T ^ 2)` is self-adjoint and the
group proper splitting of `T` converges, then `‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1`. -/
theorem opNorm_lt_one_of_groupSplittingConverges {T : H →L[ℂ] H} (hT : T.IsSplitOperator)
    (hsa : IsSelfAdjoint (rangeProj T.adjoint ∘L (T ^ 2)))
    (hconv : GroupSplittingConverges T hT) :
    ‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1 := by
  rw [groupSplittingConverges_iff, moorePenrose_groupInverse_comp_groupSplittingRest hT] at hconv
  have hsa_diff : IsSelfAdjoint (rangeProj T.adjoint ∘L (1 - T ^ 2)) := by
    rw [ContinuousLinearMap.comp_sub, comp_one_eq]
    exact (isSelfAdjoint_rangeProj T.adjoint).sub hsa
  rwa [← opSpectralRadius_eq_opNorm_of_isSelfAdjoint hsa_diff]

/-- When `rangeProj T.adjoint ∘L (T ^ 2)` is self-adjoint, the group proper splitting of a split
operator `T` converges if and only if `‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1`. -/
theorem groupSplittingConverges_iff_opNorm_lt_one_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : T.IsSplitOperator) (hsa : IsSelfAdjoint (rangeProj T.adjoint ∘L (T ^ 2))) :
    GroupSplittingConverges T hT ↔ ‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1 :=
  ⟨opNorm_lt_one_of_groupSplittingConverges hT hsa, groupSplittingConverges_of_opNorm_lt_one hT⟩

/-! ### 4. Star- and sharp-order convergence criteria for split operators -/

private lemma rangeProj_comp_of_range_le {A B : H →L[ℂ] H} (h : A.range ≤ B.range) :
    rangeProj A ∘L rangeProj B = rangeProj A := by
  have hcl : A.range.topologicalClosure ≤ B.range.topologicalClosure :=
    Submodule.topologicalClosure_mono h
  have hleft : rangeProj B ∘L rangeProj A = rangeProj A := by
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (hcl (Submodule.starProjection_apply_mem _ x))
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj] using
    congrArg ContinuousLinearMap.adjoint hleft

private lemma eq_comp_rangeProj_adjoint_of_starOrder {S T : H →L[ℂ] H} (hST : S.StarOrder T) :
    S = T ∘L rangeProj S.adjoint := by
  have hadj := ((starOrder_iff_rangeProj S T).mp hST).2
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj,
    ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hadj

private lemma eq_rangeKerProj_comp_of_sharpOrder {S T : H →L[ℂ] H} (hS : S.IsSplitOperator)
    (hST : S.SharpOrder T) :
    S = S.rangeKerProj hS ∘L T ∧ S = T ∘L S.rangeKerProj hS := by
  rw [sharpOrder_iff_idempotent_range_ker] at hST
  rcases hST with rfl | ⟨Q, hQ, hQr, hQk, hS_QT, hS_TQ⟩
  · exact ⟨(S.rangeKerProj_comp hS).symm, (S.comp_rangeKerProj hS).symm⟩
  · have hQ_eq : Q = S.rangeKerProj hS := by
      ext x
      have hr : S.rangeKerProj hS x ∈ Q.range := hQr ▸ S.rangeKerProj_apply_mem_range hS x
      rcases hr with ⟨z, hz⟩
      have hQ_proj : Q (S.rangeKerProj hS x) = S.rangeKerProj hS x := by
        rw [← hz]
        exact DFunLike.congr_fun hQ z
      have h_idem : S.rangeKerProj hS ∘L S.rangeKerProj hS = S.rangeKerProj hS :=
        S.isIdempotentElem_rangeKerProj hS
      have hk : x - S.rangeKerProj hS x ∈ Q.ker := by
        rw [hQk, ← S.ker_rangeKerProj hS, LinearMap.mem_ker, map_sub]
        have h := DFunLike.congr_fun h_idem x
        simp only [ContinuousLinearMap.comp_apply] at h
        change S.rangeKerProj hS x - S.rangeKerProj hS (S.rangeKerProj hS x) = 0
        rw [h, sub_self]
      have hQ_sub : Q (x - S.rangeKerProj hS x) = 0 := LinearMap.mem_ker.mp hk
      rw [map_sub, hQ_proj, sub_eq_zero] at hQ_sub
      exact hQ_sub
    subst hQ_eq
    exact ⟨hS_QT, hS_TQ⟩

/-- If `S` and `T` are split operators satisfying `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1` and
`S.StarOrder T`, then both the `Q_T`-proper splitting of `T` and the `Q_S`-proper splitting of `S`
converge. -/
theorem qSplittingConverges_of_starOrder {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hT : T.IsSplitOperator)
    (hnorm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1) (hST : S.StarOrder T) :
    QSplittingConverges T hT ∧ QSplittingConverges S hS := by
  refine ⟨qSplittingConverges_of_opNorm_lt_one hT hnorm, ?_⟩
  apply qSplittingConverges_of_opNorm_lt_one hS
  have hS_eq : S = T ∘L rangeProj S.adjoint := eq_comp_rangeProj_adjoint_of_starOrder hST
  have hproj_absorb : rangeProj S.adjoint ∘L rangeProj T.adjoint = rangeProj S.adjoint :=
    rangeProj_comp_of_range_le hST.minusOrder.range_adjoint_le
  have hid : rangeProj S.adjoint ∘L (1 - S) =
      rangeProj S.adjoint ∘L ((rangeProj T.adjoint ∘L (1 - T)) ∘L rangeProj S.adjoint) := calc
    rangeProj S.adjoint ∘L (1 - S)
        = rangeProj S.adjoint ∘L rangeProj S.adjoint -
            rangeProj S.adjoint ∘L (T ∘L rangeProj S.adjoint) := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq, rangeProj_comp_rangeProj]
          conv_lhs => rhs; rhs; rw [hS_eq]
    _ = (rangeProj S.adjoint ∘L (1 - T)) ∘L rangeProj S.adjoint := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq, ContinuousLinearMap.sub_comp,
            ContinuousLinearMap.comp_assoc]
    _ = ((rangeProj S.adjoint ∘L rangeProj T.adjoint) ∘L (1 - T)) ∘L rangeProj S.adjoint := by
          rw [hproj_absorb]
    _ = rangeProj S.adjoint ∘L ((rangeProj T.adjoint ∘L (1 - T)) ∘L rangeProj S.adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]
  rw [hid]
  have hPS_le : ‖rangeProj S.adjoint‖ ≤ 1 := opNorm_rangeProj_le_one S.adjoint
  have hle1 : ‖rangeProj S.adjoint ∘L ((rangeProj T.adjoint ∘L (1 - T)) ∘L rangeProj S.adjoint)‖ ≤
      ‖rangeProj S.adjoint‖ * (‖rangeProj T.adjoint ∘L (1 - T)‖ * ‖rangeProj S.adjoint‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  have hle2 : ‖rangeProj S.adjoint‖ * (‖rangeProj T.adjoint ∘L (1 - T)‖ * ‖rangeProj S.adjoint‖) ≤
      ‖rangeProj T.adjoint ∘L (1 - T)‖ := by
    have hstep : ‖rangeProj T.adjoint ∘L (1 - T)‖ * ‖rangeProj S.adjoint‖ ≤
        ‖rangeProj T.adjoint ∘L (1 - T)‖ * 1 :=
      mul_le_mul_of_nonneg_left hPS_le (norm_nonneg _)
    nlinarith [norm_nonneg (rangeProj S.adjoint), norm_nonneg (rangeProj T.adjoint ∘L (1 - T))]
  exact (hle1.trans hle2).trans_lt hnorm

/-- If `S` and `T` are split operators satisfying `‖rangeProj T.adjoint ∘L (1 - T)‖ < 1` and
`S.SharpOrder T`, then both the `Q_T`-proper splitting of `T` and the `Q_S`-proper splitting of
`S` converge. -/
theorem qSplittingConverges_of_sharpOrder {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hT : T.IsSplitOperator)
    (hnorm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1) (hST : S.SharpOrder T) :
    QSplittingConverges T hT ∧ QSplittingConverges S hS := by
  refine ⟨qSplittingConverges_of_opNorm_lt_one hT hnorm, ?_⟩
  apply qSplittingConverges_of_opNorm_lt_one hS
  have hS_QT : S = S.rangeKerProj hS ∘L T := (eq_rangeKerProj_comp_of_sharpOrder hS hST).1
  have hproj_absorb : rangeProj S.adjoint ∘L rangeProj T.adjoint = rangeProj S.adjoint :=
    rangeProj_comp_of_range_le hST.minusOrder.range_adjoint_le
  have hid : rangeProj S.adjoint ∘L (1 - S) =
      rangeProj S.adjoint ∘L (rangeProj T.adjoint ∘L (1 - T)) := calc
    rangeProj S.adjoint ∘L (1 - S)
        = rangeProj S.adjoint - (rangeProj S.adjoint ∘L S.rangeKerProj hS) ∘L T := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq]
          conv_lhs => rhs; rhs; rw [hS_QT]
          rw [← ContinuousLinearMap.comp_assoc]
    _ = rangeProj S.adjoint ∘L (1 - T) := by
          rw [rangeProj_adjoint_comp_rangeKerProj hS, ContinuousLinearMap.comp_sub, comp_one_eq]
    _ = rangeProj S.adjoint ∘L (rangeProj T.adjoint ∘L (1 - T)) := by
          rw [← ContinuousLinearMap.comp_assoc, hproj_absorb]
  rw [hid]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (opNorm_rangeProj_le_one S.adjoint) (norm_nonneg _)).trans_eq
      (one_mul _))).trans_lt hnorm

/-- If `S` is a split operator satisfying `‖rangeProj S.adjoint ∘L (1 - S ∘L T)‖ < 1` and
`S.StarOrder T`, then the group proper splitting of `S` converges. -/
theorem groupSplittingConverges_of_starOrder {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hnorm : ‖rangeProj S.adjoint ∘L (1 - S ∘L T)‖ < 1)
    (hST : S.StarOrder T) :
    GroupSplittingConverges S hS := by
  apply groupSplittingConverges_of_opNorm_lt_one hS
  have hS_eq : S = T ∘L rangeProj S.adjoint := eq_comp_rangeProj_adjoint_of_starOrder hST
  have hid : rangeProj S.adjoint ∘L (1 - S ^ 2) =
      (rangeProj S.adjoint ∘L (1 - S ∘L T)) ∘L rangeProj S.adjoint := calc
    rangeProj S.adjoint ∘L (1 - S ^ 2)
        = rangeProj S.adjoint ∘L rangeProj S.adjoint -
            rangeProj S.adjoint ∘L (S ∘L (T ∘L rangeProj S.adjoint)) := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq, rangeProj_comp_rangeProj,
            sq, ContinuousLinearMap.mul_def]
          conv_lhs => rhs; rhs; rhs; rw [hS_eq]
    _ = (rangeProj S.adjoint ∘L (1 - S ∘L T)) ∘L rangeProj S.adjoint := by
          rw [ContinuousLinearMap.comp_sub, comp_one_eq, ContinuousLinearMap.sub_comp]
          simp only [ContinuousLinearMap.comp_assoc]
  rw [hid]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (opNorm_rangeProj_le_one S.adjoint) (norm_nonneg _)).trans_eq
      (mul_one _))).trans_lt hnorm

/-- If `S` is a split operator satisfying `‖rangeProj S.adjoint ∘L (1 - S ∘L T)‖ < 1` and
`S.SharpOrder T`, then the group proper splitting of `S` converges. -/
theorem groupSplittingConverges_of_sharpOrder {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hnorm : ‖rangeProj S.adjoint ∘L (1 - S ∘L T)‖ < 1)
    (hST : S.SharpOrder T) :
    GroupSplittingConverges S hS := by
  apply groupSplittingConverges_of_opNorm_lt_one hS
  have hS_QT : S = S.rangeKerProj hS ∘L T := (eq_rangeKerProj_comp_of_sharpOrder hS hST).1
  have hS2 : S ^ 2 = S ∘L T := calc
    S ^ 2 = S ∘L S := by rw [sq, ContinuousLinearMap.mul_def]
    _ = (S ∘L S.rangeKerProj hS) ∘L T := by
          conv_lhs => rhs; rw [hS_QT]
          rw [← ContinuousLinearMap.comp_assoc]
    _ = S ∘L T := by rw [S.comp_rangeKerProj hS]
  rwa [hS2]

end SplitOperatorSplittings

/-! ### 5. Induced proper splittings under invertible and unitary transformations -/

section InducedSplittings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma range_comp_of_isUnit (A : H →L[ℂ] H) {G : H →L[ℂ] H} (hG : IsUnit G) :
    (A ∘L G).range = A.range := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨G x, hx⟩) ?_
  rintro _ ⟨y, rfl⟩
  let Ginv : H →L[ℂ] H := ↑hG.unit⁻¹
  have h := DFunLike.congr_fun (Units.mul_inv hG.unit) y
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hG.unit_spec,
    one_apply_eq_self] at h
  exact ⟨Ginv y, by change A (G (Ginv y)) = A y; rw [h]⟩

private lemma isUnit_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    IsUnit W := by
  have h := Unitary.mem_iff.mp hW
  exact isUnit_iff_exists.mpr ⟨star W, h.2, h.1⟩

private lemma adjoint_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    W.adjoint ∈ unitary (H →L[ℂ] H) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Unitary.mem_iff, star_star]
  exact ⟨(Unitary.mem_iff.mp hW).2, (Unitary.mem_iff.mp hW).1⟩

private lemma adjoint_comp_self_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    W.adjoint ∘L W = 1 := by
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
    (Unitary.mem_iff.mp hW).1

private lemma self_comp_adjoint_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    W ∘L W.adjoint = 1 := by
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
    (Unitary.mem_iff.mp hW).2

private lemma range_eq_top_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    W.range = ⊤ :=
  Submodule.eq_top_iff'.mpr fun y ↦
    ⟨W.adjoint y, DFunLike.congr_fun (self_comp_adjoint_of_mem_unitary hW) y⟩

omit [CompleteSpace H] in
/-- Right-composing a closed-range operator `T` with an invertible operator `G` preserves closed
range. -/
theorem isClosed_range_of_eq_comp_isUnit {S T G : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hG : IsUnit G) (hS_eq : S = T ∘L G) :
    IsClosed (S.range : Set H) := by
  rw [hS_eq, range_comp_of_isUnit T hG]; exact hT

/-- If `T` is a closed-range self-adjoint operator and `S = T ∘L G` with `IsUnit G`, then the
projection proper splitting `T = rangeProj T - projSplittingRest T` induces a proper splitting
`S = rangeProj T ∘L G - projSplittingRest T ∘L G` of `S`. -/
theorem isProperSplitting_induced_proj_comp_isUnit {S T G : H →L[ℂ] H}
    (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hG : IsUnit G)
    (hS_eq : S = T ∘L G) :
    IsProperSplitting S (rangeProj T ∘L G) (projSplittingRest T ∘L G) := by
  rw [isProperSplitting_iff]
  have hPT_eq : rangeProj T = T.moorePenrose hT ∘L T := by
    rw [← rangeProj_eq_of_isSelfAdjoint hsaT, moorePenrose_comp_eq_rangeProj_adjoint hT]
  have hPTG_eq : rangeProj T ∘L G = T.moorePenrose hT ∘L S := by
    rw [hPT_eq, ContinuousLinearMap.comp_assoc, ← hS_eq]
  have hT_PT : T ∘L rangeProj T = T := by
    rw [← rangeProj_eq_of_isSelfAdjoint hsaT, self_comp_rangeProj_adjoint]
  have hT_PTG : T ∘L (rangeProj T ∘L G) = S := by
    rw [← ContinuousLinearMap.comp_assoc, hT_PT, ← hS_eq]
  refine ⟨by rw [← ContinuousLinearMap.sub_comp, projSplittingRest_def, sub_sub_cancel, hS_eq],
    by rw [range_comp_of_isUnit (rangeProj T) hG, range_rangeProj_of_isClosed_range hT,
      hS_eq, range_comp_of_isUnit T hG], ?_⟩
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h := DFunLike.congr_fun hT_PTG x
    have hx' : rangeProj T (G x) = 0 := hx
    change T (rangeProj T (G x)) = S x at h; rw [← h, hx', map_zero]
  · have h := DFunLike.congr_fun hPTG_eq x
    change rangeProj T (G x) = T.moorePenrose hT (S x) at h
    change rangeProj T (G x) = 0; rw [h, hx, map_zero]

/-- If `T` is a closed-range self-adjoint operator and `S = T ∘L G` with `IsUnit G`, then the
projection proper splitting of `T` converges if and only if the induced proper splitting
`S = rangeProj T ∘L G - projSplittingRest T ∘L G` of `S` converges. -/
theorem projSplittingConverges_iff_induced_comp_isUnit {S T G : H →L[ℂ] H}
    (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hG : IsUnit G)
    (hS_eq : S = T ∘L G) :
    ProjSplittingConverges T hsaT hT ↔
      ProperSplittingConverges S (rangeProj T ∘L G) (projSplittingRest T ∘L G)
        (isClosed_range_of_eq_comp_isUnit hT hG hS_eq)
        (isProperSplitting_induced_proj_comp_isUnit hsaT hT hG hS_eq) := by
  let hS := isClosed_range_of_eq_comp_isUnit hT hG hS_eq
  let hsplitS := isProperSplitting_induced_proj_comp_isUnit hsaT hT hG hS_eq
  let hUcl := hsplitS.isClosed_range hS
  have hS_range : S.range = T.range := by rw [hS_eq, range_comp_of_isUnit T hG]
  have hPT_eq : rangeProj T = T.moorePenrose hT ∘L T := by
    rw [← rangeProj_eq_of_isSelfAdjoint hsaT, moorePenrose_comp_eq_rangeProj_adjoint hT]
  have hPTG_eq : rangeProj T ∘L G = T.moorePenrose hT ∘L S := by
    rw [hPT_eq, ContinuousLinearMap.comp_assoc, ← hS_eq]
  have hTmp_sa : IsSelfAdjoint (T.moorePenrose hT) :=
    ContinuousLinearMap.isSelfAdjoint_moorePenrose hT hsaT
  have hTmp_adj : (T.moorePenrose hT).adjoint = T.moorePenrose hT := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hTmp_sa.star_eq]
  have hTadj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hsaT.star_eq]
  have hTmp_range : (T.moorePenrose hT).range = S.range := by
    rw [T.range_moorePenrose hT, T.orthogonal_ker, hTadj, hT.submodule_topologicalClosure_eq,
      hS_range]
  have hTmp_cl : IsClosed ((T.moorePenrose hT).range : Set H) := T.isClosed_range_moorePenrose hT
  have hTmpS_cl : IsClosed ((T.moorePenrose hT ∘L S).range : Set H) := by rwa [← hPTG_eq]
  have hrol : (T.moorePenrose hT ∘L S).moorePenrose hTmpS_cl = S.moorePenrose hS ∘L T := by
    have h := (moorePenrose_comp_eq_iff_range hTmp_cl hS hTmpS_cl).mpr ⟨?_, ?_⟩
    · rwa [T.moorePenrose_moorePenrose hT] at h
    · rintro _ ⟨x, rfl⟩; rw [← hTmp_range, hTmp_adj]; exact ⟨(T.moorePenrose hT ∘L S) x, rfl⟩
    · rintro _ ⟨x, rfl⟩; rw [hTmp_adj, hTmp_range]; exact ⟨(S.adjoint ∘L T.moorePenrose hT) x, rfl⟩
  have hUmp : (rangeProj T ∘L G).moorePenrose hUcl = S.moorePenrose hS ∘L T := by
    have hcongr : (rangeProj T ∘L G).moorePenrose hUcl =
        (T.moorePenrose hT ∘L S).moorePenrose hTmpS_cl := by congr 1
    rw [hcongr, hrol]
  have hT_PT : T ∘L rangeProj T = T := by
    rw [← rangeProj_eq_of_isSelfAdjoint hsaT, self_comp_rangeProj_adjoint]
  have hPT_S : rangeProj T ∘L S = S := by
    have hrp : rangeProj T = rangeProj S := by rw [rangeProj_def, rangeProj_def, hS_range]
    rw [hrp, rangeProj_comp_self]
  have hTVG : T ∘L (projSplittingRest T ∘L G) = projSplittingRest T ∘L S := calc
    T ∘L (projSplittingRest T ∘L G) = (T ∘L rangeProj T - T ∘L T) ∘L G := by
      simp only [projSplittingRest_def, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
    _ = S - T ∘L S := by
      rw [hT_PT, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, ← hS_eq]
    _ = projSplittingRest T ∘L S := by
      rw [projSplittingRest_def, ContinuousLinearMap.sub_comp, hPT_S]
  have hrho_eq :
      opSpectralRadius ((rangeProj T ∘L G).moorePenrose hUcl ∘L (projSplittingRest T ∘L G)) =
        opSpectralRadius (rangeProj T ∘L projSplittingRest T) := calc
    opSpectralRadius ((rangeProj T ∘L G).moorePenrose hUcl ∘L (projSplittingRest T ∘L G))
        = opSpectralRadius (S.moorePenrose hS ∘L (projSplittingRest T ∘L S)) := by
          rw [hUmp, ContinuousLinearMap.comp_assoc, hTVG]
    _ = opSpectralRadius (projSplittingRest T ∘L (S ∘L S.moorePenrose hS)) := by
          rw [opSpectralRadius_comp_comm, ContinuousLinearMap.comp_assoc]
    _ = opSpectralRadius (projSplittingRest T ∘L rangeProj T) := by
          rw [comp_moorePenrose_eq_rangeProj hS, rangeProj_def, rangeProj_def, hS_range]
    _ = opSpectralRadius (rangeProj T ∘L projSplittingRest T) := opSpectralRadius_comp_comm _ _
  rw [projSplittingConverges_iff, properSplittingConverges_iff, hrho_eq]

/-- Right-composing a closed-range operator `T` with a unitary operator `W` preserves closed
range. -/
theorem isClosed_range_of_eq_comp_unitary {S T W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W) :
    IsClosed (S.range : Set H) :=
  isClosed_range_of_eq_comp_isUnit hT (isUnit_of_mem_unitary hW) hS_eq

/-- If `T = U - V` is a proper splitting and `S = T ∘L W` for a unitary operator `W`, then
`S = (U ∘L W) - (V ∘L W)` is a proper splitting of `S`. -/
theorem isProperSplitting_comp_unitary {S T U V W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W) (hsplit : IsProperSplitting T U V) :
    IsProperSplitting S (U ∘L W) (V ∘L W) := by
  rw [isProperSplitting_iff]
  have hWu : IsUnit W := isUnit_of_mem_unitary hW
  refine ⟨by rw [hS_eq, hsplit.eq_sub, ContinuousLinearMap.sub_comp],
    by rw [range_comp_of_isUnit U hWu, hsplit.range_eq, hS_eq, range_comp_of_isUnit T hWu], ?_⟩
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hS_eq, ContinuousLinearMap.comp_apply]
  change W x ∈ U.ker ↔ W x ∈ T.ker; rw [hsplit.ker_eq]

private lemma moorePenrose_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H))
    (hWcl : IsClosed (W.range : Set H)) :
    W.moorePenrose hWcl = W.adjoint := by
  have hWWa : W ∘L W.adjoint = 1 := self_comp_adjoint_of_mem_unitary hW
  have hWaW : W.adjoint ∘L W = 1 := adjoint_comp_self_of_mem_unitary hW
  have hrpW : rangeProj W = 1 := rangeProj_of_range_eq_top (range_eq_top_of_mem_unitary hW)
  have hrpWa : rangeProj W.adjoint = 1 :=
    rangeProj_of_range_eq_top (range_eq_top_of_mem_unitary (adjoint_mem_unitary hW))
  symm
  refine (eq_moorePenrose_iff_rangeProj hWcl W.adjoint).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, hWWa, one_comp_eq]
  · rw [← ContinuousLinearMap.comp_assoc, hWaW, one_comp_eq]
  · rw [hWWa, hrpW]
  · rw [hWaW, hrpWa]

/-- Reverse-order identity `(U ∘L W)⁺ = W.adjoint ∘L U⁺` when `U` has closed range and `W` is
unitary. -/
theorem moorePenrose_comp_unitary {U W : H →L[ℂ] H} (hU : IsClosed (U.range : Set H))
    (hW : W ∈ unitary (H →L[ℂ] H)) (hUW : IsClosed ((U ∘L W).range : Set H)) :
    (U ∘L W).moorePenrose hUW = W.adjoint ∘L U.moorePenrose hU := by
  have hWrange : W.range = ⊤ := range_eq_top_of_mem_unitary hW
  have hWcl : IsClosed (W.range : Set H) := hWrange ▸ isClosed_univ
  rw [← moorePenrose_of_mem_unitary hW hWcl]
  refine (moorePenrose_comp_eq_iff_range hU hWcl hUW).mpr ⟨hWrange ▸ le_top, ?_⟩
  rw [← ContinuousLinearMap.comp_assoc, self_comp_adjoint_of_mem_unitary hW, one_comp_eq]

/-- Spectral-radius invariance of the iteration operator under right unitary multiplication:
`opSpectralRadius ((U ∘L W)⁺ ∘L (V ∘L W)) = opSpectralRadius (U⁺ ∘L V)`. -/
theorem opSpectralRadius_induced_comp_unitary {U V W : H →L[ℂ] H}
    (hU : IsClosed (U.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H))
    (hUW : IsClosed ((U ∘L W).range : Set H)) :
    opSpectralRadius ((U ∘L W).moorePenrose hUW ∘L (V ∘L W)) =
      opSpectralRadius (U.moorePenrose hU ∘L V) := by
  rw [moorePenrose_comp_unitary hU hW hUW, ContinuousLinearMap.comp_assoc,
    opSpectralRadius_comp_comm W.adjoint]
  simp only [ContinuousLinearMap.comp_assoc, self_comp_adjoint_of_mem_unitary hW, comp_one_eq]

/-- If `T = U - V` is a proper splitting of a closed-range operator `T` and `S = T ∘L W` for a
unitary operator `W`, then `T = U - V` converges if and only if `S = (U ∘L W) - (V ∘L W)`
converges. -/
theorem properSplittingConverges_iff_comp_unitary {S T U V W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W)
    (hsplit : IsProperSplitting T U V) :
    ProperSplittingConverges T U V hT hsplit ↔
      ProperSplittingConverges S (U ∘L W) (V ∘L W)
        (isClosed_range_of_eq_comp_unitary hT hW hS_eq)
        (isProperSplitting_comp_unitary hW hS_eq hsplit) := by
  rw [properSplittingConverges_iff, properSplittingConverges_iff,
    opSpectralRadius_induced_comp_unitary (hsplit.isClosed_range hT) hW]

private lemma modulus_comp_unitary (T : H →L[ℂ] H) {W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) :
    (T ∘L W).modulus = W.adjoint ∘L T.modulus ∘L W := by
  symm; rw [ContinuousLinearMap.eq_modulus_iff]
  let R := CFC.sqrt T.modulus ∘L W
  have hsq_mod : CFC.sqrt T.modulus ∘L CFC.sqrt T.modulus = T.modulus := by
    rw [← ContinuousLinearMap.mul_def]; exact CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
  have hsa : (CFC.sqrt T.modulus).adjoint = CFC.sqrt T.modulus := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T.modulus)).star_eq]
  have hR_sq : R.adjoint ∘L R = W.adjoint ∘L T.modulus ∘L W := calc
    R.adjoint ∘L R = W.adjoint ∘L ((CFC.sqrt T.modulus ∘L CFC.sqrt T.modulus) ∘L W) := by
      simp only [R, ContinuousLinearMap.adjoint_comp, hsa, ContinuousLinearMap.comp_assoc]
    _ = W.adjoint ∘L T.modulus ∘L W := by rw [hsq_mod]
  have hnonneg : 0 ≤ W.adjoint ∘L T.modulus ∘L W := by
    rw [← hR_sq, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
    exact star_mul_self_nonneg R
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg, ?_⟩
  calc
    (W.adjoint ∘L T.modulus ∘L W) ∘L (W.adjoint ∘L T.modulus ∘L W)
        = W.adjoint ∘L (T.modulus ∘L ((W ∘L W.adjoint) ∘L (T.modulus ∘L W))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = W.adjoint ∘L ((T.modulus ∘L T.modulus) ∘L W) := by
          rw [self_comp_adjoint_of_mem_unitary hW, one_comp_eq, ContinuousLinearMap.comp_assoc]
    _ = (T ∘L W).adjoint ∘L (T ∘L W) := by
          rw [T.modulus_comp_modulus, ContinuousLinearMap.adjoint_comp]
          simp only [ContinuousLinearMap.comp_assoc]

/-- If `S = T ∘L W` for a unitary operator `W`, then `S.polarFactor = T.polarFactor ∘L W`. -/
theorem polarFactor_of_eq_comp_unitary {S T W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W) :
    S.polarFactor = T.polarFactor ∘L W := by
  subst hS_eq; symm; rw [ContinuousLinearMap.eq_polarFactor_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · calc
      (T.polarFactor ∘L W) ∘L (T ∘L W).modulus
          = T.polarFactor ∘L ((W ∘L W.adjoint) ∘L (T.modulus ∘L W)) := by
            rw [modulus_comp_unitary T hW]; simp only [ContinuousLinearMap.comp_assoc]
      _ = (T.polarFactor ∘L T.modulus) ∘L W := by
            rw [self_comp_adjoint_of_mem_unitary hW, one_comp_eq, ContinuousLinearMap.comp_assoc]
      _ = T ∘L W := by rw [T.polarFactor_comp_modulus]
  · rw [ContinuousLinearMap.comp_apply]
    exact T.polarFactor_apply_of_mem_ker hx

/-- If `S = T ∘L W` for a unitary operator `W`, then
`polarSplittingRest S = polarSplittingRest T ∘L W`. -/
theorem polarSplittingRest_of_eq_comp_unitary {S T W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W) :
    polarSplittingRest S = polarSplittingRest T ∘L W := by
  rw [polarSplittingRest_def, polarFactor_of_eq_comp_unitary hW hS_eq, hS_eq,
    ← ContinuousLinearMap.sub_comp, ← polarSplittingRest_def]

/-- If `S = T ∘L W` for self-adjoint operators `S, T` with `T` of closed range and `W` unitary,
then `S.moorePenrose hS = T.moorePenrose hT ∘L W`. -/
theorem moorePenrose_of_eq_comp_unitary_of_isSelfAdjoint {S T W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W)
    (hsaS : IsSelfAdjoint S) (hsaT : IsSelfAdjoint T) :
    S.moorePenrose (isClosed_range_of_eq_comp_unitary hT hW hS_eq) =
      T.moorePenrose hT ∘L W := by
  let hS := isClosed_range_of_eq_comp_unitary hT hW hS_eq
  have hS_adj : S.adjoint = S := by rw [← ContinuousLinearMap.star_eq_adjoint, hsaS.star_eq]
  have hT_adj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hsaT.star_eq]
  have hS_WaT : S = W.adjoint ∘L T := by
    rw [← hS_adj, hS_eq, ContinuousLinearMap.adjoint_comp, hT_adj]
  have hWa_mem : W.adjoint ∈ unitary (H →L[ℂ] H) := adjoint_mem_unitary hW
  have hWa_cl : IsClosed (W.adjoint.range : Set H) :=
    (range_eq_top_of_mem_unitary hWa_mem) ▸ isClosed_univ
  have hWaT_cl : IsClosed ((W.adjoint ∘L T).range : Set H) := by rwa [← hS_WaT]
  have hcongr : S.moorePenrose hS = (W.adjoint ∘L T).moorePenrose hWaT_cl := by congr 1
  rw [hcongr]
  have hrol := (moorePenrose_comp_eq_iff_range hWa_cl hT hWaT_cl).mpr ⟨?_, ?_⟩
  · rw [hrol, moorePenrose_of_mem_unitary hWa_mem hWa_cl, ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc,
      self_comp_adjoint_of_mem_unitary hW, one_comp_eq]
  · rw [ContinuousLinearMap.adjoint_adjoint, range_eq_top_of_mem_unitary hW]; exact le_top

/-- If `S = T ∘L W` for self-adjoint operators `S, T` with `T` of closed range and `W` unitary,
then `mpSplittingRest S hS = mpSplittingRest T hT ∘L W`. -/
theorem mpSplittingRest_of_eq_comp_unitary_of_isSelfAdjoint {S T W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W)
    (hsaS : IsSelfAdjoint S) (hsaT : IsSelfAdjoint T) :
    mpSplittingRest S (isClosed_range_of_eq_comp_unitary hT hW hS_eq) =
      mpSplittingRest T hT ∘L W := by
  rw [mpSplittingRest_def, moorePenrose_of_eq_comp_unitary_of_isSelfAdjoint hT hW hS_eq hsaS hsaT,
    hS_eq, ← ContinuousLinearMap.sub_comp, ← mpSplittingRest_def]

/-- If `S = T ∘L W` with `T` of closed range and `W` unitary, then the polar proper splitting of
`T` converges if and only if the polar proper splitting of `S` converges. -/
theorem polarSplittingConverges_iff_of_eq_comp_unitary {S T W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W) :
    PolarSplittingConverges T hT ↔
      PolarSplittingConverges S (isClosed_range_of_eq_comp_unitary hT hW hS_eq) := by
  let hS := isClosed_range_of_eq_comp_unitary hT hW hS_eq
  rw [polarSplittingConverges_def, polarSplittingConverges_def,
    properSplittingConverges_iff_comp_unitary hT hW hS_eq (isProperSplitting_polar hT),
    properSplittingConverges_iff, properSplittingConverges_iff]
  have h1 : (T.polarFactor ∘L W).moorePenrose
      ((isProperSplitting_comp_unitary hW hS_eq (isProperSplitting_polar hT)).isClosed_range hS) =
      S.polarFactor.moorePenrose ((isProperSplitting_polar hS).isClosed_range hS) := by
    congr 1; exact (polarFactor_of_eq_comp_unitary hW hS_eq).symm
  rw [h1, ← polarSplittingRest_of_eq_comp_unitary hW hS_eq]

/-- If `S = T ∘L W` for self-adjoint operators `S, T` with `T` of closed range and `W` unitary,
then the Moore–Penrose proper splitting of `T` converges if and only if the Moore–Penrose proper
splitting of `S` converges. -/
theorem mpSplittingConverges_iff_of_eq_comp_unitary {S T W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W ∈ unitary (H →L[ℂ] H)) (hS_eq : S = T ∘L W)
    (hsaS : IsSelfAdjoint S) (hsaT : IsSelfAdjoint T) :
    MPSplittingConverges T hsaT hT ↔
      MPSplittingConverges S hsaS (isClosed_range_of_eq_comp_unitary hT hW hS_eq) := by
  let hS := isClosed_range_of_eq_comp_unitary hT hW hS_eq
  rw [mpSplittingConverges_def, mpSplittingConverges_def,
    properSplittingConverges_iff_comp_unitary hT hW hS_eq (isProperSplitting_mp hsaT hT),
    properSplittingConverges_iff, properSplittingConverges_iff]
  have h1 : (T.moorePenrose hT ∘L W).moorePenrose
      ((isProperSplitting_comp_unitary hW hS_eq (isProperSplitting_mp hsaT hT)).isClosed_range hS) =
      (S.moorePenrose hS).moorePenrose ((isProperSplitting_mp hsaS hS).isClosed_range hS) := by
    congr 1; exact (moorePenrose_of_eq_comp_unitary_of_isSelfAdjoint hT hW hS_eq hsaS hsaT).symm
  rw [h1, ← mpSplittingRest_of_eq_comp_unitary_of_isSelfAdjoint hT hW hS_eq hsaS hsaT]

/-- Unitary conjugation `S = U ∘L T ∘L U.adjoint` preserves closed range. -/
theorem isClosed_range_of_eq_unitary_conj {S T U : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hU : U ∈ unitary (H →L[ℂ] H))
    (hS_eq : S = U ∘L T ∘L U.adjoint) :
    IsClosed (S.range : Set H) := by
  let B := T ∘L U.adjoint
  have hBcl : IsClosed (B.range : Set H) :=
    isClosed_range_of_eq_comp_unitary hT (adjoint_mem_unitary hU) rfl
  have hset : (S.range : Set H) = U.adjoint ⁻¹' (B.range : Set H) := by
    ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · rw [← hx, hS_eq]
      exact (DFunLike.congr_fun (adjoint_comp_self_of_mem_unitary hU) (B x)).symm
    · rw [hS_eq]; change U (B x) = y
      rw [hx]; exact DFunLike.congr_fun (self_comp_adjoint_of_mem_unitary hU) y
  rw [hset]; exact IsClosed.preimage U.adjoint.continuous hBcl

private lemma polarFactor_unitary_comp {T U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    (U ∘L T).polarFactor = U ∘L T.polarFactor := by
  have hmod : (U ∘L T).modulus = T.modulus := by
    symm; rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨T.isPositive_modulus, ?_⟩
    calc
      T.modulus ∘L T.modulus = T.adjoint ∘L ((U.adjoint ∘L U) ∘L T) := by
        rw [adjoint_comp_self_of_mem_unitary hU, one_comp_eq, T.modulus_comp_modulus]
      _ = (U ∘L T).adjoint ∘L (U ∘L T) := by
        simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  symm; rw [ContinuousLinearMap.eq_polarFactor_iff]
  refine ⟨by rw [hmod, ContinuousLinearMap.comp_assoc, T.polarFactor_comp_modulus], fun x hx ↦ ?_⟩
  have hx0 : (U ∘L T) x = 0 := hx
  have h : (U.adjoint ∘L (U ∘L T)) x = 0 := by
    change U.adjoint ((U ∘L T) x) = 0; rw [hx0, map_zero]
  rw [← ContinuousLinearMap.comp_assoc, adjoint_comp_self_of_mem_unitary hU, one_comp_eq] at h
  rw [ContinuousLinearMap.comp_apply, T.polarFactor_apply_of_mem_ker (LinearMap.mem_ker.mpr h),
    map_zero]

/-- For `S = U ∘L T ∘L U.adjoint` with `U` unitary,
`S.polarFactor = U ∘L T.polarFactor ∘L U.adjoint`. -/
theorem polarFactor_of_eq_unitary_conj {S T U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hS_eq : S = U ∘L T ∘L U.adjoint) :
    S.polarFactor = U ∘L T.polarFactor ∘L U.adjoint := by
  have hS_eq' : S = (U ∘L T) ∘L U.adjoint := by rw [hS_eq, ContinuousLinearMap.comp_assoc]
  rw [polarFactor_of_eq_comp_unitary (adjoint_mem_unitary hU) hS_eq', polarFactor_unitary_comp hU,
    ContinuousLinearMap.comp_assoc]

/-- For `S = U ∘L T ∘L U.adjoint` with `U` unitary,
`polarSplittingRest S = U ∘L polarSplittingRest T ∘L U.adjoint`. -/
theorem polarSplittingRest_of_eq_unitary_conj {S T U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hS_eq : S = U ∘L T ∘L U.adjoint) :
    polarSplittingRest S = U ∘L polarSplittingRest T ∘L U.adjoint := by
  rw [polarSplittingRest_def, polarFactor_of_eq_unitary_conj hU hS_eq, hS_eq]
  ext x; simp [polarSplittingRest_def]

/-- Unitary-orbit invariance of the spectral radius of the polar proper splitting iteration
operator: when `S = U ∘L T ∘L U.adjoint` with `U` unitary,
`opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) =
  opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T)`. -/
theorem opSpectralRadius_polarSplitting_of_eq_unitary_conj {S T U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hS_eq : S = U ∘L T ∘L U.adjoint) :
    opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) =
      opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) := by
  have hid : S.polarFactor.adjoint ∘L polarSplittingRest S =
      U ∘L (T.polarFactor.adjoint ∘L polarSplittingRest T) ∘L U.adjoint := by
    rw [polarFactor_of_eq_unitary_conj hU hS_eq, polarSplittingRest_of_eq_unitary_conj hU hS_eq]
    calc
      (U ∘L T.polarFactor ∘L U.adjoint).adjoint ∘L (U ∘L polarSplittingRest T ∘L U.adjoint)
          = U ∘L (T.polarFactor.adjoint ∘L ((U.adjoint ∘L U) ∘L
              (polarSplittingRest T ∘L U.adjoint))) := by
            simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
              ContinuousLinearMap.comp_assoc]
      _ = U ∘L (T.polarFactor.adjoint ∘L polarSplittingRest T) ∘L U.adjoint := by
            rw [adjoint_comp_self_of_mem_unitary hU, one_comp_eq]
            simp only [ContinuousLinearMap.comp_assoc]
  rw [hid, opSpectralRadius_conj_unitary _ hU]

/-- For `S = U ∘L T ∘L U.adjoint` with `T` of closed range and `U` unitary, the polar proper
splitting of `S` converges if and only if the polar proper splitting of `T` converges. -/
theorem polarSplittingConverges_iff_of_eq_unitary_conj {S T U : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hU : U ∈ unitary (H →L[ℂ] H))
    (hS_eq : S = U ∘L T ∘L U.adjoint) :
    PolarSplittingConverges S (isClosed_range_of_eq_unitary_conj hT hU hS_eq) ↔
      PolarSplittingConverges T hT := by
  rw [polarSplittingConverges_iff, polarSplittingConverges_iff,
    opSpectralRadius_polarSplitting_of_eq_unitary_conj hU hS_eq]

end InducedSplittings

/-! ### 6. Concrete witnesses for product classes and oblique split operators -/

section ConcreteWitnesses

/-- Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` verifying strictness of the inclusions
`MemProjMulProj ⊂ MemProjMulPositive ⊂ MemProjMulHermitian` and showing that `MemProjMulHermitian`
contains closed-range operators that are not split operators. -/
theorem exists_strict_inclusions_and_not_splitOperator_productClasses :
    (∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      MemProjMulPositive T ∧ ¬ MemProjMulProj T) ∧
    (∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      MemProjMulHermitian T ∧ ¬ MemProjMulPositive T) ∧
    (∃ N : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsClosed (N.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        MemProjMulHermitian N ∧ ¬ N.IsSplitOperator) := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : H₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : H₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (he₀_0 ▸ congrArg (fun v : H₂ ↦ v 0) h0)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(2 : ℂ) • (1 : H₂ →L[ℂ] H₂), ?_, fun hproj ↦ ?_⟩
    · rw [memProjMulPositive_iff]
      refine ⟨1, (2 : ℂ) • 1, ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩, ?_,
        (one_comp_eq _).symm⟩
      have hsq : star ((Real.sqrt 2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) *
          ((Real.sqrt 2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) = (2 : ℂ) • 1 := by
        simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
          smul_mul_smul_comm, mul_one]
        congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
      rw [← hsq]; exact star_mul_self_nonneg _
    · have hnorm_le : ‖(2 : ℂ) • (1 : H₂ →L[ℂ] H₂)‖ ≤ 1 := by
        rw [hproj.eq_rangeProj_comp_rangeProj_adjoint]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (opNorm_rangeProj_le_one _) (opNorm_rangeProj_le_one _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have hnorm_eq : ‖(2 : ℂ) • (1 : H₂ →L[ℂ] H₂)‖ = 2 := by rw [norm_smul, norm_one]; norm_num
      linarith
  · refine ⟨-(1 : H₂ →L[ℂ] H₂), (memProjMulHermitian_iff _).mpr
      ⟨1, -1, ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩, (IsSelfAdjoint.one _).neg,
        (one_comp_eq _).symm⟩, fun hpos ↦ ?_⟩
    have hcl : IsClosed ((-(1 : H₂ →L[ℂ] H₂)).range : Set H₂) :=
      Submodule.isClosed_of_finiteDimensional _
    have hnonneg := ((memProjMulPositive_iff_isSplitOperator_and_nonneg hcl).mp hpos).2
    have hrp : rangeProj (-(1 : H₂ →L[ℂ] H₂)) = 1 :=
      rangeProj_of_range_eq_top (Submodule.eq_top_iff'.mpr fun y ↦ ⟨-y, by simp⟩)
    rw [hrp, comp_one_eq] at hnonneg
    have hre := (ContinuousLinearMap.le_def.mp hnonneg).2 e₀
    simp only [sub_zero, ContinuousLinearMap.reApplyInnerSelf_apply, neg_apply,
      one_apply_eq_self, inner_neg_left, map_neg] at hre
    have hre_eq : RCLike.re ⟪e₀, e₀⟫_ℂ = ‖e₀‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) e₀).symm
    linarith [hre_eq, sq_pos_of_pos (norm_pos_iff.mpr he₀_ne)]
  · let P : H₂ →L[ℂ] H₂ := (EuclideanSpace.proj (0 : Fin 2) : H₂ →L[ℂ] ℂ).smulRight e₀
    let B : H₂ →L[ℂ] H₂ :=
      (EuclideanSpace.proj (1 : Fin 2) : H₂ →L[ℂ] ℂ).smulRight e₀ +
      (EuclideanSpace.proj (0 : Fin 2) : H₂ →L[ℂ] ℂ).smulRight e₁
    let N : H₂ →L[ℂ] H₂ := P ∘L B
    have hP_apply (x : H₂) : P x = (x 0) • e₀ := rfl
    have hB_apply (x : H₂) : B x = (x 1) • e₀ + (x 0) • e₁ := rfl
    have hP_idem : IsIdempotentElem P := ContinuousLinearMap.ext fun x ↦ by
      change P (P x) = P x
      rw [hP_apply, hP_apply, PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    have h_in0 (x : H₂) : ⟪e₀, x⟫_ℂ = x 0 := by
      dsimp [e₀]; rw [EuclideanSpace.inner_single_left]; simp
    have h_in1 (x : H₂) : ⟪e₁, x⟫_ℂ = x 1 := by
      dsimp [e₁]; rw [EuclideanSpace.inner_single_left]; simp
    have h_in0r (x : H₂) : ⟪x, e₀⟫_ℂ = starRingEnd ℂ (x 0) := by
      dsimp [e₀]; rw [EuclideanSpace.inner_single_right]; simp
    have h_in1r (x : H₂) : ⟪x, e₁⟫_ℂ = starRingEnd ℂ (x 1) := by
      dsimp [e₁]; rw [EuclideanSpace.inner_single_right]; simp
    have hP_sa : IsSelfAdjoint P := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; symm
      rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
      rw [hP_apply, hP_apply, inner_smul_left, inner_smul_right, h_in0, h_in0r, mul_comm]
    have hB_sa : IsSelfAdjoint B := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; symm
      rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
      rw [hB_apply, hB_apply, inner_add_left, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, h_in0, h_in1, h_in0r, h_in1r]; ring
    have hN_apply (x : H₂) : N x = (x 1) • e₀ := by
      change P (B x) = (x 1) • e₀
      rw [hB_apply, hP_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        he₀_0, he₁_0, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    refine ⟨N, Submodule.isClosed_of_finiteDimensional _,
      (memProjMulHermitian_iff _).mpr ⟨P, B, ⟨hP_idem, hP_sa⟩, hB_sa, rfl⟩, fun hsplit ↦ ?_⟩
    have he₀_ran : e₀ ∈ N.range :=
      ⟨e₁, by rw [ContinuousLinearMap.coe_coe, hN_apply, he₁_1, one_smul]⟩
    have he₀_ker : e₀ ∈ N.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hN_apply, he₀_1, zero_smul]
    have hbot : e₀ ∈ N.range ⊓ N.ker := ⟨he₀_ran, he₀_ker⟩
    rw [((N.isSplitOperator_iff).mp hsplit).inf_eq_bot, Submodule.mem_bot] at hbot
    exact he₀_ne hbot

/-- Concrete non-degenerate oblique split operator `T` on `EuclideanSpace ℂ (Fin 2)` satisfying
`T.ker ≠ ⊥`, `T.range ≠ ⊥`, `T.range ≠ T.adjoint.range`, `qSplittingRest T hT ≠ 0`, and
`groupSplittingRest T hT ≠ 0` for which both the `Q_T`-proper splitting and the group proper
splitting converge simultaneously. -/
theorem exists_oblique_splitOperator_q_and_group_converges_finTwo :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hT : T.IsSplitOperator),
      T.ker ≠ ⊥ ∧ T.range ≠ ⊥ ∧ T.range ≠ T.adjoint.range ∧
        qSplittingRest T hT ≠ 0 ∧ groupSplittingRest T hT ≠ 0 ∧
        QSplittingConverges T hT ∧ GroupSplittingConverges T hT := by
  obtain ⟨Q, hQ_split, hQ_idem, hQ_ker, hQ_ran, hQ_oblique, -⟩ :=
    ContinuousLinearMap.exists_oblique_splitOperator_groupInverse_ne_moorePenrose_finTwo ℂ
  let T := (1 / 2 : ℂ) • Q
  have hc_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hsmul_ran (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      (((1 / 2 : ℂ) • A).range) = A.range := by
    ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(1 / 2 : ℂ) • x, by rwa [map_smul]⟩,
      fun ⟨x, hx⟩ ↦ ⟨(2 : ℂ) • x, by rw [map_smul, smul_smul]; norm_num; exact hx⟩⟩
  have hT_range : T.range = Q.range := hsmul_ran Q
  have hT_ker : T.ker = Q.ker := by
    ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T, smul_apply, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc_ne, Or.inr⟩
  have hT : T.IsSplitOperator := by
    rw [T.isSplitOperator_iff, hT_range, hT_ker]; exact (Q.isSplitOperator_iff).mp hQ_split
  have hT_adj_range : T.adjoint.range = Q.adjoint.range := by
    have hstar : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hTadj : T.adjoint = (1 / 2 : ℂ) • Q.adjoint := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
      dsimp [T]; rw [star_smul, hstar]
    rw [hTadj]; exact hsmul_ran Q.adjoint
  have hx (y : EuclideanSpace ℂ (Fin 2)) : Q (Q y) = Q y := DFunLike.congr_fun hQ_idem y
  have hQT_eq : T.rangeKerProj hT = Q := ContinuousLinearMap.ext fun x ↦ by
    rcases (hT_range ▸ T.rangeKerProj_apply_mem_range hT x : T.rangeKerProj hT x ∈ Q.range) with
      ⟨z, hz⟩
    have h1 : Q (T.rangeKerProj hT x) = T.rangeKerProj hT x := by rw [← hz]; exact hx z
    have hk : x - T.rangeKerProj hT x ∈ Q.ker := by
      rw [← hT_ker, ← T.ker_rangeKerProj hT, LinearMap.mem_ker, map_sub]
      have h : T.rangeKerProj hT (T.rangeKerProj hT x) = T.rangeKerProj hT x :=
        DFunLike.congr_fun (T.isIdempotentElem_rangeKerProj hT) x
      change T.rangeKerProj hT x - T.rangeKerProj hT (T.rangeKerProj hT x) = 0; rw [h, sub_self]
    have h2 : Q (x - T.rangeKerProj hT x) = 0 := LinearMap.mem_ker.mp hk
    rw [map_sub, h1, sub_eq_zero] at h2; exact h2.symm
  have hTgi_eq : T.groupInverse hT = (2 : ℂ) • Q := by
    symm; rw [T.eq_groupInverse_iff_isGroupInverse hT, T.isGroupInverse_iff]
    refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_,
      ContinuousLinearMap.ext fun x ↦ ?_⟩
    · change (1 / 2 : ℂ) • Q ((2 : ℂ) • Q ((1 / 2 : ℂ) • Q x)) = (1 / 2 : ℂ) • Q x
      rw [map_smul, hx, map_smul, hx, smul_smul, smul_smul]; norm_num
    · change (2 : ℂ) • Q ((1 / 2 : ℂ) • Q ((2 : ℂ) • Q x)) = (2 : ℂ) • Q x
      rw [map_smul, hx, map_smul, hx, smul_smul, smul_smul]; norm_num
    · change (1 / 2 : ℂ) • Q ((2 : ℂ) • Q x) = (2 : ℂ) • Q ((1 / 2 : ℂ) • Q x)
      rw [map_smul, map_smul, smul_smul, smul_smul]; norm_num
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    hQ_ran (by rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero])
  have hqRest_ne : qSplittingRest T hT ≠ 0 := by
    rw [qSplittingRest_def, hQT_eq]
    have hsub : Q - T = (1 / 2 : ℂ) • Q := by
      dsimp [T]; nth_rw 1 [← one_smul ℂ Q]; rw [← sub_smul]; norm_num
    rw [hsub]; exact smul_ne_zero hc_ne hQ_ne
  have hgRest_ne : groupSplittingRest T hT ≠ 0 := by
    rw [groupSplittingRest_def, hTgi_eq]
    have hsub : (2 : ℂ) • Q - T = (3 / 2 : ℂ) • Q := by dsimp [T]; rw [← sub_smul]; norm_num
    rw [hsub]; exact smul_ne_zero (by norm_num) hQ_ne
  have hPT_Q : rangeProj T.adjoint ∘L Q = rangeProj T.adjoint :=
    hQT_eq ▸ rangeProj_adjoint_comp_rangeKerProj hT
  have hq_norm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 := by
    have hT_def : T = (1 / 2 : ℂ) • Q := rfl
    have hid : rangeProj T.adjoint ∘L (1 - T) = (1 / 2 : ℂ) • rangeProj T.adjoint := by
      rw [ContinuousLinearMap.comp_sub, comp_one_eq]; conv_lhs => rhs; rhs; rw [hT_def]
      rw [ContinuousLinearMap.comp_smul, hPT_Q]
      nth_rw 1 [← one_smul ℂ (rangeProj T.adjoint)]; rw [← sub_smul]; norm_num
    rw [hid, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [opNorm_rangeProj_le_one T.adjoint]
  have hg_norm : ‖rangeProj T.adjoint ∘L (1 - T ^ 2)‖ < 1 := by
    have hT2 : T ^ 2 = (1 / 4 : ℂ) • Q := by
      rw [sq, ContinuousLinearMap.mul_def]; refine ContinuousLinearMap.ext fun x ↦ ?_
      change (1 / 2 : ℂ) • Q ((1 / 2 : ℂ) • Q x) = (1 / 4 : ℂ) • Q x
      rw [map_smul, hx, smul_smul]; norm_num
    have hid : rangeProj T.adjoint ∘L (1 - T ^ 2) = (3 / 4 : ℂ) • rangeProj T.adjoint := by
      rw [hT2, ContinuousLinearMap.comp_sub, comp_one_eq, ContinuousLinearMap.comp_smul, hPT_Q]
      nth_rw 1 [← one_smul ℂ (rangeProj T.adjoint)]; rw [← sub_smul]; norm_num
    rw [hid, norm_smul, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    linarith [opNorm_rangeProj_le_one T.adjoint]
  exact ⟨T, hT, hT_ker ▸ hQ_ker, hT_range ▸ hQ_ran, by rwa [hT_range, hT_adj_range],
    hqRest_ne, hgRest_ne, qSplittingConverges_of_opNorm_lt_one hT hq_norm,
    groupSplittingConverges_of_opNorm_lt_one hT hg_norm⟩

end ConcreteWitnesses

end Papers.arxiv_2403_10247
