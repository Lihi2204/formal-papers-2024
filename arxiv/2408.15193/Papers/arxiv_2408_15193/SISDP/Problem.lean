module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Semi-Infinite Semidefinite Programming (SI-SDP) Formulation

Formalizes the semi-infinite semidefinite program ($\mathrm{SI\text{-}SDP}$) setup from Section 2
(`Problem_Setup.tex`) of Das, Ganguly, Aravind, and Chatterjee (`arXiv:2408.15193`):

1. **Symmetric matrix decision space and dimension**: `Matrix.SymmFrobenius (Fin n)` with real
   dimension `nBar n = n * (n + 1) / 2`, together with the Euclidean closed unit ball
   `unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`.
2. **Equivalence of SI-SDP formulations**: equivalence between positive semidefiniteness
   `X.toMatrix.PosSemidef`, universal quadratic-form nonnegativity on `ℝⁿ`, and unit-ball
   quadratic-form nonnegativity on `unitBall n`, as well as column-inner-product representation
   of the Frobenius pairing `inner ℝ A X`.
3. **Admissible set, strict feasibility, and sampled relaxations**: `admissibleSet`,
   `IsStrictlyFeasible` (proved equivalent to nonempty topological interior of `admissibleSet` on
   compact index sets `𝒜`), `SemiInfiniteParam`, `sampledConstraintSet`, `relaxedFeasibleSet`,
   and extended-real / real relaxed optimal value functions `relaxedValue` and `relaxedValueReal`.

## Main declarations

- `Papers.«arxiv-2408.15193».nBar`, `Papers.«arxiv-2408.15193».finrank_symmFrobenius_eq_nBar`,
  `Papers.«arxiv-2408.15193».unitBall`.
- `Papers.«arxiv-2408.15193».admissibleSet`, `Papers.«arxiv-2408.15193».IsStrictlyFeasible`,
  `Papers.«arxiv-2408.15193».isStrictlyFeasible_iff_nonempty_interior`.
- `Papers.«arxiv-2408.15193».posSemidef_iff_forall_unitBall`,
  `Papers.«arxiv-2408.15193».inner_eq_sum_col_dotProduct`,
  `Papers.«arxiv-2408.15193».mem_admissibleSet_iff_colSum`.
- `Papers.«arxiv-2408.15193».SemiInfiniteParam`, `Papers.«arxiv-2408.15193».paramConstraintSet`,
  `Papers.«arxiv-2408.15193».sampledConstraintSet`,
  `Papers.«arxiv-2408.15193».relaxedFeasibleSet`, `Papers.«arxiv-2408.15193».sisdpOptVal`,
  `Papers.«arxiv-2408.15193».relaxedValue`, `Papers.«arxiv-2408.15193».relaxedValueReal`,
  `Papers.«arxiv-2408.15193».SlaterTupleAssumption`.

## Source correspondence

- `Problem_Setup.tex`, Section 2 (`\label{sec:prob_form}`): equations
  `\eqref{eq:mtns:CSIP_original}`, `\eqref{eq:CSIP_aux}`, `\eqref{eq:CSIP_mod1}`,
  `\eqref{eq:main SD-SIP}`, `\eqref{eq:si-sdp feas}`, `\eqref{eq:minimization problem}`, and
  Assumption `\ref{assum:slater's}`.

## Formalization notes

- In `\eqref{eq:si-sdp feas}`, the summand writes `(X_i^j)` with a stray superscript `j` and
  ranges over `d_1, ..., d_{\overline{N}} \in \overline{\mathsf{C}}` instead of indexing
  `j = 1, ..., \overline{N}`; formalized cleanly with the decision variable `X` and
  `j : Fin (nBar n)`.
- Objective infima `sisdpOptVal` and `relaxedValue` are defined in `EReal` so `-∞` values
  (explicitly permitted in Section 2) are represented without totalized `Real.sInf` truncation.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open Set
open scoped Matrix RealInnerProductSpace

/-! ### Decision Space Dimension and Unit Ball -/

/-- Dimension `n * (n + 1) / 2` of the space of `n × n` real symmetric matrices. -/
def nBar (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Definitional formula for `nBar`. -/
lemma nBar_def (n : ℕ) : nBar n = n * (n + 1) / 2 := rfl

@[simp] lemma nBar_zero : nBar 0 = 0 := rfl

/-- For every `n : ℕ`, `n ≤ nBar n`. -/
theorem le_nBar (n : ℕ) : n ≤ nBar n := by
  rw [nBar_def, Nat.le_div_iff_mul_le zero_lt_two]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · exact Nat.mul_le_mul_left n (by omega)

/-- Linear equivalence between `Matrix.SymmFrobenius (Fin n)` and
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmFrobeniusEquivSelfAdjoint (n : ℕ) :
    Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X := X.toSubmodule
  invFun X := ⟨X⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma symmFrobeniusEquivSelfAdjoint_apply {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin n)) :
    symmFrobeniusEquivSelfAdjoint n X = X.toSubmodule := rfl

@[simp] lemma symmFrobeniusEquivSelfAdjoint_symm_apply {n : ℕ}
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (symmFrobeniusEquivSelfAdjoint n).symm X = ⟨X⟩ := rfl

/-- The real vector space dimension of `Matrix.SymmFrobenius (Fin n)` is `nBar n`. -/
theorem finrank_symmFrobenius_eq_nBar (n : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin n)) = nBar n := by
  have e : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ]
      EuclideanSpace ℝ (TauCeti.upperTriangle n) :=
    (symmFrobeniusEquivSelfAdjoint n).trans Matrix.svecEquiv.toLinearEquiv
  rw [e.finrank_eq, finrank_euclideanSpace, TauCeti.card_upperTriangle, nBar_def]

/-- Euclidean closed unit ball `K = B_2^n[0, 1]` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

/-- Definitional formula for `unitBall`. -/
lemma unitBall_def (n : ℕ) :
    unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := rfl

@[simp, grind =] lemma mem_unitBall_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ unitBall n ↔ ‖v‖ ≤ 1 := by
  rw [unitBall_def, Metric.mem_closedBall, dist_zero_right]

/-- The origin lies in `unitBall n`. -/
lemma zero_mem_unitBall (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitBall n := by
  simp

/-- `unitBall n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_unitBall (n : ℕ) : IsCompact (unitBall n) :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- `unitBall n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_unitBall (n : ℕ) : Convex ℝ (unitBall n) :=
  convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Admissible Set, Strict Feasibility, and Formulation Equivalences -/

section Formulation

variable {n : ℕ}

/-- Admissible set `ℱ = {X ∈ Sym(n; ℝ) | X ⪰ 0, ∀ A ∈ 𝒜, ⟪A, X⟫ ≤ b}` of
`\eqref{eq:mtns:CSIP_original}`. -/
def admissibleSet (n : ℕ) (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | X.toMatrix.PosSemidef ∧ ∀ A ∈ 𝒜, inner ℝ A X ≤ b}

/-- Definitional characterization of `admissibleSet`. -/
lemma admissibleSet_def (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    admissibleSet n 𝒜 b = {X | X.toMatrix.PosSemidef ∧ ∀ A ∈ 𝒜, inner ℝ A X ≤ b} := rfl

@[simp, grind =] lemma mem_admissibleSet_iff (𝒜 : Set (Matrix.SymmFrobenius (Fin n)))
    (b : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    X ∈ admissibleSet n 𝒜 b ↔ X.toMatrix.PosSemidef ∧ ∀ A ∈ 𝒜, inner ℝ A X ≤ b := .rfl

/-- `admissibleSet n 𝒜 b` is convex. -/
theorem convex_admissibleSet (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    Convex ℝ (admissibleSet n 𝒜 b) := by
  intro X hX Y hY u v hu hv huv
  refine ⟨?_, fun A hA ↦ ?_⟩
  · change ((u • X + v • Y).toMatrix).PosSemidef
    rw [map_add, map_smul, map_smul]
    exact (hX.1.smul hu).add (hY.1.smul hv)
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc u * inner ℝ A X + v * inner ℝ A Y
      _ ≤ u * b + v * b :=
          add_le_add (mul_le_mul_of_nonneg_left (hX.2 A hA) hu)
            (mul_le_mul_of_nonneg_left (hY.2 A hA) hv)
      _ = (u + v) * b := by ring
      _ = b := by rw [huv, one_mul]

/-- `admissibleSet n 𝒜 b` is closed. -/
theorem isClosed_admissibleSet (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    IsClosed (admissibleSet n 𝒜 b) := by
  have h1 : IsClosed {X : Matrix.SymmFrobenius (Fin n) | X.toMatrix.PosSemidef} :=
    (ProperCone.psdCone (Fin n)).isClosed
  have h2 : IsClosed {X : Matrix.SymmFrobenius (Fin n) | ∀ A ∈ 𝒜, inner ℝ A X ≤ b} := by
    have heq : {X : Matrix.SymmFrobenius (Fin n) | ∀ A ∈ 𝒜, inner ℝ A X ≤ b} =
        ⋂ A ∈ 𝒜, {X : Matrix.SymmFrobenius (Fin n) | inner ℝ A X ≤ b} := by
      ext X; simp
    rw [heq]
    refine isClosed_biInter fun A _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  exact h1.inter h2

/-- Strict feasibility (Slater interior condition) for `\eqref{eq:mtns:CSIP_original}`: existence
of `Xbar ≻ 0` such that `⟪A, Xbar⟫ < b` for all `A ∈ 𝒜`. -/
def IsStrictlyFeasible (n : ℕ) (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) : Prop :=
  ∃ Xbar : Matrix.SymmFrobenius (Fin n), Xbar.toMatrix.PosDef ∧ ∀ A ∈ 𝒜, inner ℝ A Xbar < b

/-- Definitional formula for `IsStrictlyFeasible`. -/
lemma isStrictlyFeasible_def (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    IsStrictlyFeasible n 𝒜 b ↔
      ∃ Xbar : Matrix.SymmFrobenius (Fin n), Xbar.toMatrix.PosDef ∧ ∀ A ∈ 𝒜, inner ℝ A Xbar < b :=
  .rfl

/-- Any strictly feasible point belongs to `admissibleSet n 𝒜 b`. -/
theorem IsStrictlyFeasible.admissibleSet_nonempty
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} {b : ℝ}
    (h : IsStrictlyFeasible n 𝒜 b) : (admissibleSet n 𝒜 b).Nonempty :=
  let ⟨Xbar, hPD, hlt⟩ := h
  ⟨Xbar, hPD.posSemidef, fun A hA ↦ (hlt A hA).le⟩

/-- When `𝒜` is compact, strict feasibility implies `admissibleSet n 𝒜 b` has nonempty
topological interior. -/
theorem IsStrictlyFeasible.nonempty_interior
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) {b : ℝ}
    (h : IsStrictlyFeasible n 𝒜 b) : (interior (admissibleSet n 𝒜 b)).Nonempty := by
  have hS_eq : admissibleSet n 𝒜 b =
      (ProperCone.psdCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) ∩
        {X | ∀ A ∈ 𝒜, inner ℝ A X ≤ b} := rfl
  rw [hS_eq, interior_inter]
  obtain ⟨Xbar, hPD, hlt⟩ := h
  refine ⟨Xbar, ProperCone.mem_interior_psdCone_iff.mpr hPD, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜ne
  · have huniv : {X : Matrix.SymmFrobenius (Fin n) | ∀ A ∈ (∅ : Set _), inner ℝ A X ≤ b} =
        Set.univ := by ext; simp
    rw [huniv]
    exact Filter.univ_mem
  · have hcont : ContinuousOn (fun A : Matrix.SymmFrobenius (Fin n) ↦ inner ℝ A Xbar) 𝒜 :=
      (continuous_id.inner continuous_const).continuousOn
    obtain ⟨A₀, hA₀, hmax⟩ := h𝒜.exists_isMaxOn h𝒜ne hcont
    set δ : ℝ := b - inner ℝ A₀ Xbar
    have hδ : 0 < δ := sub_pos.mpr (hlt A₀ hA₀)
    obtain ⟨A₁, _, hmaxN⟩ := h𝒜.exists_isMaxOn h𝒜ne continuous_norm.continuousOn
    set M : ℝ := ‖A₁‖ + 1
    have hM : 0 < M := by positivity
    refine Metric.mem_nhds_iff.mpr ⟨δ / M, div_pos hδ hM, fun X hX A hA ↦ ?_⟩
    have hdist : ‖X - Xbar‖ < δ / M := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hX
    have hle1 : inner ℝ A Xbar ≤ inner ℝ A₀ Xbar := hmax hA
    have hle2 : inner ℝ A (X - Xbar) ≤ ‖A‖ * ‖X - Xbar‖ := real_inner_le_norm A (X - Xbar)
    have hle3 : ‖A‖ * ‖X - Xbar‖ ≤ M * (δ / M) :=
      mul_le_mul ((hmaxN hA).trans (by linarith)) hdist.le (norm_nonneg _) hM.le
    have hcancel : M * (δ / M) = δ := mul_div_cancel₀ δ hM.ne'
    have hsplit : inner ℝ A X = inner ℝ A Xbar + inner ℝ A (X - Xbar) := by
      rw [← inner_add_right, add_sub_cancel]
    linarith

/-- When `𝒜` is compact (and `0 ∈ 𝒜 → 0 < b`), `IsStrictlyFeasible n 𝒜 b` holds if and only if
`admissibleSet n 𝒜 b` has nonempty topological interior. -/
theorem isStrictlyFeasible_iff_nonempty_interior
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) (b : ℝ)
    (h0 : (0 : Matrix.SymmFrobenius (Fin n)) ∈ 𝒜 → 0 < b) :
    IsStrictlyFeasible n 𝒜 b ↔ (interior (admissibleSet n 𝒜 b)).Nonempty := by
  refine ⟨fun h ↦ h.nonempty_interior h𝒜, fun hInt ↦ ?_⟩
  have hS_eq : admissibleSet n 𝒜 b =
      (ProperCone.psdCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) ∩
        {X | ∀ A ∈ 𝒜, inner ℝ A X ≤ b} := rfl
  rw [hS_eq, interior_inter] at hInt
  obtain ⟨Xbar, hIntPSD, hIntLin⟩ := hInt
  refine ⟨Xbar, ProperCone.mem_interior_psdCone_iff.mp hIntPSD, fun A hA ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hIntLin)
  by_cases hA0 : A = 0
  · subst hA0
    simpa only [inner_zero_left] using h0 hA
  · have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    set ε : ℝ := r / (2 * ‖A‖)
    have hε : 0 < ε := div_pos hr (by positivity)
    have hmemBall : Xbar + ε • A ∈ Metric.ball Xbar r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.le]
      have hcalc : (r / (2 * ‖A‖)) * ‖A‖ = r / 2 := by field_simp
      rw [hcalc]
      linarith
    have hle := hball hmemBall A hA
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < ε * ‖A‖ ^ 2 := by positivity
    linarith

/-- Equivalence between `IsStrictlyFeasible n 𝒜 b` and the non-strict PSD version
`∃ Xbar, Xbar.toMatrix.PosSemidef ∧ ∀ A ∈ 𝒜, ⟪A, Xbar⟫ < b` when `𝒜` is compact and
nonempty (used in the Footnote of Section 2). -/
theorem isStrictlyFeasible_of_posSemidef_strict
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) (h𝒜ne : 𝒜.Nonempty)
    {b : ℝ} (h : ∃ Xbar : Matrix.SymmFrobenius (Fin n),
      Xbar.toMatrix.PosSemidef ∧ ∀ A ∈ 𝒜, inner ℝ A Xbar < b) :
    IsStrictlyFeasible n 𝒜 b := by
  obtain ⟨Xbar, hPSD, hlt⟩ := h
  let I : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  have hIPD : I.toMatrix.PosDef := by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact Matrix.PosDef.one
  have hcont : ContinuousOn (fun A : Matrix.SymmFrobenius (Fin n) ↦ inner ℝ A Xbar) 𝒜 :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨A₀, hA₀, hmax⟩ := h𝒜.exists_isMaxOn h𝒜ne hcont
  set δ : ℝ := b - inner ℝ A₀ Xbar
  have hδ : 0 < δ := sub_pos.mpr (hlt A₀ hA₀)
  obtain ⟨A₁, _, hmaxN⟩ := h𝒜.exists_isMaxOn h𝒜ne continuous_norm.continuousOn
  set M : ℝ := (‖A₁‖ + 1) * (‖I‖ + 1)
  have hM : 0 < M := by positivity
  set ε : ℝ := δ / (2 * M)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨Xbar + ε • I, ?_, fun A hA ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Xbar + ε • I).isHermitian_toMatrix fun x hx ↦ ?_
    rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ star x ⬝ᵥ Xbar.toMatrix *ᵥ x := hPSD.dotProduct_mulVec_nonneg x
    have h2 : 0 < star x ⬝ᵥ I.toMatrix *ᵥ x := hIPD.dotProduct_mulVec_pos hx
    nlinarith
  · rw [inner_add_right, inner_smul_right]
    have h1 : inner ℝ A Xbar ≤ inner ℝ A₀ Xbar := hmax hA
    have h2 : inner ℝ A I ≤ ‖A‖ * ‖I‖ := real_inner_le_norm A I
    have h3 : ‖A‖ * ‖I‖ ≤ M :=
      mul_le_mul ((hmaxN hA).trans (by linarith)) (by linarith) (norm_nonneg _) (by positivity)
    have h4 : ε * inner ℝ A I ≤ ε * M := mul_le_mul_of_nonneg_left (h2.trans h3) hε.le
    have h5 : ε * M = δ / 2 := by dsimp [ε]; field_simp
    linarith

/-- Positive semidefiniteness of `X.toMatrix` is equivalent to nonnegativity of the quadratic
form `v ⬝ᵥ (X.toMatrix *ᵥ v)` on all `v : EuclideanSpace ℝ (Fin n)` (`\eqref{eq:CSIP_aux}`). -/
theorem posSemidef_iff_forall_dotProduct (X : Matrix.SymmFrobenius (Fin n)) :
    X.toMatrix.PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right X.isHermitian_toMatrix]
  refine ⟨fun h v ↦ by simpa only [star_trivial] using h v.ofLp, fun h x ↦ ?_⟩
  simpa only [star_trivial, WithLp.ofLp_toLp] using h (WithLp.toLp 2 x)

/-- Positive semidefiniteness of `X.toMatrix` is equivalent to nonnegativity of the quadratic
form `v ⬝ᵥ (X.toMatrix *ᵥ v)` on the Euclidean closed unit ball `unitBall n`
(`\eqref{eq:CSIP_mod1}`). -/
theorem posSemidef_iff_forall_unitBall (X : Matrix.SymmFrobenius (Fin n)) :
    X.toMatrix.PosSemidef ↔
      ∀ v ∈ unitBall n, 0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
  rw [posSemidef_iff_forall_dotProduct]
  refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu : u ∈ unitBall n := by
      rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
        inv_mul_cancel₀ hnv.ne']
    have hquad : 0 ≤ u.ofLp ⬝ᵥ (X.toMatrix *ᵥ u.ofLp) := h u hu
    have hscale : u.ofLp ⬝ᵥ (X.toMatrix *ᵥ u.ofLp) =
        (‖v‖⁻¹ ^ 2) * (v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp)) := by
      simp only [u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [hscale] at hquad
    exact nonneg_of_mul_nonneg_right hquad (by positivity)

/-- Frobenius inner product `inner ℝ A X` equals the sum of column dot products
`∑ i, col A i ⬝ᵥ col X i` (`\eqref{eq:main SD-SIP}`). -/
theorem inner_eq_sum_col_dotProduct (A X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ A X =
      ∑ i : Fin n, (fun j ↦ A.toMatrix j i) ⬝ᵥ (fun j ↦ X.toMatrix j i) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [dotProduct]
  rw [Finset.sum_comm]

/-- Membership in `admissibleSet n 𝒜 b` expressed via unit-ball quadratic forms
(`\eqref{eq:CSIP_mod1}`). -/
theorem mem_admissibleSet_iff_ball (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) :
    X ∈ admissibleSet n 𝒜 b ↔
      (∀ v ∈ unitBall n, 0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp)) ∧
        ∀ A ∈ 𝒜, inner ℝ A X ≤ b := by
  rw [mem_admissibleSet_iff, posSemidef_iff_forall_unitBall]

/-- Membership in `admissibleSet n 𝒜 b` expressed via column dot products
(`\eqref{eq:main SD-SIP}`). -/
theorem mem_admissibleSet_iff_colSum (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) :
    X ∈ admissibleSet n 𝒜 b ↔
      (∀ v ∈ unitBall n, 0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp)) ∧
        ∀ A ∈ 𝒜, ∑ i : Fin n, (fun j ↦ A.toMatrix j i) ⬝ᵥ (fun j ↦ X.toMatrix j i) ≤ b := by
  rw [mem_admissibleSet_iff_ball]
  refine and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  rw [inner_eq_sum_col_dotProduct]

end Formulation

/-! ### Semi-Infinite Parameter Space, Relaxed Feasibility, and Value Functions -/

section RelaxedProblem

variable {n : ℕ}

/-- Augmented semi-infinite parameter `d = (A, v) ∈ Sym(n; ℝ) × ℝⁿ`. -/
abbrev SemiInfiniteParam (n : ℕ) : Type :=
  Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Single-sample semi-infinite parameter set `𝒜 × K`. -/
noncomputable def paramConstraintSet (n : ℕ) (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) :
    Set (SemiInfiniteParam n) :=
  𝒜 ×ˢ unitBall n

/-- Definitional formula for `paramConstraintSet`. -/
lemma paramConstraintSet_def (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) :
    paramConstraintSet n 𝒜 = 𝒜 ×ˢ unitBall n := rfl

@[simp, grind =] lemma mem_paramConstraintSet_iff (𝒜 : Set (Matrix.SymmFrobenius (Fin n)))
    (d : SemiInfiniteParam n) :
    d ∈ paramConstraintSet n 𝒜 ↔ d.1 ∈ 𝒜 ∧ d.2 ∈ unitBall n := .rfl

/-- `nBar n`-tuple sampled constraint index set `Cbar = (𝒜 × K)^{nBar n}`. -/
noncomputable def sampledConstraintSet (n : ℕ) (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) :
    Set (Fin (nBar n) → SemiInfiniteParam n) :=
  Set.pi Set.univ fun _ ↦ paramConstraintSet n 𝒜

/-- Definitional formula for `sampledConstraintSet`. -/
lemma sampledConstraintSet_def (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) :
    sampledConstraintSet n 𝒜 = Set.pi Set.univ fun _ ↦ paramConstraintSet n 𝒜 := rfl

@[simp, grind =] lemma mem_sampledConstraintSet_iff (𝒜 : Set (Matrix.SymmFrobenius (Fin n)))
    (dbar : Fin (nBar n) → SemiInfiniteParam n) :
    dbar ∈ sampledConstraintSet n 𝒜 ↔ ∀ j : Fin (nBar n), dbar j ∈ paramConstraintSet n 𝒜 := by
  simp [sampledConstraintSet_def]

/-- `sampledConstraintSet n 𝒜` is compact whenever `𝒜` is compact. -/
theorem isCompact_sampledConstraintSet {𝒜 : Set (Matrix.SymmFrobenius (Fin n))}
    (h𝒜 : IsCompact 𝒜) : IsCompact (sampledConstraintSet n 𝒜) :=
  isCompact_univ_pi fun _ ↦ h𝒜.prod (isCompact_unitBall n)

/-- `sampledConstraintSet n 𝒜` is convex whenever `𝒜` is convex. -/
theorem convex_sampledConstraintSet {𝒜 : Set (Matrix.SymmFrobenius (Fin n))}
    (h𝒜 : Convex ℝ 𝒜) : Convex ℝ (sampledConstraintSet n 𝒜) :=
  convex_pi fun _ _ ↦ h𝒜.prod (convex_unitBall n)

/-- `sampledConstraintSet n 𝒜` is nonempty whenever `𝒜` is nonempty. -/
theorem sampledConstraintSet_nonempty {𝒜 : Set (Matrix.SymmFrobenius (Fin n))}
    (h𝒜 : 𝒜.Nonempty) : (sampledConstraintSet n 𝒜).Nonempty :=
  let ⟨A₀, hA₀⟩ := h𝒜
  ⟨fun _ ↦ (A₀, 0), fun _ _ ↦ ⟨hA₀, zero_mem_unitBall n⟩⟩

/-- Finite-sample relaxed feasibility set `ℱ_r(dbar)` of `\eqref{eq:si-sdp feas}`. -/
def relaxedFeasibleSet (n : ℕ) (b : ℝ) (dbar : Fin (nBar n) → SemiInfiniteParam n) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∀ j : Fin (nBar n),
    inner ℝ (dbar j).1 X ≤ b ∧ 0 ≤ (dbar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbar j).2.ofLp)}

/-- Definitional formula for `relaxedFeasibleSet`. -/
lemma relaxedFeasibleSet_def (b : ℝ) (dbar : Fin (nBar n) → SemiInfiniteParam n) :
    relaxedFeasibleSet n b dbar =
      {X | ∀ j : Fin (nBar n),
        inner ℝ (dbar j).1 X ≤ b ∧ 0 ≤ (dbar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbar j).2.ofLp)} :=
  rfl

@[simp, grind =] lemma mem_relaxedFeasibleSet_iff (b : ℝ)
    (dbar : Fin (nBar n) → SemiInfiniteParam n) (X : Matrix.SymmFrobenius (Fin n)) :
    X ∈ relaxedFeasibleSet n b dbar ↔
      ∀ j : Fin (nBar n),
        inner ℝ (dbar j).1 X ≤ b ∧ 0 ≤ (dbar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbar j).2.ofLp) :=
  .rfl

/-- Every admissible point is feasible for every `nBar n`-sample relaxation `dbar ∈ Cbar`. -/
theorem admissibleSet_subset_relaxedFeasibleSet
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} {b : ℝ}
    {dbar : Fin (nBar n) → SemiInfiniteParam n} (hd : dbar ∈ sampledConstraintSet n 𝒜) :
    admissibleSet n 𝒜 b ⊆ relaxedFeasibleSet n b dbar := by
  intro X hX
  rw [mem_relaxedFeasibleSet_iff]
  intro j
  rw [mem_sampledConstraintSet_iff] at hd
  rw [mem_admissibleSet_iff_ball] at hX
  exact ⟨hX.2 (dbar j).1 (hd j).1, hX.1 (dbar j).2 (hd j).2⟩

/-- Extended-real optimal value `y* = \bar{y}*` of `\eqref{eq:mtns:CSIP_original}` /
`\eqref{eq:main SD-SIP}`. -/
noncomputable def sisdpOptVal (n : ℕ) (C : Matrix.SymmFrobenius (Fin n))
    (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) : EReal :=
  sInf ((fun X ↦ (inner ℝ C X : EReal)) '' admissibleSet n 𝒜 b)

/-- Definitional formula for `sisdpOptVal`. -/
lemma sisdpOptVal_def (C : Matrix.SymmFrobenius (Fin n))
    (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    sisdpOptVal n C 𝒜 b = sInf ((fun X ↦ (inner ℝ C X : EReal)) '' admissibleSet n 𝒜 b) :=
  rfl

/-- Extended-real relaxed optimal value function `𝒢(dbar)` of `\eqref{eq:minimization problem}`. -/
noncomputable def relaxedValue (n : ℕ) (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (dbar : Fin (nBar n) → SemiInfiniteParam n) : EReal :=
  sInf ((fun X ↦ (inner ℝ C X : EReal)) '' relaxedFeasibleSet n b dbar)

/-- Definitional formula for `relaxedValue`. -/
lemma relaxedValue_def (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (dbar : Fin (nBar n) → SemiInfiniteParam n) :
    relaxedValue n C b dbar =
      sInf ((fun X ↦ (inner ℝ C X : EReal)) '' relaxedFeasibleSet n b dbar) :=
  rfl

/-- Real-valued relaxed optimal value function on bounded-below nonempty relaxations. -/
noncomputable def relaxedValueReal (n : ℕ) (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (dbar : Fin (nBar n) → SemiInfiniteParam n) : ℝ :=
  sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbar)

/-- Definitional formula for `relaxedValueReal`. -/
lemma relaxedValueReal_def (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (dbar : Fin (nBar n) → SemiInfiniteParam n) :
    relaxedValueReal n C b dbar =
      sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbar) :=
  rfl

/-- When the relaxed feasible set is nonempty and the objective is bounded below on it,
`relaxedValue` coerces from `relaxedValueReal`. -/
theorem relaxedValue_eq_coe_relaxedValueReal {C : Matrix.SymmFrobenius (Fin n)} {b : ℝ}
    {dbar : Fin (nBar n) → SemiInfiniteParam n}
    (hne : (relaxedFeasibleSet n b dbar).Nonempty)
    (hbdd : BddBelow ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbar)) :
    relaxedValue n C b dbar = (relaxedValueReal n C b dbar : EReal) := by
  rw [relaxedValue_def, relaxedValueReal_def]
  set S : Set ℝ := (fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbar
  have hSne : S.Nonempty := hne.image _
  have himg : (fun X ↦ (inner ℝ C X : EReal)) '' relaxedFeasibleSet n b dbar =
      ((↑) : ℝ → EReal) '' S := by
    ext z; simp [S]
  rw [himg]
  set x : EReal := sInf (((↑) : ℝ → EReal) '' S)
  obtain ⟨r₀, hr₀⟩ := id hSne
  obtain ⟨m, hm⟩ := id hbdd
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) (sInf_le ⟨r₀, hr₀, rfl⟩)
  have hx_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m)
    (le_sInf fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ EReal.coe_le_coe_iff.mpr (hm hr))
  have hcoe : x = (x.toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  rw [hcoe, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne fun r hr ↦ ?_
    rw [← EReal.coe_le_coe_iff, ← hcoe]
    exact sInf_le ⟨r, hr, rfl⟩
  · rw [← EReal.coe_le_coe_iff, ← hcoe]
    exact le_sInf fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hr)

/-- Weak duality: for every `dbar ∈ sampledConstraintSet n 𝒜`, `relaxedValue n C b dbar ≤
sisdpOptVal n C 𝒜 b`. -/
theorem relaxedValue_le_sisdpOptVal {C : Matrix.SymmFrobenius (Fin n)}
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} {b : ℝ}
    {dbar : Fin (nBar n) → SemiInfiniteParam n} (hd : dbar ∈ sampledConstraintSet n 𝒜) :
    relaxedValue n C b dbar ≤ sisdpOptVal n C 𝒜 b := by
  rw [relaxedValue_def, sisdpOptVal_def]
  exact sInf_le_sInf (Set.image_mono (admissibleSet_subset_relaxedFeasibleSet hd))

/-- Assumption 1 (`\ref{assum:slater's}`): existence of an `nBar n`-tuple `dbar ∈ Cbar` for which
the relaxed feasible set `ℱ_r(dbar)` is nonempty. -/
def SlaterTupleAssumption (n : ℕ) (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) : Prop :=
  ∃ dbar ∈ sampledConstraintSet n 𝒜, (relaxedFeasibleSet n b dbar).Nonempty

/-- Definitional formula for `SlaterTupleAssumption`. -/
lemma slaterTupleAssumption_def (𝒜 : Set (Matrix.SymmFrobenius (Fin n))) (b : ℝ) :
    SlaterTupleAssumption n 𝒜 b ↔
      ∃ dbar ∈ sampledConstraintSet n 𝒜, (relaxedFeasibleSet n b dbar).Nonempty :=
  .rfl

/-- Nonemptiness of `𝒜` and `admissibleSet n 𝒜 b` automatically implies `SlaterTupleAssumption`. -/
theorem slaterTupleAssumption_of_admissible_nonempty
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} {b : ℝ}
    (h𝒜 : 𝒜.Nonempty) (hF : (admissibleSet n 𝒜 b).Nonempty) :
    SlaterTupleAssumption n 𝒜 b := by
  obtain ⟨dbar, hd⟩ := sampledConstraintSet_nonempty h𝒜
  exact ⟨dbar, hd, hF.mono (admissibleSet_subset_relaxedFeasibleSet hd)⟩

end RelaxedProblem

end Papers.arxiv_2408_15193
