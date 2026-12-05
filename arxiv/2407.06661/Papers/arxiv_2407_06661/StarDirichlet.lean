module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.Defs

/-!
# Dirichlet Star-Graph Networks: Two-Phase Well-Posedness and Resonance

This module formalizes the variational framework, explicit involutive $T$-coercivity operators
$T_1, T_2$, two-phase well-posedness (Theorem 2.1 and Corollary 2.2), plasmonic resonance sharpness
at $k^- = -D / (N - D)$, strong $H^2$ Kirchhoff integration by parts, and affine edge-rescaling
identities from Section 2.1 of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`).

## Main declarations

* Variational bilinear forms and weak solutions on `Papers.arxiv_2407_06661.StarH10`:
  `Papers.arxiv_2407_06661.starDirichletForm`,
  `Papers.arxiv_2407_06661.starDirichletFormConst`,
  `Papers.arxiv_2407_06661.starDirichletForm_const_eq`,
  `Papers.arxiv_2407_06661.IsStarDirichletWeakSolution`,
  `Papers.arxiv_2407_06661.IsStarDirichletConstWeakSolution`, and
  `Papers.arxiv_2407_06661.starDirichletFormConst_eq_sum_neg_secondDeriv`.
* Explicit involutive $T$-coercivity isomorphisms on equilateral star networks:
  `Papers.arxiv_2407_06661.starPosEdges_nonempty`,
  `Papers.arxiv_2407_06661.starNegEdges_nonempty`,
  `Papers.arxiv_2407_06661.starT1Equiv`, `Papers.arxiv_2407_06661.starT1Equiv_trans_self`,
  `Papers.arxiv_2407_06661.starT2Equiv`, and `Papers.arxiv_2407_06661.starT2Equiv_trans_self`.
* Equilateral and general two-phase $T$-coercivity, well-posedness, and resonance sharpness:
  `Papers.arxiv_2407_06661.isTCoercive_starDirichletFormConst_equilateral`,
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_const_equilateral`,
  `Papers.arxiv_2407_06661.starResonantState`,
  `Papers.arxiv_2407_06661.exists_ne_zero_starDirichletConst_of_resonant`,
  `Papers.arxiv_2407_06661.edgeRescaleConductivity`,
  `Papers.arxiv_2407_06661.isTCoercive_starDirichletFormConst_twoPhase`, and
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_twoPhase`.

## Source correspondence

* Section 2 (`\ref{star_2materials_costant}`, `\ref{mainxSNK}`): variational formulation on
  $H^1_0(\mathscr{S}) \times H^1_0(\mathscr{S})$ (`starDirichletForm`, `starDirichletFormConst`,
  `IsStarDirichletWeakSolution`).
* Section 2.1, Theorem 2.1 and `\eqref{interdit}`: equilateral two-phase
  $T$-coercivity via $T_1, T_2$, unique solvability for $|k^-| \neq D / (N - D)$, and nontrivial
  resonant kernel at $k^- = -D / (N - D)$.
* Section 2.1, Corollary 2.2: two-phase star networks with distinct
  positive and negative edge lengths $L^+, L^-$ and conductivities $k^+ > 0 > k^-$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Variational bilinear forms and weak solutions on `StarH10` -/

private theorem memLp_top_projIcc {L : ℝ} (hL : 0 ≤ L) (κ : C(Icc 0 L, ℝ)) :
    MemLp (fun x ↦ κ (projIcc 0 L hL x)) ∞ (volume.restrict (Ioo 0 L)) :=
  memLp_top_of_bound (κ.continuous.comp continuous_projIcc).aestronglyMeasurable ‖κ‖
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm κ (projIcc 0 L hL x))

private def edgeMulL2 {L : ℝ} (hL : 0 ≤ L) (κ : C(Icc 0 L, ℝ)) : EdgeL2 L →L[ℝ] EdgeL2 L :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (Ioo 0 L)) ∞ 2 2
    ((memLp_top_projIcc hL κ).toLp _)

private theorem edgeMulL2_ae {L : ℝ} (hL : 0 ≤ L) (κ : C(Icc 0 L, ℝ)) (f : EdgeL2 L) :
    edgeMulL2 hL κ f =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ κ (projIcc 0 L hL x) * f x := by
  rw [edgeMulL2, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((memLp_top_projIcc hL κ).toLp _) f, (memLp_top_projIcc hL κ).coeFn_toLp] with x hx hκ
  simpa [hκ] using hx

private theorem inner_edgeMulL2_eq_setIntegral {L : ℝ} (hL : 0 ≤ L) (κ : C(Icc 0 L, ℝ))
    (f g : EdgeL2 L) :
    ⟪edgeMulL2 hL κ f, g⟫_ℝ = ∫ x in Ioo 0 L, κ (projIcc 0 L hL x) * f x * g x := by
  rw [inner_edgeL2_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [edgeMulL2_ae hL κ f] with x hx; rw [hx]

private def starH10DerivProj {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    StarH10 L hL →L[ℝ] EdgeL2 (L j) :=
  (edgeDerivL2 (L j)).comp ((starH1HatProj L j).comp (starH10Submodule L hL).subtypeL)

private theorem starH10DerivProj_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (j : Fin N) (ψ : StarH10 L hL) :
    starH10DerivProj L hL j ψ = edgeDerivL2 (L j) (ψ.val j) := by simp [starH10DerivProj]

/-- Continuous bilinear form on `StarH10 L hL` associated with variable continuous edge
conductivities `k : ∀ j, C(Icc 0 (L j), ℝ)`, sending `(ψ, φ)` to
`∑ j, ∫ x in Ioo 0 (L j), k j (projIcc 0 (L j) (hL j).le x) * ψ_j'(x) * φ_j'(x)`. -/
def starDirichletForm {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) : StarH10 L hL →L[ℝ] StarH10 L hL →L[ℝ] ℝ :=
  ∑ j : Fin N, ((((innerSL ℝ).comp ((edgeMulL2 (hL j).le (k j)).comp
    (starH10DerivProj L hL j))).flip.comp (starH10DerivProj L hL j)).flip)

@[simp]
theorem starDirichletForm_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) (ψ φ : StarH10 L hL) :
    starDirichletForm L hL k ψ φ = ∑ j : Fin N, ∫ x in Ioo 0 (L j),
      k j (projIcc 0 (L j) (hL j).le x) *
        edgeDerivL2 (L j) (ψ.val j) x * edgeDerivL2 (L j) (φ.val j) x := by
  simp only [starDirichletForm, sum_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, starH10DerivProj_apply,
    inner_edgeMulL2_eq_setIntegral]

theorem starDirichletForm_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) (ψ φ : StarH10 L hL) :
    starDirichletForm L hL k ψ φ = ∑ j : Fin N, ∫ x in Ioo 0 (L j),
      k j (projIcc 0 (L j) (hL j).le x) *
        edgeDerivL2 (L j) (ψ.val j) x * edgeDerivL2 (L j) (φ.val j) x :=
  starDirichletForm_apply L hL k ψ φ

/-- Continuous bilinear form on `StarH10 L hL` for edgewise-constant conductivities
`k : Fin N → ℝ`, sending `(ψ, φ)` to `∑ j, k j * ⟪ψ_j', φ_j'⟫_{L²(0, L_j)}`. -/
def starDirichletFormConst {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) : StarH10 L hL →L[ℝ] StarH10 L hL →L[ℝ] ℝ :=
  ∑ j : Fin N, k j •
    ((((innerSL ℝ).comp (starH10DerivProj L hL j)).flip.comp (starH10DerivProj L hL j)).flip)

@[simp]
theorem starDirichletFormConst_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ φ : StarH10 L hL) :
    starDirichletFormConst L hL k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ := by
  simp only [starDirichletFormConst, sum_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    starH10DerivProj_apply, smul_eq_mul]

theorem starDirichletFormConst_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ φ : StarH10 L hL) :
    starDirichletFormConst L hL k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ :=
  starDirichletFormConst_apply L hL k ψ φ

/-- Specializing `starDirichletForm` to constant continuous maps recovers
`starDirichletFormConst`. -/
theorem starDirichletForm_const_eq {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (k : Fin N → ℝ) :
    starDirichletForm L hL (fun j ↦ ContinuousMap.const (Icc 0 (L j)) (k j)) =
      starDirichletFormConst L hL k := by
  ext ψ φ
  simp only [starDirichletForm_apply, starDirichletFormConst_apply, ContinuousMap.const_apply,
    inner_edgeL2_eq_setIntegral]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Weak-solution predicate on `StarH10 L hL` for variable continuous edge conductivities `k`
and source functional `f ∈ H⁻¹(𝒮)`. -/
def IsStarDirichletWeakSolution {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) (f : StarHMinus1 L hL) (ψ : StarH10 L hL) : Prop :=
  ∀ φ : StarH10 L hL, starDirichletForm L hL k ψ φ = f φ

theorem isStarDirichletWeakSolution_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) (f : StarHMinus1 L hL) (ψ : StarH10 L hL) :
    IsStarDirichletWeakSolution L hL k f ψ ↔
      ∀ φ : StarH10 L hL, starDirichletForm L hL k ψ φ = f φ := Iff.rfl

@[simp]
theorem isStarDirichletWeakSolution_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {k : ∀ j, C(Icc 0 (L j), ℝ)} {f : StarHMinus1 L hL} {ψ : StarH10 L hL} :
    IsStarDirichletWeakSolution L hL k f ψ ↔
      ∀ φ : StarH10 L hL, starDirichletForm L hL k ψ φ = f φ := Iff.rfl

/-- Weak-solution predicate on `StarH10 L hL` for edgewise-constant conductivities `k` and
source functional `f ∈ H⁻¹(𝒮)`. -/
def IsStarDirichletConstWeakSolution {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (f : StarHMinus1 L hL) (ψ : StarH10 L hL) : Prop :=
  ∀ φ : StarH10 L hL, starDirichletFormConst L hL k ψ φ = f φ

theorem isStarDirichletConstWeakSolution_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (f : StarHMinus1 L hL) (ψ : StarH10 L hL) :
    IsStarDirichletConstWeakSolution L hL k f ψ ↔
      ∀ φ : StarH10 L hL, starDirichletFormConst L hL k ψ φ = f φ := Iff.rfl

@[simp]
theorem isStarDirichletConstWeakSolution_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {k : Fin N → ℝ} {f : StarHMinus1 L hL} {ψ : StarH10 L hL} :
    IsStarDirichletConstWeakSolution L hL k f ψ ↔
      ∀ φ : StarH10 L hL, starDirichletFormConst L hL k ψ φ = f φ := Iff.rfl

/-- Equivalence between `IsStarDirichletWeakSolution` for constant continuous maps and
`IsStarDirichletConstWeakSolution`. -/
theorem isStarDirichletWeakSolution_const_iff {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (f : StarHMinus1 L hL) (ψ : StarH10 L hL) :
    IsStarDirichletWeakSolution L hL (fun j ↦ ContinuousMap.const (Icc 0 (L j)) (k j)) f ψ ↔
      IsStarDirichletConstWeakSolution L hL k f ψ := by
  simp only [isStarDirichletWeakSolution_def, isStarDirichletConstWeakSolution_def,
    starDirichletForm_const_eq]

/-- Integration by parts for a broken `H²` star-graph state `u : StarH2Hat L` satisfying the
`StarH10` boundary/continuity conditions and the central Kirchhoff flux condition
`∑ j, k j * u_j'(L_j) = 0`. -/
theorem starDirichletFormConst_eq_sum_neg_secondDeriv {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (u : StarH2Hat L)
    (hu : (WithLp.toLp 2 fun j : Fin N ↦ edgeH2ToH1 (L j) (u j)) ∈ starH10Submodule L hL)
    (hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (u j) = 0) (φ : StarH10 L hL) :
    starDirichletFormConst L hL k
        ⟨WithLp.toLp 2 fun j : Fin N ↦ edgeH2ToH1 (L j) (u j), hu⟩ φ =
      ∑ j : Fin N,
        -(k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨hφL, hφ0⟩ := mem_starH10Submodule_iff.mp φ.2
    let i₀ : Fin N := ⟨0, hN⟩
    have hibp : ∀ j : Fin N,
        k j * ⟪edgeDerivL2 (L j) (edgeH2ToH1 (L j) (u j)), edgeDerivL2 (L j) (φ.val j)⟫_ℝ =
          (k j * edgeH2DerivTraceL (hL j) (u j)) * edgeTraceL (hL i₀) (φ.val i₀) -
            k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ := fun j ↦ by
      have h := inner_edgeSecondDerivL2_eq (hL j) (u j) (φ.val j)
      rw [hφ0 j, mul_zero, sub_zero, hφL j i₀] at h
      linarith [congrArg (k j * ·) h]
    rw [starDirichletFormConst_apply]
    calc ∑ j : Fin N,
          k j * ⟪edgeDerivL2 (L j) (edgeH2ToH1 (L j) (u j)), edgeDerivL2 (L j) (φ.val j)⟫_ℝ
        = (∑ j : Fin N, (k j * edgeH2DerivTraceL (hL j) (u j)) * edgeTraceL (hL i₀) (φ.val i₀)) -
            ∑ j : Fin N,
              k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ hibp j
      _ = ∑ j : Fin N,
            -(k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ) := by
            rw [← Finset.sum_mul, hkirch, zero_mul, zero_sub, Finset.sum_neg_distrib]

/-! ### Edge index partitions and explicit involutive $T$-coercivity operators $T_1, T_2$ -/

/-- When `1 ≤ D` and `D < N`, `{l : Fin N | l.val < D}` is nonempty. -/
theorem starPosEdges_nonempty {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) :
    ({l : Fin N | l.val < D} : Finset (Fin N)).Nonempty :=
  ⟨⟨0, lt_of_lt_of_le hD hDN.le⟩, by simp [Nat.pos_of_ne_zero (by omega : D ≠ 0)]⟩

/-- When `D < N`, `{l : Fin N | D ≤ l.val}` is nonempty. -/
theorem starNegEdges_nonempty {N D : ℕ} (hDN : D < N) :
    ({l : Fin N | D ≤ l.val} : Finset (Fin N)).Nonempty := ⟨⟨D, hDN⟩, by simp⟩

private theorem disjoint_starPosEdges_starNegEdges (N D : ℕ) :
    Disjoint ({l : Fin N | l.val < D} : Finset (Fin N))
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)) :=
  Finset.disjoint_left.mpr fun _ hl1 hl2 ↦
    (not_lt_of_ge (Finset.mem_filter.mp hl2).2) (Finset.mem_filter.mp hl1).2

private theorem starPosEdges_union_starNegEdges (N D : ℕ) :
    ({l : Fin N | l.val < D} : Finset (Fin N)) ∪
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)) = Finset.univ := by
  ext l; simp [lt_or_ge l.val D]

private theorem card_starPosEdges {N D : ℕ} (hDN : D < N) :
    ({l : Fin N | l.val < D} : Finset (Fin N)).card = D := by
  have hEq : ({l : Fin N | l.val < D} : Finset (Fin N)) =
      Finset.univ.map (Fin.castLEEmb hDN.le) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hl ↦ ⟨⟨l.val, hl⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

private theorem card_starNegEdges {N D : ℕ} (hDN : D < N) :
    ({l : Fin N | D ≤ l.val} : Finset (Fin N)).card = N - D := by
  have hsum := Finset.card_union_of_disjoint (disjoint_starPosEdges_starNegEdges N D)
  rw [starPosEdges_union_starNegEdges, Finset.card_fin, card_starPosEdges hDN] at hsum; omega

private theorem cast_card_starNegEdges {N D : ℕ} (hDN : D < N) :
    (({l : Fin N | D ≤ l.val} : Finset (Fin N)).card : ℝ) = (N : ℝ) - (D : ℝ) := by
  rw [card_starNegEdges hDN, Nat.cast_sub hDN.le]

private theorem finset_sum_const_of_forall {α : Type*} (s : Finset α) (f : α → ℝ) {c : ℝ}
    (hf : ∀ x ∈ s, f x = c) : ∑ x ∈ s, f x = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]

private def starT1HatCLM {N : ℕ} (D : ℕ) (L₀ : ℝ) :
    StarH1Hat (fun _ : Fin N ↦ L₀) →L[ℝ] StarH1Hat (fun _ : Fin N ↦ L₀) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EdgeH1 L₀)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      if j.val < D then starH1HatProj (fun _ : Fin N ↦ L₀) j
      else -starH1HatProj (fun _ : Fin N ↦ L₀) j + ((2 : ℝ) / (D : ℝ)) •
        ∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), starH1HatProj (fun _ : Fin N ↦ L₀) i)

private theorem starT1HatCLM_apply {N : ℕ} (D : ℕ) (L₀ : ℝ)
    (ψ : StarH1Hat (fun _ : Fin N ↦ L₀)) (j : Fin N) :
    starT1HatCLM D L₀ ψ j = if j.val < D then ψ j
      else -ψ j + ((2 : ℝ) / (D : ℝ)) • ∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), ψ i := by
  simp only [starT1HatCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem starT1HatCLM_mem_starH10 {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ}
    (hL₀ : 0 < L₀) (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    starT1HatCLM D L₀ ψ.val ∈ starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) := by
  obtain ⟨hψL, hψ0⟩ := mem_starH10Submodule_iff.mp ψ.2
  let i₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htraceL : ∀ j : Fin N,
      edgeTraceL hL₀ (starT1HatCLM D L₀ ψ.val j) = edgeTraceL hL₀ (ψ.val i₀) := fun j ↦ by
    rw [starT1HatCLM_apply]
    split_ifs with hj
    · exact hψL j i₀
    · rw [map_add, map_neg, map_smul, map_sum, smul_eq_mul, hψL j i₀,
        finset_sum_const_of_forall _ _ fun i _ ↦ hψL i i₀, card_starPosEdges hDN]
      field_simp [hD0]; ring
  rw [mem_starH10Submodule_iff]
  refine ⟨fun i j ↦ (htraceL i).trans (htraceL j).symm, fun j ↦ ?_⟩
  rw [starT1HatCLM_apply]; split_ifs <;> simp [map_sum, hψ0]

private theorem starT1HatCLM_involutive {N : ℕ} (D : ℕ) (L₀ : ℝ)
    (ψ : StarH1Hat (fun _ : Fin N ↦ L₀)) : starT1HatCLM D L₀ (starT1HatCLM D L₀ ψ) = ψ := by
  refine PiLp.ext fun j ↦ ?_
  rw [starT1HatCLM_apply]
  split_ifs with hj
  · simp [starT1HatCLM_apply, hj]
  · have hsum : (∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), starT1HatCLM D L₀ ψ i) =
        ∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), ψ i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [starT1HatCLM_apply, (Finset.mem_filter.mp hi).2]
    rw [starT1HatCLM_apply]; simp only [hj, ↓reduceIte, hsum]; abel

/-- Explicit involutive continuous linear isomorphism $T_1$ on
`StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)` (`1 ≤ D < N`), fixing edge components `j.val < D`
and sending `D ≤ j.val` to `-ψ_j + (2 / D) • ∑_{i < D} ψ_i`. -/
def starT1Equiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
      StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) :=
  let T := ((starT1HatCLM D L₀).comp
    (starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)).subtypeL).codRestrict
    (starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (starT1HatCLM_mem_starH10 hD hDN hL₀)
  ContinuousLinearEquiv.equivOfInverse T T
    (fun ψ ↦ Subtype.ext (starT1HatCLM_involutive D L₀ ψ.val))
    (fun ψ ↦ Subtype.ext (starT1HatCLM_involutive D L₀ ψ.val))

@[simp]
theorem starT1Equiv_coe_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (j : Fin N) :
    (starT1Equiv hD hDN hL₀ ψ).val j = if j.val < D then ψ.val j
      else -ψ.val j + ((2 : ℝ) / (D : ℝ)) •
        ∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), ψ.val i :=
  starT1HatCLM_apply D L₀ ψ.val j

theorem starT1Equiv_def {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (j : Fin N) :
    (starT1Equiv hD hDN hL₀ ψ).val j = if j.val < D then ψ.val j
      else -ψ.val j + ((2 : ℝ) / (D : ℝ)) •
        ∑ i ∈ ({i : Fin N | i.val < D} : Finset (Fin N)), ψ.val i :=
  starT1Equiv_coe_apply hD hDN hL₀ ψ j

@[simp]
theorem starT1Equiv_symm {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (starT1Equiv hD hDN hL₀).symm = starT1Equiv hD hDN hL₀ := by rfl

@[simp]
theorem starT1Equiv_apply_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    starT1Equiv hD hDN hL₀ (starT1Equiv hD hDN hL₀ ψ) = ψ :=
  Subtype.ext (starT1HatCLM_involutive D L₀ ψ.val)

/-- The operator `starT1Equiv` is an involution (`T₁ ∘ T₁ = id`). -/
@[simp]
theorem starT1Equiv_trans_self {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (starT1Equiv hD hDN hL₀).trans (starT1Equiv hD hDN hL₀) =
      ContinuousLinearEquiv.refl ℝ (StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :=
  ContinuousLinearEquiv.ext (funext fun ψ ↦ starT1Equiv_apply_apply hD hDN hL₀ ψ)

private def starT2HatCLM {N : ℕ} (D : ℕ) (L₀ : ℝ) :
    StarH1Hat (fun _ : Fin N ↦ L₀) →L[ℝ] StarH1Hat (fun _ : Fin N ↦ L₀) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EdgeH1 L₀)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      if j.val < D then starH1HatProj (fun _ : Fin N ↦ L₀) j -
        ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) •
          ∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), starH1HatProj (fun _ : Fin N ↦ L₀) i
      else -starH1HatProj (fun _ : Fin N ↦ L₀) j)

private theorem starT2HatCLM_apply {N : ℕ} (D : ℕ) (L₀ : ℝ)
    (ψ : StarH1Hat (fun _ : Fin N ↦ L₀)) (j : Fin N) :
    starT2HatCLM D L₀ ψ j = if j.val < D then
      ψ j - ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) • ∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), ψ i
      else -ψ j := by
  simp only [starT2HatCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem starT2HatCLM_mem_starH10 {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ}
    (hL₀ : 0 < L₀) (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    starT2HatCLM D L₀ ψ.val ∈ starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) := by
  obtain ⟨hψL, hψ0⟩ := mem_starH10Submodule_iff.mp ψ.2
  let i₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  have hND0 : (N : ℝ) - (D : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hDN.ne')
  have htraceL : ∀ j : Fin N,
      edgeTraceL hL₀ (starT2HatCLM D L₀ ψ.val j) = -edgeTraceL hL₀ (ψ.val i₀) := fun j ↦ by
    rw [starT2HatCLM_apply]
    split_ifs with hj
    · rw [map_sub, map_smul, map_sum, smul_eq_mul, hψL j i₀,
        finset_sum_const_of_forall _ _ fun i _ ↦ hψL i i₀, cast_card_starNegEdges hDN]
      field_simp [hND0]; ring
    · rw [map_neg, hψL j i₀]
  rw [mem_starH10Submodule_iff]
  refine ⟨fun i j ↦ (htraceL i).trans (htraceL j).symm, fun j ↦ ?_⟩
  rw [starT2HatCLM_apply]; split_ifs <;> simp [map_sum, hψ0]

private theorem starT2HatCLM_involutive {N : ℕ} (D : ℕ) (L₀ : ℝ)
    (ψ : StarH1Hat (fun _ : Fin N ↦ L₀)) : starT2HatCLM D L₀ (starT2HatCLM D L₀ ψ) = ψ := by
  refine PiLp.ext fun j ↦ ?_
  rw [starT2HatCLM_apply]
  split_ifs with hj
  · have hsum : (∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), starT2HatCLM D L₀ ψ i) =
        -∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), ψ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [starT2HatCLM_apply, not_lt.mpr (Finset.mem_filter.mp hi).2]
    rw [starT2HatCLM_apply]
    simp only [hj, ↓reduceIte, hsum, smul_neg, sub_neg_eq_add, sub_add_cancel]
  · simp [starT2HatCLM_apply, hj]

/-- Explicit involutive continuous linear isomorphism $T_2$ on
`StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)` (`1 ≤ D < N`), sending `j.val < D` to
`ψ_j - (2 / (N - D)) • ∑_{D ≤ i} ψ_i` and negating edge components `D ≤ j.val`. -/
def starT2Equiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
      StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) :=
  let T := ((starT2HatCLM D L₀).comp
    (starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)).subtypeL).codRestrict
    (starH10Submodule (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (starT2HatCLM_mem_starH10 hD hDN hL₀)
  ContinuousLinearEquiv.equivOfInverse T T
    (fun ψ ↦ Subtype.ext (starT2HatCLM_involutive D L₀ ψ.val))
    (fun ψ ↦ Subtype.ext (starT2HatCLM_involutive D L₀ ψ.val))

@[simp]
theorem starT2Equiv_coe_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (j : Fin N) :
    (starT2Equiv hD hDN hL₀ ψ).val j = if j.val < D then
      ψ.val j - ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) •
        ∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), ψ.val i
      else -ψ.val j :=
  starT2HatCLM_apply D L₀ ψ.val j

theorem starT2Equiv_def {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) (j : Fin N) :
    (starT2Equiv hD hDN hL₀ ψ).val j = if j.val < D then
      ψ.val j - ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) •
        ∑ i ∈ ({i : Fin N | D ≤ i.val} : Finset (Fin N)), ψ.val i
      else -ψ.val j :=
  starT2Equiv_coe_apply hD hDN hL₀ ψ j

@[simp]
theorem starT2Equiv_symm {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (starT2Equiv hD hDN hL₀).symm = starT2Equiv hD hDN hL₀ := by rfl

@[simp]
theorem starT2Equiv_apply_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    starT2Equiv hD hDN hL₀ (starT2Equiv hD hDN hL₀ ψ) = ψ :=
  Subtype.ext (starT2HatCLM_involutive D L₀ ψ.val)

/-- The operator `starT2Equiv` is an involution (`T₂ ∘ T₂ = id`). -/
@[simp]
theorem starT2Equiv_trans_self {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (starT2Equiv hD hDN hL₀).trans (starT2Equiv hD hDN hL₀) =
      ContinuousLinearEquiv.refl ℝ (StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :=
  ContinuousLinearEquiv.ext (funext fun ψ ↦ starT2Equiv_apply_apply hD hDN hL₀ ψ)

/-! ### Section 2.1: Two-phase $T$-coercivity and well-posedness -/

private theorem two_mul_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (u v : E) :
    2 * ⟪u, v⟫_ℝ ≤ η * ‖u‖ ^ 2 + (1 / η) * ‖v‖ ^ 2 := by
  have h1 : 2 * ⟪u, v⟫_ℝ ≤ 2 * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm u v) zero_le_two
  have h2 : 0 ≤ (η * ‖u‖ - ‖v‖) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have hid : η * ‖u‖ ^ 2 + (1 / η) * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) =
      (η * ‖u‖ - ‖v‖) ^ 2 / η := by field_simp [hη.ne']; ring
  linarith

private theorem exists_tCoercive_starDirichletFormConst_case1 {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ))) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
          (fun j ↦ if j.val < D then 1 else kMinus) ψ (T' ψ) := by
  let Spos : Finset (Fin N) := {l : Fin N | l.val < D}
  let Sneg : Finset (Fin N) := {l : Fin N | D ≤ l.val}
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hND_pos : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hDN)
  have hkM_pos : 0 < |kMinus| := abs_pos.mpr hkM.ne
  have hkM_eq : kMinus = -|kMinus| := by rw [abs_of_neg hkM, neg_neg]
  have h1L0 : 0 < 1 + L₀ ^ 2 := by positivity
  have hsplit_all : ∀ f : Fin N → ℝ, (∑ j : Fin N, f j) = (∑ j ∈ Spos, f j) + ∑ l ∈ Sneg, f l :=
    fun f ↦ by rw [← Finset.sum_union (disjoint_starPosEdges_starNegEdges N D),
      starPosEdges_union_starNegEdges N D]
  let r : ℝ := |kMinus| * ((N : ℝ) - (D : ℝ)) / (D : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := (div_lt_one hD_pos).mpr ((lt_div_iff₀ hND_pos).mp hlt)
  let η : ℝ := (1 + r) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hr_lt_η : r < η := by dsimp [η]; linarith
  have hη_lt_1 : η < 1 := by dsimp [η]; linarith
  let c₀ : ℝ := min (1 - r / η) (|kMinus| * (1 - η))
  have hc₀ : 0 < c₀ := lt_min (sub_pos.mpr ((div_lt_one hη_pos).mpr hr_lt_η))
    (mul_pos hkM_pos (sub_pos.mpr hη_lt_1))
  refine ⟨starT1Equiv hD hDN hL₀, c₀ / (1 + L₀ ^ 2), div_pos hc₀ h1L0, fun ψ ↦ ?_⟩
  have hform : starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) ψ (starT1Equiv hD hDN hL₀ ψ) =
      (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) +
        |kMinus| * (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) -
        (2 * |kMinus| / (D : ℝ)) *
          ∑ l ∈ Sneg, ∑ j ∈ Spos, ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ := by
    rw [starDirichletFormConst_apply, hsplit_all]
    have hpos : (∑ j ∈ Spos, (if j.val < D then (1 : ℝ) else kMinus) *
          ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ ((starT1Equiv hD hDN hL₀ ψ).val j)⟫_ℝ) =
        ∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [starT1Equiv_coe_apply, (Finset.mem_filter.mp hj).2]
    have hneg : (∑ l ∈ Sneg, (if l.val < D then (1 : ℝ) else kMinus) *
          ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ ((starT1Equiv hD hDN hL₀ ψ).val l)⟫_ℝ) =
        |kMinus| * (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) -
          (2 * |kMinus| / (D : ℝ)) * ∑ l ∈ Sneg, ∑ j ∈ Spos,
            ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : ¬ l.val < D := not_lt.mpr (Finset.mem_filter.mp hl).2
      simp only [hl', ↓reduceIte, starT1Equiv_coe_apply, map_add, map_neg, map_smul, map_sum,
        inner_add_right, inner_neg_right, inner_smul_right, inner_sum, real_inner_self_eq_norm_sq]
      nth_rw 1 [hkM_eq]
      change -|kMinus| * (-‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2 +
          2 / (D : ℝ) * ∑ j ∈ Spos, ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ) = _
      ring
    rw [hpos, hneg]; ring
  have hcross : (2 * |kMinus| / (D : ℝ)) *
        ∑ l ∈ Sneg, ∑ j ∈ Spos, ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ ≤
      (|kMinus| * η) * (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) +
        (r / η) * (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) := by
    have hsum_y : 2 * ∑ l ∈ Sneg, ∑ j ∈ Spos,
          ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ ≤
        ∑ l ∈ Sneg, ∑ j ∈ Spos,
          (η * ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2 + (1 / η) * ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ two_mul_inner_le_young hη_pos _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_y (show 0 ≤ |kMinus| / (D : ℝ) by positivity)
    have hrhs : (|kMinus| / (D : ℝ)) * ∑ l ∈ Sneg, ∑ j ∈ Spos,
          (η * ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2 + (1 / η) * ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) =
        (|kMinus| * η) * (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) +
          (r / η) * (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [card_starPosEdges hDN, cast_card_starNegEdges hDN]
      dsimp [r]; field_simp [hD_pos.ne', hη_pos.ne']
    linarith [show (2 * |kMinus| / (D : ℝ)) *
        ∑ l ∈ Sneg, ∑ j ∈ Spos, ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ =
      (|kMinus| / (D : ℝ)) * (2 * ∑ l ∈ Sneg, ∑ j ∈ Spos,
        ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ (ψ.val j)⟫_ℝ) by ring]
  have hderiv_bound : c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 ≤
      starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) ψ (starT1Equiv hD hDN hL₀ ψ) := by
    have hc1 := mul_le_mul_of_nonneg_right (min_le_left (1 - r / η) (|kMinus| * (1 - η)))
      (Finset.sum_nonneg fun j (_ : j ∈ Spos) ↦ sq_nonneg ‖edgeDerivL2 L₀ (ψ.val j)‖)
    have hc2 := mul_le_mul_of_nonneg_right (min_le_right (1 - r / η) (|kMinus| * (1 - η)))
      (Finset.sum_nonneg fun l (_ : l ∈ Sneg) ↦ sq_nonneg ‖edgeDerivL2 L₀ (ψ.val l)‖)
    rw [hsplit_all, mul_add, hform]; linarith
  calc (c₀ / (1 + L₀ ^ 2)) * ‖ψ‖ ^ 2
      ≤ (c₀ / (1 + L₀ ^ 2)) * ((1 + L₀ ^ 2) * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (norm_starH10_sq_le_sum_edgeDerivL2_sq (M := L₀) (fun _ ↦ le_rfl) ψ)
          (div_nonneg hc₀.le h1L0.le)
    _ = c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1L0.ne']
    _ ≤ _ := hderiv_bound

private theorem exists_tCoercive_starDirichletFormConst_case2 {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus|) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
          (fun j ↦ if j.val < D then 1 else kMinus) ψ (T' ψ) := by
  let Spos : Finset (Fin N) := {l : Fin N | l.val < D}
  let Sneg : Finset (Fin N) := {l : Fin N | D ≤ l.val}
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hND_pos : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hDN)
  have hkM_pos : 0 < |kMinus| := abs_pos.mpr hkM.ne
  have hkM_eq : kMinus = -|kMinus| := by rw [abs_of_neg hkM, neg_neg]
  have h1L0 : 0 < 1 + L₀ ^ 2 := by positivity
  have hsplit_all : ∀ f : Fin N → ℝ, (∑ j : Fin N, f j) = (∑ j ∈ Spos, f j) + ∑ l ∈ Sneg, f l :=
    fun f ↦ by rw [← Finset.sum_union (disjoint_starPosEdges_starNegEdges N D),
      starPosEdges_union_starNegEdges N D]
  let r : ℝ := (D : ℝ) / (|kMinus| * ((N : ℝ) - (D : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := (div_lt_one (mul_pos hkM_pos hND_pos)).mpr ((div_lt_iff₀ hND_pos).mp hgt)
  let η : ℝ := (1 + r) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hr_lt_η : r < η := by dsimp [η]; linarith
  have hη_lt_1 : η < 1 := by dsimp [η]; linarith
  have hcoef_neg : 0 < |kMinus| - (D : ℝ) / (((N : ℝ) - (D : ℝ)) * η) := by
    have h1 : (D : ℝ) / (((N : ℝ) - (D : ℝ)) * η) < |kMinus| := by
      rw [div_lt_iff₀ (mul_pos hND_pos hη_pos)]
      linarith [(div_lt_iff₀ (mul_pos hkM_pos hND_pos)).mp hr_lt_η]
    linarith
  let c₀ : ℝ := min (1 - η) (|kMinus| - (D : ℝ) / (((N : ℝ) - (D : ℝ)) * η))
  have hc₀ : 0 < c₀ := lt_min (sub_pos.mpr hη_lt_1) hcoef_neg
  refine ⟨starT2Equiv hD hDN hL₀, c₀ / (1 + L₀ ^ 2), div_pos hc₀ h1L0, fun ψ ↦ ?_⟩
  have hform : starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) ψ (starT2Equiv hD hDN hL₀ ψ) =
      (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) +
        |kMinus| * (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) -
        (2 / ((N : ℝ) - (D : ℝ))) *
          ∑ j ∈ Spos, ∑ l ∈ Sneg, ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ := by
    rw [starDirichletFormConst_apply, hsplit_all]
    have hpos : (∑ j ∈ Spos, (if j.val < D then (1 : ℝ) else kMinus) *
          ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ ((starT2Equiv hD hDN hL₀ ψ).val j)⟫_ℝ) =
        (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) -
          (2 / ((N : ℝ) - (D : ℝ))) * ∑ j ∈ Spos, ∑ l ∈ Sneg,
            ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [hj', ↓reduceIte, starT2Equiv_coe_apply, map_sub, map_smul, map_sum,
        inner_sub_right, inner_smul_right, inner_sum, real_inner_self_eq_norm_sq]
      ring
    have hneg : (∑ l ∈ Sneg, (if l.val < D then (1 : ℝ) else kMinus) *
          ⟪edgeDerivL2 L₀ (ψ.val l), edgeDerivL2 L₀ ((starT2Equiv hD hDN hL₀ ψ).val l)⟫_ℝ) =
        |kMinus| * ∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : ¬ l.val < D := not_lt.mpr (Finset.mem_filter.mp hl).2
      simp only [hl', ↓reduceIte, starT2Equiv_coe_apply, map_neg, inner_neg_right,
        real_inner_self_eq_norm_sq]
      nth_rw 1 [hkM_eq]; ring
    rw [hpos, hneg]; ring
  have hcross : (2 / ((N : ℝ) - (D : ℝ))) *
        ∑ j ∈ Spos, ∑ l ∈ Sneg, ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ ≤
      η * (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) +
        ((D : ℝ) / (((N : ℝ) - (D : ℝ)) * η)) *
          (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) := by
    have hsum_y : 2 * ∑ j ∈ Spos, ∑ l ∈ Sneg,
          ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ ≤
        ∑ j ∈ Spos, ∑ l ∈ Sneg,
          (η * ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2 + (1 / η) * ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ two_mul_inner_le_young hη_pos _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_y (show 0 ≤ 1 / ((N : ℝ) - (D : ℝ)) by positivity)
    have hrhs : (1 / ((N : ℝ) - (D : ℝ))) * ∑ j ∈ Spos, ∑ l ∈ Sneg,
          (η * ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2 + (1 / η) * ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) =
        η * (∑ j ∈ Spos, ‖edgeDerivL2 L₀ (ψ.val j)‖ ^ 2) +
          ((D : ℝ) / (((N : ℝ) - (D : ℝ)) * η)) *
            (∑ l ∈ Sneg, ‖edgeDerivL2 L₀ (ψ.val l)‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [card_starPosEdges hDN, cast_card_starNegEdges hDN]
      field_simp [hND_pos.ne', hη_pos.ne']
    linarith [show (2 / ((N : ℝ) - (D : ℝ))) *
        ∑ j ∈ Spos, ∑ l ∈ Sneg, ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ =
      (1 / ((N : ℝ) - (D : ℝ))) * (2 * ∑ j ∈ Spos, ∑ l ∈ Sneg,
        ⟪edgeDerivL2 L₀ (ψ.val j), edgeDerivL2 L₀ (ψ.val l)⟫_ℝ) by ring]
  have hderiv_bound : c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 ≤
      starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) ψ (starT2Equiv hD hDN hL₀ ψ) := by
    have hc1 := mul_le_mul_of_nonneg_right
      (min_le_left (1 - η) (|kMinus| - (D : ℝ) / (((N : ℝ) - (D : ℝ)) * η)))
      (Finset.sum_nonneg fun j (_ : j ∈ Spos) ↦ sq_nonneg ‖edgeDerivL2 L₀ (ψ.val j)‖)
    have hc2 := mul_le_mul_of_nonneg_right
      (min_le_right (1 - η) (|kMinus| - (D : ℝ) / (((N : ℝ) - (D : ℝ)) * η)))
      (Finset.sum_nonneg fun l (_ : l ∈ Sneg) ↦ sq_nonneg ‖edgeDerivL2 L₀ (ψ.val l)‖)
    rw [hsplit_all, mul_add, hform]; linarith
  calc (c₀ / (1 + L₀ ^ 2)) * ‖ψ‖ ^ 2
      ≤ (c₀ / (1 + L₀ ^ 2)) * ((1 + L₀ ^ 2) * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (norm_starH10_sq_le_sum_edgeDerivL2_sq (M := L₀) (fun _ ↦ le_rfl) ψ)
          (div_nonneg hc₀.le h1L0.le)
    _ = c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1L0.ne']
    _ ≤ _ := hderiv_bound

private theorem exists_tCoercive_starDirichletFormConst_equilateral_aux {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hne : |kMinus| ≠ (D : ℝ) / ((N : ℝ) - (D : ℝ))) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletFormConst (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
          (fun j ↦ if j.val < D then 1 else kMinus) ψ (T' ψ) :=
  (lt_or_gt_of_ne hne).elim
    (exists_tCoercive_starDirichletFormConst_case1 hD hDN hL₀ hkM)
    (exists_tCoercive_starDirichletFormConst_case2 hD hDN hL₀ hkM)

/-- **Theorem 2.1 (`\label{th_star_N}`, Equilateral Two-Phase Dirichlet Star Well-Posedness)**:
on an equilateral star network (`0 < L₀`) with `1 ≤ D < N`, unit conductivity on the first `D`
edges, and `kMinus < 0` on the remaining `N - D` edges, if `|kMinus| ≠ D / (N - D)`, then every
`f ∈ H⁻¹(𝒮)` admits a unique weak solution `ψ ∈ H¹₀(𝒮)`. -/
theorem existsUnique_starDirichlet_const_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hne : |kMinus| ≠ (D : ℝ) / ((N : ℝ) - (D : ℝ)))
    (f : StarHMinus1 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    ∃! ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      IsStarDirichletConstWeakSolution (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) f ψ := by
  obtain ⟨T', c, hc, hle⟩ :=
    exists_tCoercive_starDirichletFormConst_equilateral_aux hD hDN hL₀ hkM hne
  exact (IsTCoercive.of_apply_right T' hc hle).existsUnique_forall_eq f

/-! ### Plasmonic resonance sharpness at `k⁻ = -D / (N - D)` -/

/-- Canonical edgewise-linear resonant state `ψ_j(x) = x` in
`StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)` (`0 < L₀`), vanishing at every external boundary
`x = 0` and taking value `L₀` at the central vertex `x = L₀`. -/
def starResonantState {N : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀) :
    StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) :=
  ⟨WithLp.toLp 2 (fun _ : Fin N ↦ TauCeti.W1p.intervalCoord),
    mem_starH10Submodule_iff.mpr ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩⟩

@[simp]
theorem starResonantState_coe_apply {N : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀) (j : Fin N) :
    (starResonantState (N := N) hL₀).val j = TauCeti.W1p.intervalCoord := by rfl

/-- When `1 ≤ N` and `0 < L₀`, `starResonantState hL₀` is nonzero in `StarH10`. -/
theorem starResonantState_ne_zero {N : ℕ} (hN : 1 ≤ N) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    starResonantState (N := N) hL₀ ≠ 0 := by
  intro h0
  let i₀ : Fin N := ⟨0, hN⟩
  have hi₀ : (starResonantState (N := N) hL₀).val i₀ = 0 := by
    simpa using congrArg (fun g : StarH1Hat (fun _ : Fin N ↦ L₀) ↦ g i₀) (congrArg Subtype.val h0)
  have htr : edgeTraceL hL₀ ((starResonantState (N := N) hL₀).val i₀) = 0 := by rw [hi₀, map_zero]
  rw [starResonantState_coe_apply, edgeTraceL_intervalCoord] at htr
  exact hL₀.ne' htr

/-- At the critical plasmonic conductivity `kMinus = -D / (N - D)` (`1 ≤ D < N`),
`starResonantState hL₀` is a homogeneous weak solution (`f = 0`). -/
theorem isStarDirichletConstWeakSolution_zero_starResonantState {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ}
    (hkM : kMinus = -((D : ℝ) / ((N : ℝ) - (D : ℝ)))) :
    IsStarDirichletConstWeakSolution (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
      (fun j ↦ if j.val < D then 1 else kMinus) 0 (starResonantState hL₀) := by
  rw [isStarDirichletConstWeakSolution_iff]; intro φ
  obtain ⟨hφL, hφ0⟩ := mem_starH10Submodule_iff.mp φ.2
  let i₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  have hND0 : (N : ℝ) - (D : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hDN.ne')
  have hinner : ∀ j : Fin N,
      ⟪edgeDerivL2 L₀ ((starResonantState hL₀).val j), edgeDerivL2 L₀ (φ.val j)⟫_ℝ =
        edgeTraceL hL₀ (φ.val i₀) := fun j ↦ by
    rw [starResonantState_coe_apply, inner_edgeL2_eq_setIntegral,
      integral_congr_ae ((edgeDerivL2_intervalCoord_ae L₀).mono fun x hx ↦ by rw [hx, one_mul]),
      setIntegral_edgeDerivL2_eq_sub hL₀, hφ0 j, sub_zero, hφL j i₀]
  rw [starDirichletFormConst_apply, zero_apply,
    Finset.sum_congr rfl fun j _ ↦ by rw [hinner j], ← Finset.sum_mul,
    ← starPosEdges_union_starNegEdges N D,
    Finset.sum_union (disjoint_starPosEdges_starNegEdges N D)]
  have hpos := finset_sum_const_of_forall ({l : Fin N | l.val < D} : Finset (Fin N))
    (fun j ↦ if j.val < D then (1 : ℝ) else kMinus) (c := 1) fun j hj ↦ by
      simp [(Finset.mem_filter.mp hj).2]
  have hneg := finset_sum_const_of_forall ({l : Fin N | D ≤ l.val} : Finset (Fin N))
    (fun j ↦ if j.val < D then (1 : ℝ) else kMinus) (c := kMinus) fun j hj ↦ by
      simp [not_lt.mpr (Finset.mem_filter.mp hj).2]
  rw [hpos, card_starPosEdges hDN, mul_one, hneg, cast_card_starNegEdges hDN, hkM]
  field_simp [hND0]; ring

/-- **Plasmonic Resonance Sharpness**: at the critical conductivity `kMinus = -D / (N - D)`
(`1 ≤ D < N`, `0 < L₀`), there exists a nontrivial homogeneous weak solution `ψ ≠ 0` in
`StarH10` (`ψ_j = intervalCoord`), so uniqueness fails precisely when `|kMinus| ≠ D / (N - D)` is
violated. -/
theorem exists_ne_zero_starDirichletConst_of_resonant {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {kMinus : ℝ} (hkM : kMinus = -((D : ℝ) / ((N : ℝ) - (D : ℝ)))) :
    ∃ ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀), ψ ≠ 0 ∧
      IsStarDirichletConstWeakSolution (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)
        (fun j ↦ if j.val < D then 1 else kMinus) 0 ψ :=
  ⟨starResonantState hL₀, starResonantState_ne_zero (le_trans hD hDN.le) hL₀,
    isStarDirichletConstWeakSolution_zero_starResonantState hD hDN hL₀ hkM⟩

/-! ### Affine edge rescaling and Corollary 2.2 (general two-phase networks) -/

/-- Pullback of $T$-coercivity along a continuous linear equivalence `e : V ≃L[ℝ] W`. -/
theorem isTCoercive_of_comp_equiv_exists {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {B' : W →L[ℝ] W →L[ℝ] ℝ} (e : V ≃L[ℝ] W)
    (heq : ∀ u v : V, B u v = B' (e u) (e v))
    (hB' : ∃ T' : W ≃L[ℝ] W, ∃ c' > 0, ∀ w : W, c' * ‖w‖ ^ 2 ≤ B' w (T' w)) :
    IsTCoercive B := by
  obtain ⟨T', c', hc', hle'⟩ := hB'
  let M : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine IsTCoercive.of_apply_right (e.trans (T'.trans e.symm)) (div_pos hc' (sq_pos_of_pos hM_pos))
    fun u ↦ ?_
  have hu_norm : ‖u‖ ≤ M * ‖e u‖ := by
    calc ‖u‖ = ‖e.symm (e u)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖ := e.symm.toContinuousLinearMap.le_opNorm (e u)
      _ ≤ M * ‖e u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hu_sq : ‖u‖ ^ 2 ≤ M ^ 2 * ‖e u‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg u) hu_norm 2,
      show (M * ‖e u‖) ^ 2 = M ^ 2 * ‖e u‖ ^ 2 by ring]
  calc (c' / M ^ 2) * ‖u‖ ^ 2 ≤ (c' / M ^ 2) * (M ^ 2 * ‖e u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu_sq (by positivity)
    _ = c' * ‖e u‖ ^ 2 := by field_simp [hM_pos.ne']
    _ ≤ B' (e u) (T' (e u)) := hle' (e u)
    _ = B u ((e.trans (T'.trans e.symm)) u) := by rw [heq]; simp

private theorem exists_tCoercive_of_pos_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B B' : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (heq : ∀ u v : V, B u v = c * B' u v)
    (hB' : ∃ T' : V ≃L[ℝ] V, ∃ c' > 0, ∀ u : V, c' * ‖u‖ ^ 2 ≤ B' u (T' u)) :
    ∃ T' : V ≃L[ℝ] V, ∃ c'' > 0, ∀ u : V, c'' * ‖u‖ ^ 2 ≤ B u (T' u) := by
  obtain ⟨T', c', hc', hle'⟩ := hB'
  refine ⟨T', c * c', mul_pos hc hc', fun u ↦ ?_⟩
  rw [heq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hle' u) hc.le

/-- Under `starRescaleH10 hL`, `starDirichletFormConst L hL k` transforms into the unit-edge form
with rescaled conductivities `j ↦ k j / L j`. -/
theorem starDirichletFormConst_eq_unit_rescale {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ φ : StarH10 L hL) :
    starDirichletFormConst L hL k ψ φ =
      starDirichletFormConst (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (fun j ↦ k j / L j) (starRescaleH10 hL ψ) (starRescaleH10 hL φ) := by
  simp only [starDirichletFormConst_apply, starRescaleH10_coe_apply,
    inner_edgeDerivL2_edgeRescaleH1]
  exact Finset.sum_congr rfl fun j _ ↦ by have hLj := (hL j).ne'; field_simp [hLj]

/-- Continuous rescaled conductivity on `[0, 1]` induced by `κ : C(Icc 0 L, ℝ)` (`0 < L`), sending
`y ∈ [0, 1]` to `κ (L * y) / L`. -/
def edgeRescaleConductivity {L : ℝ} (hL : 0 < L) (κ : C(Icc 0 L, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  (1 / L) • κ.comp ⟨fun y ↦ ⟨L * y.val,
    ⟨mul_nonneg hL.le y.2.1, mul_le_of_le_one_right hL.le y.2.2⟩⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩

@[simp]
theorem edgeRescaleConductivity_apply {L : ℝ} (hL : 0 < L) (κ : C(Icc 0 L, ℝ))
    (y : Icc (0 : ℝ) 1) :
    edgeRescaleConductivity hL κ y =
      κ ⟨L * y.val, ⟨mul_nonneg hL.le y.2.1, mul_le_of_le_one_right hL.le y.2.2⟩⟩ / L := by
  simp [edgeRescaleConductivity, div_eq_inv_mul]

/-- Under `starRescaleH10 hL`, `starDirichletForm L hL k` transforms into the unit-edge form with
conductivities `fun j ↦ edgeRescaleConductivity (hL j) (k j)`. -/
theorem starDirichletForm_eq_unit_rescale {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (k : ∀ j, C(Icc 0 (L j), ℝ)) (ψ φ : StarH10 L hL) :
    starDirichletForm L hL k ψ φ =
      starDirichletForm (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (fun j ↦ edgeRescaleConductivity (hL j) (k j))
        (starRescaleH10 hL ψ) (starRescaleH10 hL φ) := by
  simp only [starDirichletForm_apply, starRescaleH10_coe_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_mul_edgeDerivL2_eq_edgeRescaleH1 (hL j)
    (fun x ↦ k j (projIcc 0 (L j) (hL j).le x))]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hLy : L j * y ∈ Icc 0 (L j) :=
    ⟨mul_nonneg (hL j).le hy.1.le, mul_le_of_le_one_right (hL j).le hy.2.le⟩
  congr 2
  rw [edgeRescaleConductivity_apply, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy),
    projIcc_of_mem (hL j).le hLy]

/-- **$T$-Coercivity for General Two-Phase Star Networks**: for edge lengths `L` equal to
`LPlus > 0` on `{j | j.val < D}` and `LMinus > 0` on `{j | D ≤ j.val}` (`1 ≤ D < N`), and
conductivities `kPlus > 0 > kMinus` with `|kMinus| / kPlus ≠ (D / LPlus) * (LMinus / (N - D))`,
the two-phase bilinear form is $T$-coercive. -/
theorem isTCoercive_starDirichletFormConst_twoPhase {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {LPlus LMinus kPlus kMinus : ℝ}
    (hLP : 0 < LPlus) (hLM : 0 < LMinus)
    (hL_pos : ∀ j : Fin N, j.val < D → L j = LPlus)
    (hL_neg : ∀ j : Fin N, D ≤ j.val → L j = LMinus)
    (hkP : 0 < kPlus) (hkM : kMinus < 0)
    (hne : |kMinus| / kPlus ≠ ((D : ℝ) / LPlus) * (LMinus / ((N : ℝ) - (D : ℝ)))) :
    IsTCoercive (starDirichletFormConst L hL (fun j ↦ if j.val < D then kPlus else kMinus)) := by
  let k : Fin N → ℝ := fun j ↦ if j.val < D then kPlus else kMinus
  refine isTCoercive_of_comp_equiv_exists (starRescaleH10 hL)
    (starDirichletFormConst_eq_unit_rescale hL k) ?_
  let c : ℝ := kPlus / LPlus
  have hc : 0 < c := div_pos hkP hLP
  let kHatMinus : ℝ := (kMinus / LMinus) / c
  have hkHatM : kHatMinus < 0 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hkM hLM) hc
  have hneHat : |kHatMinus| ≠ (D : ℝ) / ((N : ℝ) - (D : ℝ)) := fun heq ↦ hne <| by
    have habs : |kHatMinus| = (|kMinus| / kPlus) * (LPlus / LMinus) := by
      change |(kMinus / LMinus) / (kPlus / LPlus)| = _
      rw [abs_div, abs_div, abs_div, abs_of_pos hLM, abs_of_pos hkP, abs_of_pos hLP]
      field_simp [hLP.ne', hLM.ne', hkP.ne']
    rw [habs] at heq
    have hND0 : (N : ℝ) - (D : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hDN.ne')
    calc |kMinus| / kPlus = (|kMinus| / kPlus * (LPlus / LMinus)) * (LMinus / LPlus) := by
          field_simp [hLP.ne', hLM.ne']
      _ = ((D : ℝ) / ((N : ℝ) - (D : ℝ))) * (LMinus / LPlus) := by rw [heq]
      _ = ((D : ℝ) / LPlus) * (LMinus / ((N : ℝ) - (D : ℝ))) := by field_simp [hLP.ne', hND0]
  refine exists_tCoercive_of_pos_mul hc (fun u v ↦ ?_)
    (exists_tCoercive_starDirichletFormConst_equilateral_aux hD hDN zero_lt_one hkHatM hneHat)
  simp only [starDirichletFormConst_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [k, kHatMinus]
  split_ifs with hj
  · rw [hL_pos j hj]; dsimp [c]; ring
  · rw [hL_neg j (not_lt.mp hj)]; have hc0 := hc.ne'; rw [← mul_assoc]; congr 1; field_simp [hc0]

/-- **Equilateral Two-Phase $T$-Coercivity**: on an `N`-edge star network with `L j = L₀ > 0`,
`1 ≤ D < N`, unit dielectric conductivity on `{j | j.val < D}`, and constant negative metamaterial
conductivity `kMinus < 0` on `{j | D ≤ j.val}`, if `|kMinus| ≠ D / (N - D)`, then
`starDirichletFormConst` is $T$-coercive on `StarH10 L hL`. -/
theorem isTCoercive_starDirichletFormConst_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL_eq : ∀ j : Fin N, L j = L₀) {kMinus : ℝ} (hkM : kMinus < 0)
    (hne : |kMinus| ≠ (D : ℝ) / ((N : ℝ) - (D : ℝ))) :
    IsTCoercive (starDirichletFormConst L hL (fun j ↦ if j.val < D then 1 else kMinus)) := by
  refine isTCoercive_starDirichletFormConst_twoPhase hD hDN hL hL₀ hL₀
    (fun j _ ↦ hL_eq j) (fun j _ ↦ hL_eq j) zero_lt_one hkM ?_
  have hND0 : (N : ℝ) - (D : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hDN.ne')
  have hL0' : L₀ ≠ 0 := hL₀.ne'
  intro heq
  apply hne
  calc |kMinus| = |kMinus| / 1 := (div_one _).symm
    _ = ((D : ℝ) / L₀) * (L₀ / ((N : ℝ) - (D : ℝ))) := heq
    _ = (D : ℝ) / ((N : ℝ) - (D : ℝ)) := by field_simp [hL0', hND0]

/-- **Corollary 2.2 (`\label{coro_star_Nbis}`, Two-Phase Dirichlet Star Well-Posedness)**: on a
star network with `1 ≤ D < N`, edge lengths `LPlus > 0` on `{j | j.val < D}` and `LMinus > 0` on
`{j | D ≤ j.val}`, and conductivities `kPlus > 0` and `kMinus < 0`, if
`|kMinus| / kPlus ≠ (D / LPlus) * (LMinus / (N - D))`, then every `f ∈ H⁻¹(𝒮)` admits a unique
weak solution `ψ ∈ H¹₀(𝒮)`. -/
theorem existsUnique_starDirichlet_twoPhase {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {LPlus LMinus kPlus kMinus : ℝ} (hLP : 0 < LPlus) (hLM : 0 < LMinus)
    (hkP : 0 < kPlus) (hkM : kMinus < 0)
    (hne : |kMinus| / kPlus ≠ ((D : ℝ) / LPlus) * (LMinus / ((N : ℝ) - (D : ℝ))))
    (f : StarHMinus1 (fun j : Fin N ↦ if j.val < D then LPlus else LMinus)
      (fun j ↦ by split_ifs; exacts [hLP, hLM])) :
    ∃! ψ : StarH10 (fun j : Fin N ↦ if j.val < D then LPlus else LMinus)
        (fun j ↦ by split_ifs; exacts [hLP, hLM]),
      IsStarDirichletConstWeakSolution (fun j : Fin N ↦ if j.val < D then LPlus else LMinus)
        (fun j ↦ by split_ifs; exacts [hLP, hLM])
        (fun j ↦ if j.val < D then kPlus else kMinus) f ψ :=
  (isTCoercive_starDirichletFormConst_twoPhase hD hDN
    (L := fun j : Fin N ↦ if j.val < D then LPlus else LMinus)
    (fun j ↦ by split_ifs; exacts [hLP, hLM]) hLP hLM
    (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [not_lt.mpr hj])
    hkP hkM hne).existsUnique_forall_eq f

end Papers.arxiv_2407_06661
