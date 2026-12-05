module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.Graph.Bounds
public import Papers.arxiv_2401_05179.Graph.MappingRep

/-!
# Intertwining Curvature Bounds via Mapping Representations

Characterization of intertwining curvature lower bounds in terms of mapping representations
(`hasIntertwiningCurvature_iff_mappingRep`), positive/nonnegative intertwining curvature and
entropic gradient estimate `GE_Λ(K, ∞)` bounds under commuting (and involutive) mapping
representations, and the canonical discrete hypercube instantiation.

## Main declarations

* `WeightedGraphCurvature.MappingRepresentation.mapVecCarreDuChamp_proj_compl`
* `WeightedGraphCurvature.MappingRepresentation.hasIntertwiningCurvature_iff_mappingRep`
* `WeightedGraphCurvature.MappingRepresentation.liftLaplacian`
* `WeightedGraphCurvature.MappingRepresentation.hasIntertwiningCurvature_zero`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_zero`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_zero_logMeanExt`
* `WeightedGraphCurvature.MappingRepresentation.hasIntertwiningCurvature_of_comm_of_invol`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_of_comm_of_invol`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_of_comm_of_invol_logMeanExt`
* `WeightedGraphCurvature.MappingRepresentation.hasIntertwiningCurvature_two_mul_min`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_two_mul_min`,
  `WeightedGraphCurvature.MappingRepresentation.satisfiesGradEst_two_mul_min_logMeanExt`
* `WeightedGraphCurvature.hypercubeGraph`, `WeightedGraphCurvature.hypercubeMappingRep`,
  `WeightedGraphCurvature.hypercubeGraph_hasIntertwiningCurvature`,
  `WeightedGraphCurvature.hypercubeGraph_satisfiesGradEst_logMeanExt`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Subsection
  `\label{subsec:mapping_rep}`, lines 731–883):
  - `\label{prop:gamma2 condition for intertwining}`:
    `MappingRepresentation.hasIntertwiningCurvature_iff_mappingRep`
  - `\label{thm:mapping}` and Remark (lines 784–786):
    `MappingRepresentation.hasIntertwiningCurvature_zero`,
    `MappingRepresentation.hasIntertwiningCurvature_of_comm_of_invol`,
    `MappingRepresentation.hasIntertwiningCurvature_two_mul_min`, and `satisfiesGradEst_*`

## Formalization notes

* In `Draft_2024_01_09_f.tex`, line 742 (`arXiv:2401.05179v1`), `\vec L \mathcal J = \mathcal J L`
  is a typographical slip for `\vec L \mathcal J = \mathcal J \vec L` (as on lines 760 and 823),
  and in the converse proof on line 760 the orthogonal-complement shift `K(1 - V V*)` is adjusted
  to `(K + D / 2)(1 - V V*)` to dominate `-L \vec\Gamma(\xi) / 2` on `(\mathrm{ran}\, V)^\perp`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179

namespace WeightedGraphCurvature

section MappingRepTheory

variable {X : Type*} [Fintype X] {G : FiniteWeightedGraph X}

namespace MappingRepresentation

/-- Pointwise orthogonality `vecΓ(V V* ξ, (1 - V V*) η)(x) = 0` on `MappingL2 M`. -/
theorem mapVecCarreDuChamp_proj_compl (M : MappingRepresentation G) (ξ η : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp (M.edgeToMap (M.edgeToMap.adjoint ξ))
      (η - M.edgeToMap (M.edgeToMap.adjoint η)) x = 0 := by
  rw [← M.vecCarreDuChamp_edgeToMap_adjoint, map_sub, M.edgeToMap_adjoint_edgeToMap, sub_self,
    FiniteWeightedGraph.vecCarreDuChamp_def]; simp

private lemma mapVecCarreDuChamp_add_left (M : MappingRepresentation G)
    (ξ₁ ξ₂ η : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp (ξ₁ + ξ₂) η x =
      M.mapVecCarreDuChamp ξ₁ η x + M.mapVecCarreDuChamp ξ₂ η x := by
  rw [mapVecCarreDuChamp_def, mapVecCarreDuChamp_def, mapVecCarreDuChamp_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun δ _ ↦ by rw [MappingL2.eval_add, star_add]; ring

private lemma mapVecCarreDuChamp_add_right (M : MappingRepresentation G)
    (ξ η₁ η₂ : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp ξ (η₁ + η₂) x =
      M.mapVecCarreDuChamp ξ η₁ x + M.mapVecCarreDuChamp ξ η₂ x := by
  rw [mapVecCarreDuChamp_def, mapVecCarreDuChamp_def, mapVecCarreDuChamp_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun δ _ ↦ by rw [MappingL2.eval_add]; ring

private lemma mapVecCarreDuChamp_smul_right (M : MappingRepresentation G) (a : ℂ)
    (ξ η : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp ξ (a • η) x = a * M.mapVecCarreDuChamp ξ η x := by
  rw [mapVecCarreDuChamp_def, mapVecCarreDuChamp_def, mul_left_comm a (1 / 2 : ℂ)]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ _ ↦ by rw [MappingL2.eval_smul]; ring

/-- Characterization of intertwining curvature lower bound `K` in terms of a mapping
representation: `G` has intertwining curvature lower bound `K` iff there exists a linear operator
`Lvec` on `MappingL2 M` such that `Lvec ∘ ∇ = ∇ ∘ L`, `Lvec ∘ J = J ∘ Lvec`, and
`(1 / 2) (vecΓ(Lvec ξ, ξ) + vecΓ(ξ, Lvec ξ) - L vecΓ(ξ)) ≥ K vecΓ(ξ)` pointwise. -/
theorem hasIntertwiningCurvature_iff_mappingRep (M : MappingRepresentation G) (K : ℝ) :
    G.HasIntertwiningCurvature K ↔
      ∃ Lvec : MappingL2 M →ₗ[ℂ] MappingL2 M,
        Lvec.comp M.mapGrad = M.mapGrad.comp G.laplacian ∧
        (∀ ξ : MappingL2 M, Lvec (M.mapInvolution ξ) = M.mapInvolution (Lvec ξ)) ∧
        ∀ (ξ : MappingL2 M) (x : X),
          K * M.mapVecCarreDuChampDiag ξ x ≤ M.mapVecCarreDuChamp₂ Lvec ξ x := by
  rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian]
  constructor
  · rintro ⟨Lb, hinter_b, hinv_b, hG2_b⟩
    let D : ℝ := ∑ z : X, (G.m z)⁻¹ * ∑ y : X, G.b z y
    let μ : ℝ := K + D / 2
    let P : MappingL2 M →ₗ[ℂ] MappingL2 M := M.edgeToMap.comp M.edgeToMap.adjoint
    let Lc : MappingL2 M →ₗ[ℂ] MappingL2 M :=
      (M.edgeToMap.comp (Lb.comp M.edgeToMap.adjoint)) + ((μ : ℂ) • (LinearMap.id - P))
    refine ⟨Lc, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun f ↦ ?_
      change M.edgeToMap (Lb (M.edgeToMap.adjoint (M.mapGrad f))) +
          (μ : ℂ) • (M.mapGrad f - M.edgeToMap (M.edgeToMap.adjoint (M.mapGrad f))) =
        M.mapGrad (G.laplacian f)
      rw [← M.edgeToMap_grad, M.edgeToMap_adjoint_edgeToMap, sub_self, smul_zero, add_zero,
        show Lb (G.grad f) = G.grad (G.laplacian f) from LinearMap.congr_fun hinter_b f,
        M.edgeToMap_grad]
    · intro ξ
      change M.edgeToMap (Lb (M.edgeToMap.adjoint (M.mapInvolution ξ))) +
          (μ : ℂ) • (M.mapInvolution ξ -
            M.edgeToMap (M.edgeToMap.adjoint (M.mapInvolution ξ))) =
        M.mapInvolution (M.edgeToMap (Lb (M.edgeToMap.adjoint ξ)) +
          (μ : ℂ) • (ξ - M.edgeToMap (M.edgeToMap.adjoint ξ)))
      rw [M.edgeToMap_adjoint_mapInvolution, hinv_b, M.edgeToMap_edgeInvolution,
        M.edgeToMap_edgeInvolution, map_add, map_smulₛₗ, map_sub, Complex.conj_ofReal]
    · intro ξ x
      let ξ₁ : MappingL2 M := P ξ
      let ξ₂ : MappingL2 M := ξ - P ξ
      have hξ : ξ = ξ₁ + ξ₂ := (add_sub_cancel _ _).symm
      have horth : ∀ z : X, M.mapVecCarreDuChamp ξ₁ ξ₂ z = 0 := fun z ↦
        M.mapVecCarreDuChamp_proj_compl ξ ξ z
      have horth' : ∀ z : X, M.mapVecCarreDuChamp ξ₂ ξ₁ z = 0 := fun z ↦ by
        rw [M.mapVecCarreDuChamp_conj_symm, horth z, star_zero]
      have hdiag : ∀ z : X,
          M.mapVecCarreDuChampDiag ξ z =
            M.mapVecCarreDuChampDiag ξ₁ z + M.mapVecCarreDuChampDiag ξ₂ z := fun z ↦ by
        rw [← Complex.ofReal_inj, Complex.ofReal_add, M.ofReal_mapVecCarreDuChampDiag,
          M.ofReal_mapVecCarreDuChampDiag, M.ofReal_mapVecCarreDuChampDiag]
        conv_lhs => rw [hξ]
        rw [M.mapVecCarreDuChamp_add_left, M.mapVecCarreDuChamp_add_right,
          M.mapVecCarreDuChamp_add_right, horth z, horth' z, add_zero, zero_add]
      have hLc1 : Lc ξ₁ = M.edgeToMap (Lb (M.edgeToMap.adjoint ξ)) := by
        change M.edgeToMap (Lb (M.edgeToMap.adjoint (M.edgeToMap (M.edgeToMap.adjoint ξ)))) +
            (μ : ℂ) • (M.edgeToMap (M.edgeToMap.adjoint ξ) -
              M.edgeToMap (M.edgeToMap.adjoint (M.edgeToMap (M.edgeToMap.adjoint ξ)))) = _
        rw [M.edgeToMap_adjoint_edgeToMap, sub_self, smul_zero, add_zero]
      have hLc2 : Lc ξ₂ = (μ : ℂ) • ξ₂ := by
        change M.edgeToMap (Lb (M.edgeToMap.adjoint (ξ - M.edgeToMap (M.edgeToMap.adjoint ξ)))) +
            (μ : ℂ) • ((ξ - M.edgeToMap (M.edgeToMap.adjoint ξ)) -
              M.edgeToMap (M.edgeToMap.adjoint (ξ - M.edgeToMap (M.edgeToMap.adjoint ξ)))) = _
        rw [map_sub, M.edgeToMap_adjoint_edgeToMap, sub_self, map_zero, map_zero, zero_add,
          sub_zero]; rfl
      have hcross1 : M.mapVecCarreDuChamp ξ₁ (Lc ξ₂) x = 0 := by
        rw [hLc2, M.mapVecCarreDuChamp_smul_right, horth x, mul_zero]
      have hcross2 : M.mapVecCarreDuChamp ξ₂ (Lc ξ₁) x = 0 := by
        rw [M.mapVecCarreDuChamp_conj_symm, hLc1, ← M.vecCarreDuChamp_edgeToMap_adjoint]
        change star (G.vecCarreDuChamp _ (M.edgeToMap.adjoint
          (ξ - M.edgeToMap (M.edgeToMap.adjoint ξ))) x) = 0
        rw [map_sub, M.edgeToMap_adjoint_edgeToMap, sub_self,
          FiniteWeightedGraph.vecCarreDuChamp_def]; simp
      have hΓsplit : (M.mapVecCarreDuChamp ξ (Lc ξ) x).re =
          (G.vecCarreDuChamp (M.edgeToMap.adjoint ξ) (Lb (M.edgeToMap.adjoint ξ)) x).re +
            μ * M.mapVecCarreDuChampDiag ξ₂ x := by
        conv_lhs => rw [hξ, map_add, M.mapVecCarreDuChamp_add_left,
          M.mapVecCarreDuChamp_add_right, M.mapVecCarreDuChamp_add_right, hcross1, hcross2]
        rw [add_zero, zero_add, Complex.add_re, hLc1, hLc2,
          M.mapVecCarreDuChamp_smul_right, ← M.ofReal_mapVecCarreDuChampDiag,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [ξ₁, P]; rw [M.mapVecCarreDuChamp_edgeToMap]
      have hLsplit : G.laplacianReal (M.mapVecCarreDuChampDiag ξ) x =
          G.laplacianReal (G.vecCarreDuChampDiag (M.edgeToMap.adjoint ξ)) x +
            G.laplacianReal (M.mapVecCarreDuChampDiag ξ₂) x := by
        have h1 : M.mapVecCarreDuChampDiag ξ₁ =
            G.vecCarreDuChampDiag (M.edgeToMap.adjoint ξ) :=
          funext fun z ↦ M.mapVecCarreDuChampDiag_edgeToMap _ z
        rw [show M.mapVecCarreDuChampDiag ξ =
            fun z ↦ G.vecCarreDuChampDiag (M.edgeToMap.adjoint ξ) z +
              M.mapVecCarreDuChampDiag ξ₂ z from funext fun z ↦ by rw [hdiag z, h1]]
        simp only [FiniteWeightedGraph.laplacianReal_def]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hL2_le : G.laplacianReal (M.mapVecCarreDuChampDiag ξ₂) x ≤
          D * M.mapVecCarreDuChampDiag ξ₂ x := by
        rw [FiniteWeightedGraph.laplacianReal_def]
        have hstep1 : (G.m x)⁻¹ * ∑ y : X, G.b x y *
              (M.mapVecCarreDuChampDiag ξ₂ x - M.mapVecCarreDuChampDiag ξ₂ y) ≤
            (G.m x)⁻¹ * ∑ y : X, G.b x y * M.mapVecCarreDuChampDiag ξ₂ x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ by
            nlinarith [G.b_nonneg x y, M.mapVecCarreDuChampDiag_nonneg ξ₂ y])
            (inv_nonneg.mpr (G.m_nonneg x))
        have hstep2 : (G.m x)⁻¹ * ∑ y : X, G.b x y * M.mapVecCarreDuChampDiag ξ₂ x =
            ((G.m x)⁻¹ * ∑ y : X, G.b x y) * M.mapVecCarreDuChampDiag ξ₂ x := by
          rw [← Finset.sum_mul, mul_assoc]
        have hD : (G.m x)⁻¹ * ∑ y : X, G.b x y ≤ D :=
          Finset.single_le_sum (fun z _ ↦ mul_nonneg (inv_nonneg.mpr (G.m_nonneg z))
            (Finset.sum_nonneg fun y _ ↦ G.b_nonneg z y)) (Finset.mem_univ x)
        exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_right hD
          (M.mapVecCarreDuChampDiag_nonneg ξ₂ x)))
      have hb1 := hG2_b (M.edgeToMap.adjoint ξ) x
      rw [G.vecCarreDuChamp₂_eq] at hb1
      have hdiag1 : M.mapVecCarreDuChampDiag ξ₁ x =
          G.vecCarreDuChampDiag (M.edgeToMap.adjoint ξ) x :=
        M.mapVecCarreDuChampDiag_edgeToMap _ x
      rw [M.mapVecCarreDuChamp₂_eq, hΓsplit, hLsplit, hdiag x, hdiag1]
      dsimp [μ]; linarith
  · rintro ⟨Lc, hinter_c, hinv_c, hG2_c⟩
    let Lb : EdgeL2 G →ₗ[ℂ] EdgeL2 G := M.edgeToMap.adjoint.comp (Lc.comp M.edgeToMap)
    refine ⟨Lb, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun f ↦ ?_
      change M.edgeToMap.adjoint (Lc (M.edgeToMap (G.grad f))) = G.grad (G.laplacian f)
      rw [M.edgeToMap_grad,
        show Lc (M.mapGrad f) = M.mapGrad (G.laplacian f) from LinearMap.congr_fun hinter_c f,
        ← M.edgeToMap_grad, M.edgeToMap_adjoint_edgeToMap]
    · intro ξ
      change M.edgeToMap.adjoint (Lc (M.edgeToMap (G.edgeInvolution ξ))) =
        G.edgeInvolution (M.edgeToMap.adjoint (Lc (M.edgeToMap ξ)))
      rw [M.edgeToMap_edgeInvolution, hinv_c, M.edgeToMap_adjoint_mapInvolution]
    · intro ξ x
      have hc := hG2_c (M.edgeToMap ξ) x
      rw [M.mapVecCarreDuChamp₂_eq, M.mapVecCarreDuChampDiag_edgeToMap] at hc
      have hΓeq : G.vecCarreDuChamp ξ (Lb ξ) x =
          M.mapVecCarreDuChamp (M.edgeToMap ξ) (Lc (M.edgeToMap ξ)) x :=
        M.vecCarreDuChamp_edgeToMap_adjoint ξ (Lc (M.edgeToMap ξ)) x
      have hLdiag : G.laplacianReal (M.mapVecCarreDuChampDiag (M.edgeToMap ξ)) x =
          G.laplacianReal (G.vecCarreDuChampDiag ξ) x := by
        congr 1; ext z; exact M.mapVecCarreDuChampDiag_edgeToMap ξ z
      rw [G.vecCarreDuChamp₂_eq]; rwa [hΓeq, ← hLdiag]

/-! ### Curvature bounds for commuting mapping representations -/

/-- The canonical lift `(Lvec ξ)(x, δ) = ∑_{γ ∈ Γ} c(x, γ) (ξ(x, δ) - ξ(γ x, δ))` on
`MappingL2 M` under translation-invariance `c(γ x, δ) = c(x, δ)`. -/
noncomputable def liftLaplacian (M : MappingRepresentation G) :
    MappingL2 M →ₗ[ℂ] MappingL2 M where
  toFun ξ := ⟨fun p ↦ ∑ γ : M.maps, (M.c p.1.1 γ : ℂ) * (ξ.eval p.1.1 p.1.2 -
    ξ.eval (γ.1 p.1.1) p.1.2)⟩
  map_add' ξ η := MappingL2.ext fun p ↦ by
    change (∑ γ : M.maps, (M.c p.1.1 γ : ℂ) *
        ((ξ + η).eval p.1.1 p.1.2 - (ξ + η).eval (γ.1 p.1.1) p.1.2)) =
      (∑ γ : M.maps, (M.c p.1.1 γ : ℂ) * (ξ.eval p.1.1 p.1.2 - ξ.eval (γ.1 p.1.1) p.1.2)) +
      (∑ γ : M.maps, (M.c p.1.1 γ : ℂ) * (η.eval p.1.1 p.1.2 - η.eval (γ.1 p.1.1) p.1.2))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp only [MappingL2.eval_add]; ring
  map_smul' a ξ := MappingL2.ext fun p ↦ by
    change (∑ γ : M.maps, (M.c p.1.1 γ : ℂ) *
        ((a • ξ).eval p.1.1 p.1.2 - (a • ξ).eval (γ.1 p.1.1) p.1.2)) =
      a * ∑ γ : M.maps, (M.c p.1.1 γ : ℂ) * (ξ.eval p.1.1 p.1.2 - ξ.eval (γ.1 p.1.1) p.1.2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp only [MappingL2.eval_smul]; ring

private lemma liftLaplacian_intertwines (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ) :
    M.liftLaplacian.comp M.mapGrad = M.mapGrad.comp G.laplacian := by
  refine LinearMap.ext fun f ↦ MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
  change (∑ γ : M.maps, (M.c x γ : ℂ) * ((M.mapGrad f).eval x δ - (M.mapGrad f).eval (γ.1 x) δ)) =
    G.laplacian f x - G.laplacian f (δ.1 x)
  rw [M.laplacian_eq f x, M.laplacian_eq f (δ.1 x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hc' : 0 < M.c (γ.1 x) δ := by rwa [hinv_c x γ δ]
  rw [M.mapGrad_eval_of_pos f hc, M.mapGrad_eval_of_pos f hc', hinv_c x δ γ,
    dirGrad_apply, dirGrad_apply, dirGrad_apply, dirGrad_apply,
    show γ.1 (δ.1 x) = δ.1 (γ.1 x) from (congrFun (hcomm δ γ) x).symm]
  ring

private lemma liftLaplacian_comm_involution (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ) (ξ : MappingL2 M) :
    M.liftLaplacian (M.mapInvolution ξ) = M.mapInvolution (M.liftLaplacian ξ) := by
  refine MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
  change (∑ γ : M.maps, (M.c x γ : ℂ) *
      ((M.mapInvolution ξ).eval x δ - (M.mapInvolution ξ).eval (γ.1 x) δ)) =
    -star (∑ γ : M.maps, (M.c (δ.1 x) γ : ℂ) *
      (ξ.eval (δ.1 x) (M.inv δ) - ξ.eval (γ.1 (δ.1 x)) (M.inv δ)))
  rw [Complex.star_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hc' : 0 < M.c (γ.1 x) δ := by rwa [hinv_c x γ δ]
  rw [M.mapInvolution_eval_of_pos ξ hc, M.mapInvolution_eval_of_pos ξ hc', hinv_c x δ γ,
    show γ.1 (δ.1 x) = δ.1 (γ.1 x) from (congrFun (hcomm δ γ) x).symm]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.star_def]; ring

private lemma liftLaplacian_gamma2_eq (M : MappingRepresentation G)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (ξ : MappingL2 M) (x : X) :
    2 * M.mapVecCarreDuChamp₂ M.liftLaplacian ξ x =
      (1 / 2 : ℝ) * ∑ δ : M.maps, ∑ γ : M.maps,
        ‖ξ.eval (γ.1 x) δ - ξ.eval x δ‖ ^ 2 * (M.c x γ * M.c x δ) := by
  have hre : (M.mapVecCarreDuChamp ξ (M.liftLaplacian ξ) x).re =
      (1 / 2 : ℝ) * ∑ δ : M.maps, ∑ γ : M.maps, M.c x δ * M.c x γ *
        (‖ξ.eval x δ‖ ^ 2 - (star (ξ.eval x δ) * ξ.eval (γ.1 x) δ).re) := by
    rw [mapVecCarreDuChamp_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    by_cases hc : 0 < M.c x δ
    · rw [MappingL2.eval_of_pos (M.liftLaplacian ξ) hc]
      change ((M.c x δ : ℂ) * star (ξ.eval x δ) * ∑ γ : M.maps, (M.c x γ : ℂ) *
          (ξ.eval x δ - ξ.eval (γ.1 x) δ)).re = _
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [show (M.c x δ : ℂ) * star (ξ.eval x δ) *
            ((M.c x γ : ℂ) * (ξ.eval x δ - ξ.eval (γ.1 x) δ)) =
          ((M.c x δ * M.c x γ : ℝ) : ℂ) *
            (star (ξ.eval x δ) * ξ.eval x δ - star (ξ.eval x δ) * ξ.eval (γ.1 x) δ) by
        push_cast; ring, Complex.re_ofReal_mul, Complex.sub_re,
        show star (ξ.eval x δ) * ξ.eval x δ = (‖ξ.eval x δ‖ ^ 2 : ℂ) from Complex.conj_mul' _,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp [M.c_eq_zero_of_not_pos hc]
  have hLG : G.laplacianReal (M.mapVecCarreDuChampDiag ξ) x =
      (1 / 2 : ℝ) * ∑ δ : M.maps, ∑ γ : M.maps,
        M.c x δ * M.c x γ * (‖ξ.eval x δ‖ ^ 2 - ‖ξ.eval (γ.1 x) δ‖ ^ 2) := by
    rw [M.laplacianReal_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [mapVecCarreDuChampDiag_def, mapVecCarreDuChampDiag_def, ← mul_sub,
      ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [hinv_c x γ δ]; ring
  have hcombine : ∀ (a b : M.maps → M.maps → ℝ),
      2 * ((1 / 2 : ℝ) * (∑ δ, ∑ γ, a δ γ) - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ δ, ∑ γ, b δ γ)) =
        (1 / 2 : ℝ) * ∑ δ, ∑ γ, (2 * a δ γ - b δ γ) := fun a b ↦ by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [M.mapVecCarreDuChamp₂_eq, hre, hLG, hcombine]
  congr 1; refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  have hnorm : ‖ξ.eval (γ.1 x) δ - ξ.eval x δ‖ ^ 2 =
      ‖ξ.eval x δ‖ ^ 2 + ‖ξ.eval (γ.1 x) δ‖ ^ 2 -
        2 * (star (ξ.eval x δ) * ξ.eval (γ.1 x) δ).re := by
    have ha := Complex.normSq_eq_norm_sq (ξ.eval (γ.1 x) δ)
    have hb := Complex.normSq_eq_norm_sq (ξ.eval x δ)
    have hab := Complex.normSq_eq_norm_sq (ξ.eval (γ.1 x) δ - ξ.eval x δ)
    rw [← hab, ← ha, ← hb, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm]; ring

/-- Nonnegative intertwining curvature for a commuting, translation-invariant mapping
representation: if `δ ∘ γ = γ ∘ δ` and `c(δ x, γ) = c(x, γ)` for all `x, δ, γ`, then `G` has
intertwining curvature lower bound `0`. -/
theorem hasIntertwiningCurvature_zero (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ) :
    G.HasIntertwiningCurvature 0 := by
  rw [M.hasIntertwiningCurvature_iff_mappingRep]
  refine ⟨M.liftLaplacian, M.liftLaplacian_intertwines hcomm hinv_c,
    M.liftLaplacian_comm_involution hcomm hinv_c, fun ξ x ↦ ?_⟩
  rw [zero_mul]
  have h2 := M.liftLaplacian_gamma2_eq hinv_c ξ x
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ δ : M.maps, ∑ γ : M.maps,
      ‖ξ.eval (γ.1 x) δ - ξ.eval x δ‖ ^ 2 * (M.c x γ * M.c x δ) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun δ _ ↦ Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (M.c_nonneg x γ) (M.c_nonneg x δ)))
  linarith

/-- Positive intertwining curvature bound under commuting involutive mapping representations:
if `δ ∘ γ = γ ∘ δ`, `c(δ x, γ) = c(x, γ)`, `δ ∘ δ = id`, and `0 ≤ K ≤ 2 c(x, δ)` whenever
`c(x, δ) > 0`, then `G` has intertwining curvature lower bound `K`. -/
theorem hasIntertwiningCurvature_of_comm_of_invol (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ (x : X) (δ : M.maps), 0 < M.c x δ → K ≤ 2 * M.c x δ) :
    G.HasIntertwiningCurvature K := by
  rw [M.hasIntertwiningCurvature_iff_mappingRep]
  let symPart : MappingL2 M →ₗ[ℂ] MappingL2 M :=
    { toFun := fun ξ ↦ ⟨fun p ↦ (1 / 2 : ℂ) * (ξ.eval p.1.1 p.1.2 +
        ξ.eval (p.1.2.1 p.1.1) p.1.2)⟩,
      map_add' := fun ξ η ↦ MappingL2.ext fun p ↦ by
        change (1 / 2 : ℂ) * ((ξ + η).eval p.1.1 p.1.2 + (ξ + η).eval (p.1.2.1 p.1.1) p.1.2) =
          (1 / 2 : ℂ) * (ξ.eval p.1.1 p.1.2 + ξ.eval (p.1.2.1 p.1.1) p.1.2) +
          (1 / 2 : ℂ) * (η.eval p.1.1 p.1.2 + η.eval (p.1.2.1 p.1.1) p.1.2)
        simp only [MappingL2.eval_add]; ring,
      map_smul' := fun a ξ ↦ MappingL2.ext fun p ↦ by
        change (1 / 2 : ℂ) * ((a • ξ).eval p.1.1 p.1.2 + (a • ξ).eval (p.1.2.1 p.1.1) p.1.2) =
          a * ((1 / 2 : ℂ) * (ξ.eval p.1.1 p.1.2 + ξ.eval (p.1.2.1 p.1.1) p.1.2))
        simp only [MappingL2.eval_smul]; ring }
  let LvecK : MappingL2 M →ₗ[ℂ] MappingL2 M := M.liftLaplacian + ((2 * K : ℝ) : ℂ) • symPart
  refine ⟨LvecK, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f ↦ ?_
    have hsym0 : symPart (M.mapGrad f) = 0 := by
      refine MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
      have hc' : 0 < M.c (δ.1 x) δ := by rwa [hinv_c x δ δ]
      change (1 / 2 : ℂ) * ((M.mapGrad f).eval x δ + (M.mapGrad f).eval (δ.1 x) δ) = 0
      rw [M.mapGrad_eval_of_pos f hc, M.mapGrad_eval_of_pos f hc', dirGrad_apply, dirGrad_apply,
        show δ.1 (δ.1 x) = x from congrFun (hinvol δ) x]; ring
    change M.liftLaplacian (M.mapGrad f) + ((2 * K : ℝ) : ℂ) • symPart (M.mapGrad f) =
      M.mapGrad (G.laplacian f)
    rw [hsym0, smul_zero, add_zero, ← LinearMap.comp_apply,
      M.liftLaplacian_intertwines hcomm hinv_c, LinearMap.comp_apply]
  · intro ξ
    have hsym_inv : symPart (M.mapInvolution ξ) = M.mapInvolution (symPart ξ) := by
      refine MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
      have hc' : 0 < M.c (δ.1 x) δ := by rwa [hinv_c x δ δ]
      change (1 / 2 : ℂ) * ((M.mapInvolution ξ).eval x δ + (M.mapInvolution ξ).eval (δ.1 x) δ) =
        -star ((1 / 2 : ℂ) * (ξ.eval (δ.1 x) (M.inv δ) +
          ξ.eval ((M.inv δ).1 (δ.1 x)) (M.inv δ)))
      rw [M.mapInvolution_eval_of_pos ξ hc, M.mapInvolution_eval_of_pos ξ hc',
        show δ.1 (δ.1 x) = x from congrFun (hinvol δ) x, M.inv_apply δ x hc,
        Complex.star_def, map_mul, map_add,
        show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by simp only [one_div, map_inv₀, map_ofNat]]
      ring
    change M.liftLaplacian (M.mapInvolution ξ) + ((2 * K : ℝ) : ℂ) • symPart (M.mapInvolution ξ) =
      M.mapInvolution (M.liftLaplacian ξ + ((2 * K : ℝ) : ℂ) • symPart ξ)
    rw [M.liftLaplacian_comm_involution hcomm hinv_c ξ, hsym_inv, map_add, map_smulₛₗ,
      Complex.conj_ofReal]
  · intro ξ x
    let ζ : MappingL2 M := symPart ξ
    let η : MappingL2 M := ξ - ζ
    have hξ : ξ = η + ζ := (sub_add_cancel ξ ζ).symm
    have hη_eval : ∀ (δ : M.maps), 0 < M.c x δ →
        η.eval x δ = (1 / 2 : ℂ) * (ξ.eval x δ - ξ.eval (δ.1 x) δ) := fun δ hc ↦ by
      rw [MappingL2.eval_sub, MappingL2.eval_of_pos ζ hc]
      change ξ.eval x δ - (1 / 2 : ℂ) * (ξ.eval x δ + ξ.eval (δ.1 x) δ) = _; ring
    have hdiag_split : M.mapVecCarreDuChampDiag ξ x =
        M.mapVecCarreDuChampDiag η x + 2 * (M.mapVecCarreDuChamp ζ η x).re +
          M.mapVecCarreDuChampDiag ζ x := by
      have hC : (M.mapVecCarreDuChampDiag ξ x : ℂ) =
          (M.mapVecCarreDuChampDiag η x : ℂ) +
            (M.mapVecCarreDuChamp η ζ x + M.mapVecCarreDuChamp ζ η x) +
            (M.mapVecCarreDuChampDiag ζ x : ℂ) := by
        rw [M.ofReal_mapVecCarreDuChampDiag, M.ofReal_mapVecCarreDuChampDiag,
          M.ofReal_mapVecCarreDuChampDiag]
        conv_lhs => rw [hξ]
        rw [M.mapVecCarreDuChamp_add_left, M.mapVecCarreDuChamp_add_right,
          M.mapVecCarreDuChamp_add_right]; ring
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_re, M.mapVecCarreDuChamp_conj_symm ζ η x,
        Complex.star_def, Complex.conj_re] at hre
      linarith
    have hζξ_re : (M.mapVecCarreDuChamp ζ ξ x).re =
        (M.mapVecCarreDuChamp ζ η x).re + M.mapVecCarreDuChampDiag ζ x := by
      conv_lhs => rw [hξ, M.mapVecCarreDuChamp_add_right]
      rw [Complex.add_re, ← M.ofReal_mapVecCarreDuChampDiag, Complex.ofReal_re]
    have hG2_split : 2 * M.mapVecCarreDuChamp₂ LvecK ξ x =
        2 * M.mapVecCarreDuChamp₂ M.liftLaplacian ξ x +
          4 * K * (M.mapVecCarreDuChamp ζ ξ x).re := by
      rw [M.mapVecCarreDuChamp₂_eq, M.mapVecCarreDuChamp₂_eq]
      change 2 * ((M.mapVecCarreDuChamp ξ (M.liftLaplacian ξ + ((2 * K : ℝ) : ℂ) • ζ) x).re - _) =
        _
      rw [M.mapVecCarreDuChamp_add_right, M.mapVecCarreDuChamp_smul_right,
        Complex.add_re, Complex.re_ofReal_mul, M.mapVecCarreDuChamp_conj_symm ζ ξ x,
        Complex.star_def, Complex.conj_re]; ring
    have hdiag_ge : 2 * K * M.mapVecCarreDuChampDiag η x ≤
        2 * M.mapVecCarreDuChamp₂ M.liftLaplacian ξ x := by
      rw [M.liftLaplacian_gamma2_eq hinv_c ξ x, mapVecCarreDuChampDiag_def,
        show 2 * K * ((1 / 2 : ℝ) * ∑ δ : M.maps, M.c x δ * ‖η.eval x δ‖ ^ 2) =
          ∑ δ : M.maps, K * M.c x δ * ‖η.eval x δ‖ ^ 2 by
          rw [← mul_assoc, show 2 * K * (1 / 2 : ℝ) = K by ring, Finset.mul_sum]
          exact Finset.sum_congr rfl fun δ _ ↦ by ring, Finset.mul_sum]
      refine Finset.sum_le_sum fun δ _ ↦ ?_
      have hsingle : (1 / 2 : ℝ) * (‖ξ.eval (δ.1 x) δ - ξ.eval x δ‖ ^ 2 * (M.c x δ * M.c x δ)) ≤
          (1 / 2 : ℝ) * ∑ γ : M.maps,
            ‖ξ.eval (γ.1 x) δ - ξ.eval x δ‖ ^ 2 * (M.c x γ * M.c x δ) :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun γ : M.maps ↦ ‖ξ.eval (γ.1 x) δ - ξ.eval x δ‖ ^ 2 * (M.c x γ * M.c x δ))
          (fun γ _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (M.c_nonneg x γ) (M.c_nonneg x δ)))
          (Finset.mem_univ δ)) (by norm_num)
      refine le_trans ?_ hsingle
      by_cases hc : 0 < M.c x δ
      · have hnorm_eq : ‖η.eval x δ‖ ^ 2 = (1 / 4 : ℝ) * ‖ξ.eval (δ.1 x) δ - ξ.eval x δ‖ ^ 2 := by
          rw [hη_eval δ hc, norm_mul, norm_sub_rev (ξ.eval (δ.1 x) δ), mul_pow,
            show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num]
        rw [hnorm_eq]
        have h1 : K * M.c x δ ≤ 2 * M.c x δ * M.c x δ :=
          mul_le_mul_of_nonneg_right (hK x δ hc) hc.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ξ.eval (δ.1 x) δ - ξ.eval x δ‖)
        linarith
      · simp [M.c_eq_zero_of_not_pos hc]
    nlinarith [mul_nonneg hK0 (M.mapVecCarreDuChampDiag_nonneg ζ x), hG2_split, hζξ_re,
      hdiag_split, hdiag_ge]

/-- Positive intertwining curvature lower bound `K = 2 * min {c(x, δ) : c(x, δ) > 0}` for a
commuting involutive mapping representation with at least one positive rate. -/
theorem hasIntertwiningCurvature_two_mul_min (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    (hpos : ((Finset.univ : Finset (X × M.maps)).filter (fun p ↦ 0 < M.c p.1 p.2)).Nonempty) :
    G.HasIntertwiningCurvature
      (2 * ((Finset.univ : Finset (X × M.maps)).filter
        (fun p ↦ 0 < M.c p.1 p.2)).inf' hpos (fun p ↦ M.c p.1 p.2)) := by
  refine M.hasIntertwiningCurvature_of_comm_of_invol hcomm hinv_c hinvol ?_ ?_
  · refine mul_nonneg zero_le_two ?_
    rw [Finset.le_inf'_iff]; intro p hp; exact (Finset.mem_filter.mp hp).2.le
  · intro x δ hc
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (f := fun p : X × M.maps ↦ M.c p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, δ), hc⟩)) zero_le_two

/-- Operator-mean gradient estimate `GE_Λ(0, ∞)` (Remark after `thm:mapping`) for a commuting,
translation-invariant mapping representation. -/
theorem satisfiesGradEst_zero (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    G.SatisfiesGradEst Λ 0 :=
  (M.hasIntertwiningCurvature_zero hcomm hinv_c).satisfiesGradEst hΛ

/-- Entropic gradient estimate `GE_log(0, ∞)` (Remark after `thm:mapping`) for a commuting,
translation-invariant mapping representation. -/
theorem satisfiesGradEst_zero_logMeanExt (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ) :
    G.SatisfiesGradEst Real.logMeanExt 0 :=
  (M.hasIntertwiningCurvature_zero hcomm hinv_c).satisfiesGradEst_logMeanExt

/-- Operator-mean gradient estimate `GE_Λ(K, ∞)` for a commuting involutive mapping
representation. -/
theorem satisfiesGradEst_of_comm_of_invol (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ (x : X) (δ : M.maps), 0 < M.c x δ → K ≤ 2 * M.c x δ)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    G.SatisfiesGradEst Λ K :=
  (M.hasIntertwiningCurvature_of_comm_of_invol hcomm hinv_c hinvol hK0 hK).satisfiesGradEst hΛ

/-- Entropic gradient estimate `GE_log(K, ∞)` for a commuting involutive mapping
representation. -/
theorem satisfiesGradEst_of_comm_of_invol_logMeanExt (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ (x : X) (δ : M.maps), 0 < M.c x δ → K ≤ 2 * M.c x δ) :
    G.SatisfiesGradEst Real.logMeanExt K :=
  (M.hasIntertwiningCurvature_of_comm_of_invol
    hcomm hinv_c hinvol hK0 hK).satisfiesGradEst_logMeanExt

/-- Positive operator-mean gradient estimate `GE_Λ(2 min c, ∞)` for a commuting involutive mapping
representation. -/
theorem satisfiesGradEst_two_mul_min (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    (hpos : ((Finset.univ : Finset (X × M.maps)).filter (fun p ↦ 0 < M.c p.1 p.2)).Nonempty)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    G.SatisfiesGradEst Λ
      (2 * ((Finset.univ : Finset (X × M.maps)).filter
        (fun p ↦ 0 < M.c p.1 p.2)).inf' hpos (fun p ↦ M.c p.1 p.2)) :=
  (M.hasIntertwiningCurvature_two_mul_min hcomm hinv_c hinvol hpos).satisfiesGradEst hΛ

/-- Positive entropic gradient estimate `GE_log(2 min c, ∞)` (Erbar–Maas Proposition 5.4) for a
commuting involutive mapping representation. -/
theorem satisfiesGradEst_two_mul_min_logMeanExt (M : MappingRepresentation G)
    (hcomm : ∀ δ γ : M.maps, δ.1 ∘ γ.1 = γ.1 ∘ δ.1)
    (hinv_c : ∀ (x : X) (δ γ : M.maps), M.c (δ.1 x) γ = M.c x γ)
    (hinvol : ∀ δ : M.maps, δ.1 ∘ δ.1 = id)
    (hpos : ((Finset.univ : Finset (X × M.maps)).filter (fun p ↦ 0 < M.c p.1 p.2)).Nonempty) :
    G.SatisfiesGradEst Real.logMeanExt
      (2 * ((Finset.univ : Finset (X × M.maps)).filter
        (fun p ↦ 0 < M.c p.1 p.2)).inf' hpos (fun p ↦ M.c p.1 p.2)) :=
  (M.hasIntertwiningCurvature_two_mul_min hcomm hinv_c hinvol hpos).satisfiesGradEst_logMeanExt

end MappingRepresentation

end MappingRepTheory

/-! ### Non-vacuity witness: discrete hypercube `{0, 1}^d` -/

section HypercubeWitness

/-- Coordinate-flip map `δ_i(x) = update x i (!x i)` on the `d`-dimensional hypercube. -/
def hypercubeFlip {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i (!x i)

theorem hypercubeFlip_invol {d : ℕ} (i : Fin d) : hypercubeFlip i ∘ hypercubeFlip i = id := by
  funext x j; by_cases h : j = i
  · subst h; simp [hypercubeFlip]
  · simp [hypercubeFlip, h]

theorem hypercubeFlip_invol_apply {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    hypercubeFlip i (hypercubeFlip i x) = x :=
  congrFun (hypercubeFlip_invol i) x

theorem hypercubeFlip_comm {d : ℕ} (i j : Fin d) :
    hypercubeFlip i ∘ hypercubeFlip j = hypercubeFlip j ∘ hypercubeFlip i := by
  funext x k; by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [hypercubeFlip, hj]
  · subst hj; simp [hypercubeFlip, hi]
  · simp [hypercubeFlip, hi, hj]

theorem hypercubeFlip_injective {d : ℕ} : Function.Injective (hypercubeFlip (d := d)) := by
  intro i j hij; by_contra hne
  have h := congrFun (congrFun hij (fun _ ↦ false)) i; simp [hypercubeFlip, hne] at h

/-- The `d`-dimensional discrete hypercube graph on `Fin d → Bool` with Hamming-distance-1 edges
of weight `1` and uniform vertex measure `1`. -/
noncomputable def hypercubeGraph (d : ℕ) : FiniteWeightedGraph (Fin d → Bool) where
  b x y := if ∃ i : Fin d, y = hypercubeFlip i x then 1 else 0
  m _ := 1
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm x y := by
    congr 1; apply propext; constructor <;>
    · rintro ⟨i, rfl⟩; exact ⟨i, (hypercubeFlip_invol_apply i _).symm⟩
  b_diag x := by
    suffices h : ¬ ∃ i : Fin d, x = hypercubeFlip i x by simp [h]
    rintro ⟨i, hi⟩; have hxi := congrFun hi i; simp [hypercubeFlip] at hxi
  m_pos _ := zero_lt_one

/-- Canonical mapping representation of `hypercubeGraph d` by coordinate flips with unit rates. -/
noncomputable def hypercubeMappingRep (d : ℕ) : MappingRepresentation (hypercubeGraph d) where
  maps := Finset.univ.image (hypercubeFlip (d := d))
  c _ _ := 1
  inv δ := δ
  c_nonneg _ _ := zero_le_one
  laplacian_eq f x := by
    classical
    have hb : ∀ y, (hypercubeGraph d).b x y =
        if ∃ i : Fin d, y = hypercubeFlip i x then 1 else 0 := fun _ ↦ rfl
    have hm : (hypercubeGraph d).m x = 1 := rfl
    rw [FiniteWeightedGraph.laplacian_apply, hm, Complex.ofReal_one, inv_one, one_mul]
    simp_rw [hb, dirGrad_apply, one_mul]
    have hsum : (∑ δ : ↥(Finset.univ.image (hypercubeFlip (d := d))), (f x - f (δ.1 x))) =
        ∑ i : Fin d, (f x - f (hypercubeFlip i x)) := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_bij (fun δ _ ↦ (Finset.mem_image.mp δ.2).choose)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun δ₁ _ δ₂ _ hEq ↦ Subtype.ext <| by
          rw [← (Finset.mem_image.mp δ₁.2).choose_spec.2,
            ← (Finset.mem_image.mp δ₂.2).choose_spec.2, hEq])
        (fun i _ ↦ ⟨⟨hypercubeFlip i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
          Finset.mem_attach _ _, hypercubeFlip_injective (Finset.mem_image.mp
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))).choose_spec.2⟩)
        (fun δ _ ↦ by rw [(Finset.mem_image.mp δ.2).choose_spec.2])
    rw [hsum]
    have hinj : ∀ i j : Fin d, hypercubeFlip i x = hypercubeFlip j x → i = j := by
      intro i j hij; by_contra hne
      have hk := congrFun hij i; simp [hypercubeFlip, hne] at hk
    simp_rw [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
      one_mul, zero_mul, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ ↦ hypercubeFlip i x)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
      (fun i _ j _ hij ↦ hinj i j hij)
      (fun y hy ↦ by
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hy).2; exact ⟨i, Finset.mem_univ i, rfl⟩)
      (fun _ _ ↦ rfl)
  inv_apply δ x _ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp δ.2; rw [← hi]; exact hypercubeFlip_invol_apply i x
  inv_unique δ γ hγ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp δ.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp γ.2
    have h0 := hγ (fun _ ↦ false) zero_lt_one; rw [← hi, ← hj] at h0
    have hij : j = i := by
      by_contra hne
      have hk := congrFun h0 i; simp [hypercubeFlip, Ne.symm hne] at hk
    exact Subtype.ext (by rw [← hi, ← hj, hij])
  detailed_balance F := by
    have hm : ∀ x, (hypercubeGraph d).m x = 1 := fun _ ↦ rfl
    simp_rw [hm, mul_one]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp δ.2
    refine Finset.sum_bij (fun x _ ↦ δ.1 x) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ hEq ↦ by
        have h1 := congrArg δ.1 hEq
        rwa [← hi, hypercubeFlip_invol_apply i x₁, hypercubeFlip_invol_apply i x₂] at h1)
      (fun y _ ↦ ⟨δ.1 y, Finset.mem_univ _, by rw [← hi]; exact hypercubeFlip_invol_apply i y⟩)
      (fun x _ ↦ by rw [← hi, hypercubeFlip_invol_apply i x])

/-- The `d`-dimensional discrete hypercube graph has intertwining curvature lower bound `2`. -/
theorem hypercubeGraph_hasIntertwiningCurvature (d : ℕ) :
    (hypercubeGraph d).HasIntertwiningCurvature 2 :=
  (hypercubeMappingRep d).hasIntertwiningCurvature_of_comm_of_invol
    (fun δ γ ↦ by
      have hδ : δ.1 ∈ Finset.univ.image (hypercubeFlip (d := d)) := by
        simpa [hypercubeMappingRep] using δ.2
      have hγ : γ.1 ∈ Finset.univ.image (hypercubeFlip (d := d)) := by
        simpa [hypercubeMappingRep] using γ.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hδ
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hγ
      rw [← hi, ← hj]; exact hypercubeFlip_comm i j)
    (fun _ _ _ ↦ rfl)
    (fun δ ↦ by
      have hδ : δ.1 ∈ Finset.univ.image (hypercubeFlip (d := d)) := by
        simpa [hypercubeMappingRep] using δ.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hδ
      rw [← hi]; exact hypercubeFlip_invol i)
    (by norm_num)
    (fun _ _ _ ↦ by change (2 : ℝ) ≤ 2 * 1; norm_num)

/-- The `d`-dimensional discrete hypercube graph satisfies the entropic gradient estimate
`GE_log(2, ∞)`. -/
theorem hypercubeGraph_satisfiesGradEst_logMeanExt (d : ℕ) :
    (hypercubeGraph d).SatisfiesGradEst Real.logMeanExt 2 :=
  (hypercubeGraph_hasIntertwiningCurvature d).satisfiesGradEst_logMeanExt

end HypercubeWitness

end WeightedGraphCurvature

end Papers.arxiv_2401_05179
