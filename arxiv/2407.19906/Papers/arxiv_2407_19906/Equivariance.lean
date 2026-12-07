module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Arnott, Dimitri Papaioannou, Kieran
   McDowall, Phalgun Lolur, Bambordé Baldé, "Reverse Map Projections as Equivariant Quantum
   Embeddings", arXiv:2407.19906 (v2), https://arxiv.org/abs/2407.19906. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2407_19906.ReverseEmbeddings

/-!
# Group Equivariance, Twirling Projection, and Equivariance of Reverse Map Projections

This module formalizes Section 5 (and the direct-sum unitary representation constructions from
Section 2.3) of Max Arnott et al., *Reverse Map Projections as Equivariant Quantum Embeddings*
(`arXiv:2407.19906v2`):

1. Unitary representations `G →* unitary (H →L[𝕜] H)` on Hilbert spaces, their isometric and
   adjoint properties (`unitaryRep_norm`, `unitaryRep_adjoint`), the trivial representation
   (`trivialUnitaryRep`), external Hilbert direct sums (`directSumUnitaryRep`), and the
   coordinate direct sum $\rho \oplus \iota$ on $\mathbb{R}^{n+1}$ (`snocUnitaryRep`).
2. Group equivariance (`IsEquivariant`), closure under binary and arbitrary finite compositions
   (`IsEquivariant.comp`, `isEquivariant_listFold`, `finChainComp`,
   `isEquivariant_finChainComp`, Proposition 5.2), and bijectivity of left group multiplication
   (`leftMul_bijective`, Lemma 5.3).
3. The group twirling operator $\mathcal{T}_\phi(U) = \frac{1}{|G|} \sum_{g \in G} \phi(g) U
   \phi(g)^*$ (`twirlingOp`, `twirlingOpLM`), proving linearity, $G$-equivariance of its image
   (`twirlingOp_isEquivariant`), idempotence (`twirlingOp_idem`), and the fixed-point
   characterization of equivariant operators (`isEquivariant_iff_twirlingOp_eq`, Proposition 5.4).
4. Main equivariance theorem (`reverseMapProj_isEquivariant`, Theorem 5.5): for any group $G$,
   unitary representation $\rho$ of $G$ on $\mathbb{R}^n$, and $\alpha \in [-\infty, 1)$,
   $E_\alpha : \mathbb{R}^n \to \mathbb{R}^{n+1}$ is equivariant with respect to $\rho$ and
   $\rho \oplus \iota$, and remains equivariant after canonical embedding into $\mathbb{C}^{n+1}$
   (`quantumReverseMapProj_isEquivariant`, Remark 5.6).

## Main declarations

- `Papers.arxiv_2407_19906.unitaryRep_norm`, `Papers.arxiv_2407_19906.unitaryRep_adjoint`,
  `Papers.arxiv_2407_19906.trivialUnitaryRep`, `Papers.arxiv_2407_19906.directSumUnitaryRep`,
  `Papers.arxiv_2407_19906.snocUnitaryRep`: unitary group representation primitives and direct
  sums.
- `Papers.arxiv_2407_19906.IsEquivariant`, `Papers.arxiv_2407_19906.IsEquivariant.comp`,
  `Papers.arxiv_2407_19906.isEquivariant_listFold`, `Papers.arxiv_2407_19906.finChainComp`,
  `Papers.arxiv_2407_19906.isEquivariant_finChainComp`: equivariant maps and closure under binary
  and finite (homogeneous and heterogeneous) composition.
- `Papers.arxiv_2407_19906.leftMul_bijective`: bijectivity of left translation on a group.
- `Papers.arxiv_2407_19906.twirlingOp`, `Papers.arxiv_2407_19906.twirlingOpLM`,
  `Papers.arxiv_2407_19906.twirlingOp_isEquivariant`, `Papers.arxiv_2407_19906.twirlingOp_idem`,
  `Papers.arxiv_2407_19906.isEquivariant_iff_twirlingOp_eq`: the twirling projection
  $\mathcal{T}_\phi$ onto $G$-equivariant operators.
- `Papers.arxiv_2407_19906.reverseMapProj_isEquivariant`,
  `Papers.arxiv_2407_19906.quantumReverseMapProj_isEquivariant`: main equivariance theorems
  for $E_\alpha$ on $\mathbb{R}^{n+1}$ and $\mathbb{C}^{n+1}$.

## Source correspondence

- `main.tex` (`arXiv:2407.19906v2`):
  - Section 2.3 (`main.tex:161-178`): `unitaryRep_norm`, `unitaryRep_adjoint`,
    `trivialUnitaryRep`, `directSumUnitaryRep`, `snocUnitaryRep`.
  - Definition 5.1 (`main.tex:395-401`): `IsEquivariant`.
  - Proposition 5.2 (`main.tex:405-409`): `IsEquivariant.comp`, `isEquivariant_listFold`,
    `finChainComp`, `isEquivariant_finChainComp`.
  - Lemma 5.3 (`main.tex:428-430`): `leftMul_bijective`.
  - Proposition 5.4 (`main.tex:440-442`): `twirlingOp`, `twirlingOpLM`,
    `twirlingOp_isEquivariant`, `twirlingOp_idem`, `isEquivariant_iff_twirlingOp_eq`.
  - Theorem 5.5 (`main.tex:478-482`): `reverseMapProj_isEquivariant`.
  - Remark 5.6 (`main.tex:516-518`): `complexifyOp`, `complexifyOp_complexEmbed`,
    `quantumReverseMapProj_isEquivariant`.
-/

public section

namespace Papers.arxiv_2407_19906

open scoped InnerProductSpace

section UnitaryRepresentations

section GeneralHilbert

variable {G 𝕜 H : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every operator in a unitary representation $\rho : G \to \mathcal{U}(\mathcal{H})$ is a
linear isometry: $\|\rho(g) x\| = \|x\|$. -/
theorem unitaryRep_norm (ρ : G →* unitary (H →L[𝕜] H)) (g : G) (x : H) :
    ‖(ρ g : H →L[𝕜] H) x‖ = ‖x‖ := by
  have hstar : star (ρ g : H →L[𝕜] H) * (ρ g : H →L[𝕜] H) = 1 :=
    Unitary.coe_star_mul_self (ρ g)
  have hsq : ‖(ρ g : H →L[𝕜] H) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := 𝕜)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K]
    have hadj : inner 𝕜 (((ρ g : H →L[𝕜] H)).adjoint ((ρ g : H →L[𝕜] H) x)) x =
        inner 𝕜 ((ρ g : H →L[𝕜] H) x) ((ρ g : H →L[𝕜] H) x) :=
      ContinuousLinearMap.adjoint_inner_left (ρ g : H →L[𝕜] H) x ((ρ g : H →L[𝕜] H) x)
    have h1 : (star (ρ g : H →L[𝕜] H) * (ρ g : H →L[𝕜] H)) x = x := by
      rw [hstar]
      rfl
    rw [← ContinuousLinearMap.star_eq_adjoint] at hadj
    rw [← hadj, ← mul_apply_eq_comp, h1]
  nlinarith [norm_nonneg ((ρ g : H →L[𝕜] H) x), norm_nonneg x]

/-- For a unitary representation $\rho : G \to \mathcal{U}(\mathcal{H})$,
$\rho(g)^* = \rho(g^{-1})$ for every $g \in G$. -/
theorem unitaryRep_adjoint (ρ : G →* unitary (H →L[𝕜] H)) (g : G) :
    ((ρ g : H →L[𝕜] H)).adjoint = (ρ g⁻¹ : H →L[𝕜] H) := by
  change star (ρ g : H →L[𝕜] H) = (ρ g⁻¹ : H →L[𝕜] H)
  rw [map_inv]
  rfl

end GeneralHilbert

section TrivialUnitary

/-- The trivial unitary representation $\iota(g) = I_{\mathcal{H}}$ of $G$ on $\mathcal{H}$. -/
@[expose] noncomputable def trivialUnitaryRep (G 𝕜 H : Type*) [Group G] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    G →* unitary (H →L[𝕜] H) :=
  1

/-- Evaluation of `trivialUnitaryRep`. -/
@[simp]
lemma trivialUnitaryRep_apply (G 𝕜 H : Type*) [Group G] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (g : G) (x : H) :
    (trivialUnitaryRep G 𝕜 H g : H →L[𝕜] H) x = x :=
  rfl

end TrivialUnitary

section DirectSumHilbert

section DirectSumOp

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Underlying bounded linear operator for the orthogonal direct sum $\rho_1(g) \oplus \rho_2(g)$
on `WithLp 2 (H₁ × H₂)`. -/
@[expose] noncomputable def directSumOp (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (T₁ x.ofLp.1, T₂ x.ofLp.2)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp }
    (max ‖T₁‖ ‖T₂‖)
    (fun x ↦ by
      have hmax : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_max_of_le_left (norm_nonneg T₁)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax (norm_nonneg x))]
      change ‖WithLp.toLp 2 (T₁ x.ofLp.1, T₂ x.ofLp.2)‖ ^ 2 ≤ (max ‖T₁‖ ‖T₂‖ * ‖x‖) ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have hlin1 : ‖T₁ x.fst‖ ≤ max ‖T₁‖ ‖T₂‖ * ‖x.fst‖ :=
        le_trans (T₁.le_opNorm _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have h1 : ‖T₁ x.fst‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖x.fst‖ ^ 2 := by
        nlinarith [norm_nonneg (T₁ x.fst)]
      have hlin2 : ‖T₂ x.snd‖ ≤ max ‖T₁‖ ‖T₂‖ * ‖x.snd‖ :=
        le_trans (T₂.le_opNorm _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      have h2 : ‖T₂ x.snd‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖x.snd‖ ^ 2 := by
        nlinarith [norm_nonneg (T₂ x.snd)]
      change ‖T₁ x.fst‖ ^ 2 + ‖T₂ x.snd‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
      nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd‖])

/-- Evaluation of `directSumOp`. -/
@[simp]
lemma directSumOp_apply (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) (x : WithLp 2 (H₁ × H₂)) :
    directSumOp T₁ T₂ x = WithLp.toLp 2 (T₁ x.ofLp.1, T₂ x.ofLp.2) :=
  rfl

end DirectSumOp

variable {G 𝕜 H₁ H₂ : Type*} [Group G] [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Adjoint of `directSumOp T₁ T₂`. -/
lemma directSumOp_adjoint (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    (directSumOp T₁ T₂).adjoint = directSumOp T₁.adjoint T₂.adjoint := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff
    (directSumOp T₁.adjoint T₂.adjoint) (directSumOp T₁ T₂)).mpr ?_)
  intro x y
  simp only [directSumOp_apply, WithLp.prod_inner_apply, ContinuousLinearMap.adjoint_inner_left]

/-- External Hilbert-space direct sum $\rho_1 \oplus \rho_2$ of two unitary representations
(Section 2.3). -/
noncomputable def directSumUnitaryRep
    (ρ₁ : G →* unitary (H₁ →L[𝕜] H₁)) (ρ₂ : G →* unitary (H₂ →L[𝕜] H₂)) :
    G →* unitary (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) where
  toFun g :=
    ⟨directSumOp (ρ₁ g : H₁ →L[𝕜] H₁) (ρ₂ g : H₂ →L[𝕜] H₂), by
      rw [Unitary.mem_iff]
      constructor
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 : star (ρ₁ g : H₁ →L[𝕜] H₁) * (ρ₁ g : H₁ →L[𝕜] H₁) = 1 :=
          Unitary.coe_star_mul_self (ρ₁ g)
        have h2 : star (ρ₂ g : H₂ →L[𝕜] H₂) * (ρ₂ g : H₂ →L[𝕜] H₂) = 1 :=
          Unitary.coe_star_mul_self (ρ₂ g)
        have hx1 : (star (ρ₁ g : H₁ →L[𝕜] H₁)) ((ρ₁ g : H₁ →L[𝕜] H₁) x.fst) = x.fst := by
          rw [← mul_apply_eq_comp, h1]
          rfl
        have hx2 : (star (ρ₂ g : H₂ →L[𝕜] H₂)) ((ρ₂ g : H₂ →L[𝕜] H₂) x.snd) = x.snd := by
          rw [← mul_apply_eq_comp, h2]
          rfl
        rw [ContinuousLinearMap.star_eq_adjoint] at hx1 hx2
        change (directSumOp (ρ₁ g : H₁ →L[𝕜] H₁) (ρ₂ g : H₂ →L[𝕜] H₂)).adjoint
          (directSumOp (ρ₁ g : H₁ →L[𝕜] H₁) (ρ₂ g : H₂ →L[𝕜] H₂) x) = x
        rw [directSumOp_adjoint]
        apply WithLp.ofLp_injective 2
        ext <;> simp [hx1, hx2]
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 : (ρ₁ g : H₁ →L[𝕜] H₁) * star (ρ₁ g : H₁ →L[𝕜] H₁) = 1 :=
          Unitary.coe_mul_star_self (ρ₁ g)
        have h2 : (ρ₂ g : H₂ →L[𝕜] H₂) * star (ρ₂ g : H₂ →L[𝕜] H₂) = 1 :=
          Unitary.coe_mul_star_self (ρ₂ g)
        have hx1 : (ρ₁ g : H₁ →L[𝕜] H₁) ((star (ρ₁ g : H₁ →L[𝕜] H₁)) x.fst) = x.fst := by
          rw [← mul_apply_eq_comp, h1]
          rfl
        have hx2 : (ρ₂ g : H₂ →L[𝕜] H₂) ((star (ρ₂ g : H₂ →L[𝕜] H₂)) x.snd) = x.snd := by
          rw [← mul_apply_eq_comp, h2]
          rfl
        rw [ContinuousLinearMap.star_eq_adjoint] at hx1 hx2
        change directSumOp (ρ₁ g : H₁ →L[𝕜] H₁) (ρ₂ g : H₂ →L[𝕜] H₂)
          ((directSumOp (ρ₁ g : H₁ →L[𝕜] H₁) (ρ₂ g : H₂ →L[𝕜] H₂)).adjoint x) = x
        rw [directSumOp_adjoint]
        apply WithLp.ofLp_injective 2
        ext <;> simp [hx1, hx2]⟩
  map_one' := by
    ext1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_mul' g h := by
    ext1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply WithLp.ofLp_injective 2
    ext <;> simp

/-- Action of `directSumUnitaryRep ρ₁ ρ₂ g`. -/
@[simp]
lemma directSumUnitaryRep_apply
    (ρ₁ : G →* unitary (H₁ →L[𝕜] H₁)) (ρ₂ : G →* unitary (H₂ →L[𝕜] H₂))
    (g : G) (x : WithLp 2 (H₁ × H₂)) :
    (directSumUnitaryRep ρ₁ ρ₂ g :
      WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) x =
      WithLp.toLp 2 ((ρ₁ g : H₁ →L[𝕜] H₁) x.ofLp.1, (ρ₂ g : H₂ →L[𝕜] H₂) x.ofLp.2) := by
  rfl

end DirectSumHilbert

section SnocUnitary

variable {G : Type*} [Group G]

/-- Coordinate operator $T \oplus I_{\mathbb{R}}$ on $\mathbb{R}^{n+1}$ acting by
$(y, t) \mapsto (T y, t)$. -/
@[expose] noncomputable def snocOp {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ snocVec (T (initCoords x)) (lastCoord x)
      map_add' := fun x y ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocVec_def, lastCoord_def]
        · intro j
          have hadd : initCoords (x + y) = initCoords x + initCoords y := by
            ext k; rfl
          simp [snocVec_def, hadd, map_add]
      map_smul' := fun c x ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocVec_def, lastCoord_def]
        · intro j
          have hsmul : initCoords (c • x) = c • initCoords x := by
            ext k; rfl
          simp [snocVec_def, hsmul, map_smul] }
    (max ‖T‖ 1)
    (fun x ↦ by
      have hmax : 0 ≤ max ‖T‖ 1 := le_max_of_le_right zero_le_one
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax (norm_nonneg x))]
      change ‖snocVec (T (initCoords x)) (lastCoord x)‖ ^ 2 ≤ (max ‖T‖ 1 * ‖x‖) ^ 2
      rw [norm_sq_snocVec, mul_pow, norm_sq_eq_initCoords_add_lastCoord x]
      have h1 : (1 : ℝ) ≤ max ‖T‖ 1 := le_max_right _ _
      have hlin : ‖T (initCoords x)‖ ≤ max ‖T‖ 1 * ‖initCoords x‖ :=
        le_trans (T.le_opNorm _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have h1_sq : (1 : ℝ) ≤ max ‖T‖ 1 ^ 2 := by nlinarith
      have hT_sq : ‖T (initCoords x)‖ ^ 2 ≤ max ‖T‖ 1 ^ 2 * ‖initCoords x‖ ^ 2 := by
        nlinarith [norm_nonneg (T (initCoords x))]
      nlinarith [sq_nonneg (lastCoord x)])

/-- Evaluation of `snocOp`. -/
@[simp]
lemma snocOp_apply {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    snocOp T x = snocVec (T (initCoords x)) (lastCoord x) :=
  rfl

/-- Adjoint of `snocOp T`. -/
lemma snocOp_adjoint {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (snocOp T).adjoint = snocOp T.adjoint := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff (snocOp T.adjoint) (snocOp T)).mpr ?_)
  intro x y
  simp only [snocOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc]
  have hinit : ∑ i : Fin n, y i.castSucc * (T.adjoint (initCoords x)) i =
      ∑ i : Fin n, (T (initCoords y)) i * x i.castSucc := by
    have h := ContinuousLinearMap.adjoint_inner_right T (initCoords y) (initCoords x)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  simp only [snocVec_def, Fin.snoc_castSucc, Fin.snoc_last, star_trivial, lastCoord_def]
  linarith

/-- The direct-sum unitary representation $\rho \oplus \iota$ of $G$ on $\mathbb{R}^{n+1}$
from Theorem 5.5, acting by $(\rho \oplus \iota)(g)(y, t) =
(\rho(g)y, t)$. -/
noncomputable def snocUnitaryRep {n : ℕ}
    (ρ : G →* unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    G →* unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) where
  toFun g :=
    ⟨snocOp (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)), by
      rw [Unitary.mem_iff]
      constructor
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 : star (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) *
            (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 1 :=
          Unitary.coe_star_mul_self (ρ g)
        have hx1 : (star (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
            ((ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (initCoords x)) =
            initCoords x := by
          rw [← mul_apply_eq_comp, h1]
          rfl
        rw [ContinuousLinearMap.star_eq_adjoint] at hx1
        change (snocOp (ρ g : _)).adjoint (snocOp (ρ g : _) x) = x
        rw [snocOp_adjoint]
        refine eq_of_initCoords_eq_of_lastCoord_eq ?_ ?_ <;> simp [hx1]
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 : (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) *
            star (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 1 :=
          Unitary.coe_mul_star_self (ρ g)
        have hx1 : (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
            ((star (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
              (initCoords x)) = initCoords x := by
          rw [← mul_apply_eq_comp, h1]
          rfl
        rw [ContinuousLinearMap.star_eq_adjoint] at hx1
        change snocOp (ρ g : _) ((snocOp (ρ g : _)).adjoint x) = x
        rw [snocOp_adjoint]
        refine eq_of_initCoords_eq_of_lastCoord_eq ?_ ?_ <;> simp [hx1]⟩
  map_one' := by
    ext1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine eq_of_initCoords_eq_of_lastCoord_eq ?_ ?_ <;> simp
  map_mul' g h := by
    ext1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine eq_of_initCoords_eq_of_lastCoord_eq ?_ ?_ <;> simp

/-- Action of `snocUnitaryRep ρ g` on `snocVec y t`. -/
@[simp]
lemma snocUnitaryRep_apply_snocVec {n : ℕ}
    (ρ : G →* unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (g : G) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (snocUnitaryRep ρ g : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (snocVec y t) =
      snocVec ((ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y) t := by
  simp [snocUnitaryRep]

end SnocUnitary

end UnitaryRepresentations

section EquivarianceAndTwirling

/-- Definition 5.1: a map $f : V \to W$ is equivariant with respect
to $G$ (with actions $\psi$ and $\phi$) if $f(\psi(g) v) = \phi(g)(f(v))$ for all $g \in G$ and
$v \in V$. -/
@[expose] def IsEquivariant {G V W : Type*} (ψ : G → V → V) (φ : G → W → W) (f : V → W) : Prop :=
  ∀ g v, f (ψ g v) = φ g (f v)

/-- Definitional expansion of `IsEquivariant`. -/
lemma isEquivariant_def {G V W : Type*} (ψ : G → V → V) (φ : G → W → W) (f : V → W) :
    IsEquivariant ψ φ f ↔ ∀ g v, f (ψ g v) = φ g (f v) :=
  Iff.rfl

/-- Proposition 5.2, part 1: the composition
$h \circ f$ of two $G$-equivariant functions is $G$-equivariant. -/
theorem IsEquivariant.comp {G V W X : Type*} {ψ : G → V → V} {φ : G → W → W} {ξ : G → X → X}
    {f : V → W} {h : W → X} (hf : IsEquivariant ψ φ f) (hh : IsEquivariant φ ξ h) :
    IsEquivariant ψ ξ (h ∘ f) := by
  intro g v
  simp [hf g v, hh g (f v)]

/-- Proposition 5.2, part 2: any finite
composition of $G$-equivariant endomorphisms is $G$-equivariant. -/
theorem isEquivariant_listFold {G V : Type*} {ψ : G → V → V} (fs : List (V → V))
    (hfs : ∀ f ∈ fs, IsEquivariant ψ ψ f) :
    IsEquivariant ψ ψ (fs.foldr (· ∘ ·) id) := by
  induction fs with
  | nil =>
    intro g v
    rfl
  | cons f rest ih =>
    simp only [List.foldr_cons]
    refine (ih fun h hh ↦ hfs h (List.mem_cons_of_mem f hh)).comp ?_
    exact hfs f List.mem_cons_self

/-- Composition $f_{k-1} \circ \dots \circ f_0 : V_0 \to V_k$ of a finite sequence of maps along
spaces $V_0, V_1, \dots, V_k$. -/
@[expose] def finChainComp :
    ∀ {k : ℕ} {V : Fin (k + 1) → Type*},
      (∀ i : Fin k, V i.castSucc → V i.succ) → V 0 → V (Fin.last k)
  | 0, _, _ => id
  | k + 1, V, fs =>
      fs (Fin.last k) ∘
        finChainComp (V := fun j ↦ V j.castSucc) (fun i ↦ fs i.castSucc)

/-- Evaluation of `finChainComp` for an empty chain ($k = 0$). -/
@[simp]
lemma finChainComp_zero {V : Fin 1 → Type*} (fs : ∀ i : Fin 0, V i.castSucc → V i.succ) :
    finChainComp fs = id :=
  rfl

/-- Evaluation of `finChainComp` for a nonempty chain ($k + 1$). -/
@[simp]
lemma finChainComp_succ {k : ℕ} {V : Fin (k + 2) → Type*}
    (fs : ∀ i : Fin (k + 1), V i.castSucc → V i.succ) :
    finChainComp fs =
      fs (Fin.last k) ∘ finChainComp (V := fun j ↦ V j.castSucc) (fun i ↦ fs i.castSucc) :=
  rfl

/-- Proposition 5.2, part 2 (heterogeneous): any finite composition of $G$-equivariant functions
$f_i : V_i \to V_{i+1}$ across possibly distinct spaces $V_0, \dots, V_k$ is $G$-equivariant. -/
theorem isEquivariant_finChainComp {G : Type*} :
    ∀ {k : ℕ} {V : Fin (k + 1) → Type*} {ψ : ∀ i : Fin (k + 1), G → V i → V i}
      (fs : ∀ i : Fin k, V i.castSucc → V i.succ),
      (∀ i : Fin k, IsEquivariant (ψ i.castSucc) (ψ i.succ) (fs i)) →
      IsEquivariant (ψ 0) (ψ (Fin.last k)) (finChainComp fs)
  | 0, _, _, _, _ => fun _ _ ↦ rfl
  | k + 1, V, ψ, fs, hfs =>
      (isEquivariant_finChainComp (V := fun j ↦ V j.castSucc)
        (ψ := fun j ↦ ψ j.castSucc) (fun i ↦ fs i.castSucc) (fun i ↦ hfs i.castSucc)).comp
        (hfs (Fin.last k))

/-- Lemma 5.3: for any group $G$ and $h \in G$, left
multiplication $L_h(g) = h g$ is a bijection. -/
theorem leftMul_bijective {G : Type*} [Group G] (h : G) :
    Function.Bijective (fun g : G ↦ h * g) :=
  (Equiv.mulLeft h).bijective

section Twirling

variable {G 𝕜 V : Type*} [Group G] [Fintype G] [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- The group twirling operator $\mathcal{T}_\phi(U) = \frac{1}{|G|} \sum_{g \in G} \phi(g) U
\phi(g)^*$ from Proposition 5.4. -/
@[expose] noncomputable def twirlingOp (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    V →L[𝕜] V :=
  ((Fintype.card G : 𝕜)⁻¹) •
    ∑ g : G, (φ g : V →L[𝕜] V) ∘L U ∘L ((φ g : V →L[𝕜] V)).adjoint

/-- Definitional expansion of `twirlingOp`. -/
lemma twirlingOp_def (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    twirlingOp φ U = ((Fintype.card G : 𝕜)⁻¹) •
      ∑ g : G, (φ g : V →L[𝕜] V) ∘L U ∘L ((φ g : V →L[𝕜] V)).adjoint :=
  rfl

/-- Proposition 5.4, linearity: $\mathcal{T}_\phi$ as a
$\mathbb{K}$-linear endomorphism of $\mathscr{B}(V)$. -/
noncomputable def twirlingOpLM (φ : G →* unitary (V →L[𝕜] V)) :
    (V →L[𝕜] V) →ₗ[𝕜] (V →L[𝕜] V) where
  toFun := twirlingOp φ
  map_add' U₁ U₂ := by
    simp [twirlingOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      Finset.sum_add_distrib]
  map_smul' c U := by
    simp [twirlingOp, ContinuousLinearMap.smul_comp, Finset.smul_sum, smul_comm c]

/-- Evaluation of `twirlingOpLM`. -/
@[simp]
lemma twirlingOpLM_apply (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    twirlingOpLM φ U = twirlingOp φ U := by
  rfl

/-- Proposition 5.4, equivariance: for every $U \in \mathscr{B}(V)$,
$\mathcal{T}_\phi(U)$ is $G$-equivariant with respect to $\phi$. -/
theorem twirlingOp_isEquivariant (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    IsEquivariant (fun g v ↦ (φ g : V →L[𝕜] V) v) (fun g v ↦ (φ g : V →L[𝕜] V) v)
      (twirlingOp φ U) := by
  intro h v
  have hadj_mul : ∀ g : G,
      ((φ g : V →L[𝕜] V)).adjoint ((φ h : V →L[𝕜] V) v) =
        ((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v := by
    intro g
    rw [unitaryRep_adjoint, unitaryRep_adjoint, mul_inv_rev, inv_inv, map_mul]
    rfl
  have hmul : ∀ g : G,
      (φ g : V →L[𝕜] V) (U (((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v)) =
        (φ h : V →L[𝕜] V)
          ((φ (h⁻¹ * g) : V →L[𝕜] V) (U (((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v))) := by
    intro g
    have hg : h * (h⁻¹ * g) = g := mul_inv_cancel_left h g
    calc
      (φ g : V →L[𝕜] V) (U (((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v))
        = (φ (h * (h⁻¹ * g)) : V →L[𝕜] V) (U (((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v)) := by
            rw [hg]
      _ = (φ h : V →L[𝕜] V)
            ((φ (h⁻¹ * g) : V →L[𝕜] V) (U (((φ (h⁻¹ * g) : V →L[𝕜] V)).adjoint v))) := by
            rw [map_mul]
            rfl
  simp only [twirlingOp, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, hadj_mul, hmul]
  rw [← map_sum, ← map_smul]
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft h⁻¹)
    (fun x : G ↦ (φ x : V →L[𝕜] V) (U (((φ x : V →L[𝕜] V)).adjoint v)))

/-- Proposition 5.4, idempotence:
$\mathcal{T}_\phi(\mathcal{T}_\phi(U)) = \mathcal{T}_\phi(U)$. -/
theorem twirlingOp_idem (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    twirlingOp φ (twirlingOp φ U) = twirlingOp φ U := by
  ext v
  have hcard_ne : (Fintype.card G : 𝕜) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [twirlingOp, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_smul, map_sum]
  have hinner : ∀ g : G,
      (∑ h : G, (φ g : V →L[𝕜] V) ((φ h : V →L[𝕜] V)
        (U (((φ h : V →L[𝕜] V)).adjoint (((φ g : V →L[𝕜] V)).adjoint v))))) =
      ∑ x : G, (φ x : V →L[𝕜] V) (U (((φ x : V →L[𝕜] V)).adjoint v)) := by
    intro g
    have hterm : ∀ h : G,
        (φ g : V →L[𝕜] V) ((φ h : V →L[𝕜] V)
          (U (((φ h : V →L[𝕜] V)).adjoint (((φ g : V →L[𝕜] V)).adjoint v)))) =
        (φ (g * h) : V →L[𝕜] V) (U (((φ (g * h) : V →L[𝕜] V)).adjoint v)) := by
      intro h
      rw [unitaryRep_adjoint, unitaryRep_adjoint, unitaryRep_adjoint, map_mul, mul_inv_rev,
        map_mul]
      rfl
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft g)
      (fun x : G ↦ (φ x : V →L[𝕜] V) (U (((φ x : V →L[𝕜] V)).adjoint v)))
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hcard_ne, one_smul]

/-- Operator equivariance characterization (Section 5, p. 6): $U \in \mathscr{B}(V)$ is
$G$-equivariant if and only if $\mathcal{T}_\phi(U) = U$. -/
theorem isEquivariant_iff_twirlingOp_eq (φ : G →* unitary (V →L[𝕜] V)) (U : V →L[𝕜] V) :
    IsEquivariant (fun g v ↦ (φ g : V →L[𝕜] V) v) (fun g v ↦ (φ g : V →L[𝕜] V) v) U ↔
      twirlingOp φ U = U := by
  constructor
  · intro hU
    ext v
    have hcard_ne : (Fintype.card G : 𝕜) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hterm : ∀ g : G,
        (φ g : V →L[𝕜] V) (U (((φ g : V →L[𝕜] V)).adjoint v)) = U v := by
      intro g
      have hUg : (φ g : V →L[𝕜] V) (U (((φ g : V →L[𝕜] V)).adjoint v)) =
          U ((φ g : V →L[𝕜] V) (((φ g : V →L[𝕜] V)).adjoint v)) :=
        (hU g (((φ g : V →L[𝕜] V)).adjoint v)).symm
      rw [hUg, unitaryRep_adjoint]
      have h1 : (φ g : V →L[𝕜] V) ((φ g⁻¹ : V →L[𝕜] V) v) = v := by
        change ((φ g * φ g⁻¹ : unitary (V →L[𝕜] V)) : V →L[𝕜] V) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [h1]
    simp only [twirlingOp, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, hterm,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  · intro hfix
    rw [← hfix]
    exact twirlingOp_isEquivariant φ U

end Twirling

section MainEquivarianceTheorem

variable {G : Type*} [Group G]

/-- Theorem 5.5: for any group $G$, $n \in \mathbb{N}$,
unitary representation $\rho$ of $G$ on $\mathbb{R}^n$, and $\alpha \in [-\infty, 1)$, the
reverse map projection $E_\alpha : \mathbb{R}^n \to \mathbb{R}^{n+1}$ is $G$-equivariant with
respect to $\rho$ and the direct-sum unitary representation $\rho \oplus \iota$ on
$\mathbb{R}^{n+1}$. -/
theorem reverseMapProj_isEquivariant {n : ℕ}
    (ρ : G →* unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (α : WithBot ℝ) (hα : α < (1 : ℝ)) :
    IsEquivariant
      (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
      (fun g z ↦ (snocUnitaryRep ρ g :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
      (reverseMapProj α hα) := by
  intro g x
  have hnorm : ‖(ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x‖ = ‖x‖ :=
    unitaryRep_norm ρ g x
  have hcoeff : initScaleCoeff α hα
      ((ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x) =
      initScaleCoeff α hα x :=
    initScaleCoeff_eq_of_norm_eq α hα hnorm
  have hlast : lastCoord (reverseMapProj α hα
      ((ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)) =
      lastCoord (reverseMapProj α hα x) :=
    reverseMapProj_lastCoord_eq_of_norm_eq α hα hnorm
  dsimp only
  rw [← snocVec_initCoords_lastCoord (reverseMapProj α hα _),
    ← snocVec_initCoords_lastCoord (reverseMapProj α hα x),
    snocUnitaryRep_apply_snocVec,
    reverseMapProj_initCoords_eq, reverseMapProj_initCoords_eq,
    hcoeff, hlast, map_smul]

/-- Complexification of an $\mathbb{R}$-linear operator on $\mathbb{R}^m$ to $\mathbb{C}^m$. -/
noncomputable def complexifyOp {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin m ↦
        ((T (WithLp.toLp 2 fun j ↦ (z j).re)) i : ℂ) +
          Complex.I * ((T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℂ))
      map_add' := fun z w ↦ by
        ext i
        have hre : (WithLp.toLp 2 fun j ↦ (z j + w j).re) =
            (WithLp.toLp 2 fun j ↦ (z j).re) + (WithLp.toLp 2 fun j ↦ (w j).re) := by
          ext j; simp
        have him : (WithLp.toLp 2 fun j ↦ (z j + w j).im) =
            (WithLp.toLp 2 fun j ↦ (z j).im) + (WithLp.toLp 2 fun j ↦ (w j).im) := by
          ext j; simp
        simp only [PiLp.add_apply, hre, him, map_add, Complex.ofReal_add]
        ring
      map_smul' := fun c z ↦ by
        ext i
        have hre : (WithLp.toLp 2 fun j ↦ (c * z j).re) =
            c.re • (WithLp.toLp 2 fun j ↦ (z j).re) -
              c.im • (WithLp.toLp 2 fun j ↦ (z j).im) := by
          ext j; simp [sub_eq_add_neg]
        have him : (WithLp.toLp 2 fun j ↦ (c * z j).im) =
            c.re • (WithLp.toLp 2 fun j ↦ (z j).im) +
              c.im • (WithLp.toLp 2 fun j ↦ (z j).re) := by
          ext j; simp [add_comm]
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hre, him, map_sub, map_add,
          map_smul]
        calc
          ((c.re * (T (WithLp.toLp 2 fun j ↦ (z j).re)) i -
              c.im * (T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℝ) : ℂ) +
            Complex.I * ((c.re * (T (WithLp.toLp 2 fun j ↦ (z j).im)) i +
              c.im * (T (WithLp.toLp 2 fun j ↦ (z j).re)) i : ℝ) : ℂ)
            = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
                (((T (WithLp.toLp 2 fun j ↦ (z j).re)) i : ℂ) +
                  Complex.I * ((T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℂ)) := by
                push_cast
                linear_combination
                  -(((T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℂ) * (c.im : ℂ)) * Complex.I_sq
          _ = c * (((T (WithLp.toLp 2 fun j ↦ (z j).re)) i : ℂ) +
                Complex.I * ((T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℂ)) := by
                rw [Complex.re_add_im] }
    (2 * ‖T‖)
    (fun z ↦ by
      have hre_le : ‖(WithLp.toLp 2 fun j ↦ (z j).re : EuclideanSpace ℝ (Fin m))‖ ≤ ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg z), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq : (z j).re ^ 2 ≤ ‖z j‖ ^ 2 := by
          rw [Complex.sq_norm]
          change (z j).re ^ 2 ≤ (z j).re * (z j).re + (z j).im * (z j).im
          nlinarith [sq_nonneg (z j).im]
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      have him_le : ‖(WithLp.toLp 2 fun j ↦ (z j).im : EuclideanSpace ℝ (Fin m))‖ ≤ ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg z), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq : (z j).im ^ 2 ≤ ‖z j‖ ^ 2 := by
          rw [Complex.sq_norm]
          change (z j).im ^ 2 ≤ (z j).re * (z j).re + (z j).im * (z j).im
          nlinarith [sq_nonneg (z j).re]
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      change ‖complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).re)) +
          Complex.I • complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).im))‖ ≤
        (2 * ‖T‖) * ‖z‖
      calc
        ‖complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).re)) +
            Complex.I • complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).im))‖
          ≤ ‖complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).re))‖ +
              ‖Complex.I • complexEmbed m (T (WithLp.toLp 2 fun j ↦ (z j).im))‖ :=
            norm_add_le _ _
        _ = ‖T (WithLp.toLp 2 fun j ↦ (z j).re)‖ + ‖T (WithLp.toLp 2 fun j ↦ (z j).im)‖ := by
            simp [(complexEmbed m).norm_map, norm_smul]
        _ ≤ ‖T‖ * ‖z‖ + ‖T‖ * ‖z‖ := by
            have h1 := T.le_opNorm (WithLp.toLp 2 fun j ↦ (z j).re)
            have h2 := T.le_opNorm (WithLp.toLp 2 fun j ↦ (z j).im)
            nlinarith [norm_nonneg T]
        _ = (2 * ‖T‖) * ‖z‖ := by ring)

/-- Coordinate evaluation of `complexifyOp`. -/
@[simp]
lemma complexifyOp_apply {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    complexifyOp T z i =
      ((T (WithLp.toLp 2 fun j ↦ (z j).re)) i : ℂ) +
        Complex.I * ((T (WithLp.toLp 2 fun j ↦ (z j).im)) i : ℂ) := by
  rfl

/-- Intertwining property `complexifyOp T (complexEmbed m x) = complexEmbed m (T x)`. -/
lemma complexifyOp_complexEmbed {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    complexifyOp T (complexEmbed m x) = complexEmbed m (T x) := by
  ext i
  have hre : (WithLp.toLp 2 fun j ↦ (complexEmbed m x j).re) = x := by
    ext j; simp
  have him : (WithLp.toLp 2 fun j ↦ (complexEmbed m x j).im) = 0 := by
    ext j; simp
  change ((T (WithLp.toLp 2 fun j ↦ (complexEmbed m x j).re)) i : ℂ) +
      Complex.I * ((T (WithLp.toLp 2 fun j ↦ (complexEmbed m x j).im)) i : ℂ) =
    (T x i : ℂ)
  rw [hre, him, map_zero]
  simp

/-- Remark 5.6 (Section 5): the complex quantum embedding `quantumReverseMapProj α hα :
ℝ^n → ℂ^{n+1}` is $G$-equivariant with respect to $\rho$ and the complexified representation
`fun g ↦ complexifyOp (snocUnitaryRep ρ g)`. -/
theorem quantumReverseMapProj_isEquivariant {n : ℕ}
    (ρ : G →* unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (α : WithBot ℝ) (hα : α < (1 : ℝ)) :
    IsEquivariant
      (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
      (fun g z ↦ complexifyOp (snocUnitaryRep ρ g :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
      (quantumReverseMapProj α hα) := by
  have hcomp : IsEquivariant
      (fun g y ↦ (snocUnitaryRep ρ g :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) y)
      (fun g z ↦ complexifyOp (snocUnitaryRep ρ g :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
      (complexEmbed (n + 1)) := by
    intro g y
    exact (complexifyOp_complexEmbed _ y).symm
  exact (reverseMapProj_isEquivariant ρ α hα).comp hcomp

end MainEquivarianceTheorem

end EquivarianceAndTwirling

end Papers.arxiv_2407_19906
