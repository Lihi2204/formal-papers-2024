module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.LittlewoodIdentities
public import Papers.arxiv_2404_04014.TriangularChainEquiv
public import Papers.arxiv_2404_04014.TriangularGrid
public import Papers.arxiv_2404_04014.TriangularInsertion
public import Papers.arxiv_2404_04014.TriangularBurge

/-!
# Classical and Skew Littlewood Identities: Triangular Growth Bijections

Weight-preserving triangular and triangular-dual growth-diagram bijections (`Section 3.2`,
`skewTriEquiv`, `skewTriDualEquiv`, `triEquiv`, `triDualEquiv`), combinatorial coefficient
expansions of the five Littlewood product factors (`coeff_littlewood*Prod`), and bijective
proofs of all five skew Littlewood identities (`Theorem 3.6`,
`\label{thm:skew Littlewood identities}`, `L2012–2028`) and all five classical Littlewood
identities (`Section 1`, Equations `(4)–(8)`, `L148–164`) for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). See `LittlewoodIdentities.lean`
for the Littlewood product definitions, Proposition 4.1, and algebraic proofs. All declarations
rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. Triangular Growth Bijections on Skew and Straight Tableaux -/

private lemma transpose_bot_yd : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp

/-- Weight vector of an upper-triangular array `C : TriArray P_off P_diag n`, whose `r`-th
coordinate is `C_{r,r} + ∑_{j > r} C_{r,j} + ∑_{i < r} C_{i,r}`. -/
noncomputable def triWeight {P_off P_diag : ℕ → Prop} {n : ℕ} (C : TriArray P_off P_diag n) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r ↦
    C.1 r r + (∑ j ∈ Finset.Ioi r, C.1 r j) + (∑ i ∈ Finset.Iio r, C.1 i r)

theorem triWeight_def {P_off P_diag : ℕ → Prop} {n : ℕ} (C : TriArray P_off P_diag n) :
    triWeight C = Finsupp.equivFunOnFinite.symm fun r ↦
      C.1 r r + (∑ j ∈ Finset.Ioi r, C.1 r j) + (∑ i ∈ Finset.Iio r, C.1 i r) := by rfl

@[simp, grind =] theorem triWeight_apply {P_off P_diag : ℕ → Prop} {n : ℕ}
    (C : TriArray P_off P_diag n) (r : Fin n) :
    triWeight C r = C.1 r r + (∑ j ∈ Finset.Ioi r, C.1 r j) + (∑ i ∈ Finset.Iio r, C.1 i r) := by
  rw [triWeight_def, Finsupp.coe_equivFunOnFinite_symm]

private noncomputable def triSq {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (lam rho : YoungDiagram) :
    {μ // lam.InterlacedBy μ ∧ rho.InterlacedBy μ} × {_c : ℕ // True} ≃
      {ν // YoungDiagram.InterlacedBy ν lam ∧ YoungDiagram.InterlacedBy ν rho} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv fun _ ↦ trivial)).trans
    (squareEquiv F.toLocalGrowthRules lam rho)

private noncomputable def triBsq {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (lam : YoungDiagram) :
    {μ // μ ∈ X ∧ lam.InterlacedBy μ} × {c : ℕ // P_diag c} ≃
      {ν // ν ∈ X ∧ ν.InterlacedBy lam} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight hDiag)).trans
    (boundarySquareEquiv F hU lam)

private noncomputable def triDualBsq {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (lam : YoungDiagram) :
    {μ // μ ∈ X ∧ lam.IsVerticalStrip μ} × {c : ℕ // P_diag c} ≃
      {ν // ν ∈ X ∧ ν.InterlacedBy lam} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight hDiag)).trans
    (boundaryDualSquareEquiv Fstar hU lam)

private lemma weight_cast_left {n : ℕ} {μ₁ μ₂ lam : YoungDiagram} (h : μ₁ = μ₂)
    (T : TauCeti.BoundedSkewSSYT n μ₁ lam) (r : Fin n) :
    ((Equiv.cast (congrArg (fun x ↦ TauCeti.BoundedSkewSSYT n x lam) h) T)).weight r =
      T.weight r := by
  subst h; rfl

private lemma weight_cast_right {n : ℕ} {μ lam₁ lam₂ : YoungDiagram} (h : lam₁ = lam₂)
    (T : TauCeti.BoundedSkewSSYT n μ lam₁) (r : Fin n) :
    ((Equiv.cast (congrArg (TauCeti.BoundedSkewSSYT n μ) h) T)).weight r =
      T.weight r := by
  subst h; rfl

private noncomputable def transposeBoundedSkewSSYTEquiv (n : ℕ) (μ lam : YoungDiagram) :
    TauCeti.BoundedSkewSSYT n μ lam.transpose ≃
      YoungDiagram.VerticalStripChain n μ.transpose lam :=
  (Equiv.cast (congrArg (fun x ↦ TauCeti.BoundedSkewSSYT n x lam.transpose)
    μ.transpose_transpose.symm)).trans <|
    (YoungDiagram.BoundedSkewDualSSYT.equivTranspose n μ.transpose lam).symm.trans
      (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT n μ.transpose lam).symm

private lemma transposeBoundedSkewSSYTEquiv_card_diff (n : ℕ) (μ lam : YoungDiagram)
    (S : TauCeti.BoundedSkewSSYT n μ lam.transpose) (r : Fin n) :
    ((transposeBoundedSkewSSYTEquiv n μ lam S).1 r.succ).card -
      ((transposeBoundedSkewSSYTEquiv n μ lam S).1 r.castSucc).card = S.weight r := by
  dsimp only [transposeBoundedSkewSSYTEquiv, Equiv.trans_apply]
  rw [← YoungDiagram.weight_eq_card_sub_verticalChain,
    YoungDiagram.BoundedSkewDualSSYT.weight_equivTranspose_symm,
    weight_cast_left μ.transpose_transpose.symm]

/-- Master skew triangular growth bijection (`Section 3.2`) for arbitrary uniform local
triangular growth rules `F : LocalTriangularGrowthRules X indexSet`. -/
noncomputable def skewTriEquiv {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram) :
    (Σ μ₀ : {μ // μ ∈ X},
        TriArray (fun _ ↦ True) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam) ≃
      (Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1) :=
  (Equiv.sigmaCongrRight fun μ₀ : {μ // μ ∈ X} ↦ Equiv.prodCongr (Equiv.refl _)
    (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ₀.1 lam).symm).trans <|
    (genTriChainEquiv YoungDiagram.InterlacedBy (fun _ ↦ True) P_diag (triSq F)
      (triBsq F hU hDiag) n lam).trans <|
      Equiv.sigmaCongrRight fun ν ↦ YoungDiagram.horizontalChainEquivBoundedSkewSSYT n lam ν.1

/-- Weight preservation for `skewTriEquiv`: at every letter `r : Fin n`,
`P.weight r = S.weight r + C_{r,r} + ∑_{j > r} C_{r,j} + ∑_{i < r} C_{i,r}`. -/
theorem skewTriEquiv_weight {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram)
    (x : Σ μ₀ : {μ // μ ∈ X},
      TriArray (fun _ ↦ True) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam)
    (r : Fin n) :
    (skewTriEquiv F hU hDiag n lam x).2.weight r =
      x.2.2.weight r + x.2.1.1 r r + (∑ j ∈ Finset.Ioi r, x.2.1.1 r j) +
        (∑ i ∈ Finset.Iio r, x.2.1.1 i r) := by
  dsimp only [skewTriEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight, Equiv.prodCongr,
    Equiv.refl, Equiv.coe_fn_mk, Prod.map, id_eq]
  rw [YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT,
    genTriChainEquiv_card_diff YoungDiagram.InterlacedBy (fun h ↦ h.le) (fun _ ↦ True) P_diag
      (triSq F) (triBsq F hU hDiag)
      (fun l rho z ↦ card_squareEquiv F.toLocalGrowthRules l rho (z.1, z.2.1))
      (fun l z ↦ card_boundarySquareEquiv F hU l (z.1, ⟨z.2.1, (hDiag _).mp z.2.2⟩)) n lam _ r]
  dsimp only; rw [← YoungDiagram.weight_eq_card_sub_horizontalChain]

theorem skewTriEquiv_weight_eq_add {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    (hU : IsUniformIndexSet indexSet) {P_diag : ℕ → Prop}
    (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram)
    (x : Σ μ₀ : {μ // μ ∈ X},
      TriArray (fun _ ↦ True) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam) :
    (skewTriEquiv F hU hDiag n lam x).2.weight = x.2.2.weight + triWeight x.2.1 := by
  ext r; rw [Finsupp.add_apply, triWeight_apply, skewTriEquiv_weight]; omega

/-- Master skew triangular dual growth bijection (`Section 3.2`) for arbitrary uniform local
triangular dual growth rules `Fstar : LocalTriangularDualGrowthRules X indexSet`, where
`X' = YoungDiagram.transpose ⁻¹' X`. -/
noncomputable def skewTriDualEquiv {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram) :
    (Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
        TriArray (· ≤ 1) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam.transpose) ≃
      (Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1) :=
  let base : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X} ≃ {μ' // μ' ∈ X} :=
    { toFun := fun μ ↦ ⟨μ.1.transpose, μ.2⟩
      invFun := fun μ' ↦ ⟨μ'.1.transpose, by
        rw [Set.mem_preimage, YoungDiagram.transpose_transpose]; exact μ'.2⟩
      left_inv := fun μ ↦ Subtype.ext μ.1.transpose_transpose
      right_inv := fun μ' ↦ Subtype.ext μ'.1.transpose_transpose }
  let step1 :
      (Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
          TriArray (· ≤ 1) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam.transpose) ≃
        (Σ μ' : {μ' // μ' ∈ X},
          TriArray (· ≤ 1) P_diag n × StripChain YoungDiagram.IsVerticalStrip n μ'.1 lam) :=
    Equiv.sigmaCongr base fun μ₀ ↦
      Equiv.prodCongr (Equiv.refl _) (transposeBoundedSkewSSYTEquiv n μ₀.1 lam)
  step1.trans <|
    (genTriChainEquiv YoungDiagram.IsVerticalStrip (· ≤ 1) P_diag
      (dualSquareEquiv Fstar.toLocalDualGrowthRules) (triDualBsq Fstar hU hDiag) n lam).trans <|
      Equiv.sigmaCongrRight fun ν ↦ YoungDiagram.horizontalChainEquivBoundedSkewSSYT n lam ν.1

/-- Weight preservation for `skewTriDualEquiv`: at every letter `r : Fin n`,
`P.weight r = S.weight r + C_{r,r} + ∑_{j > r} C_{r,j} + ∑_{i < r} C_{i,r}`. -/
theorem skewTriDualEquiv_weight {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram)
    (x : Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
      TriArray (· ≤ 1) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam.transpose)
    (r : Fin n) :
    (skewTriDualEquiv Fstar hU hDiag n lam x).2.weight r =
      x.2.2.weight r + x.2.1.1 r r + (∑ j ∈ Finset.Ioi r, x.2.1.1 r j) +
        (∑ i ∈ Finset.Iio r, x.2.1.1 i r) := by
  dsimp only [skewTriDualEquiv, Equiv.trans_apply, Equiv.sigmaCongr, Equiv.sigmaCongrLeft,
    Equiv.sigmaCongrRight, Equiv.prodCongr, Equiv.refl, Equiv.coe_fn_mk, Prod.map, id_eq]
  rw [YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT,
    genTriChainEquiv_card_diff YoungDiagram.IsVerticalStrip (fun h ↦ h.le) (· ≤ 1) P_diag
      (dualSquareEquiv Fstar.toLocalDualGrowthRules) (triDualBsq Fstar hU hDiag)
      (card_dualSquareEquiv Fstar.toLocalDualGrowthRules)
      (fun l z ↦ card_boundaryDualSquareEquiv Fstar hU l (z.1, ⟨z.2.1, (hDiag _).mp z.2.2⟩))
      n lam _ r]
  dsimp only; rw [transposeBoundedSkewSSYTEquiv_card_diff]

theorem skewTriDualEquiv_weight_eq_add {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (n : ℕ) (lam : YoungDiagram)
    (x : Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
      TriArray (· ≤ 1) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam.transpose) :
    (skewTriDualEquiv Fstar hU hDiag n lam x).2.weight = x.2.2.weight + triWeight x.2.1 := by
  ext r; rw [Finsupp.add_apply, triWeight_apply, skewTriDualEquiv_weight]; omega

private def triArrayLiftSkewBot {P_off P_diag : ℕ → Prop} {X : Set YoungDiagram}
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) :
    TriArray P_off P_diag n ≃
      Σ μ₀ : {μ // μ ∈ X}, TriArray P_off P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 ⊥ where
  toFun C := ⟨⟨⊥, hbot⟩, C, default⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨μ₀, hμ₀⟩, C, S⟩; have hμ : μ₀ = ⊥ := le_bot_iff.mp S.1.le; subst hμ
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _)))

private lemma default_skew_bot_weight (n : ℕ) :
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥).weight = 0 := by
  ext r
  rw [TauCeti.BoundedSkewSSYT.weight_apply, TauCeti.SkewSemistandardYoungTableau.content_apply]
  simp

/-- Straight triangular growth bijection (`lam = ⊥`) between upper-triangular arrays `C` and
pairs `(ν, P)` with `ν ∈ X` and `P ∈ BoundedSSYT n ν`. -/
noncomputable def triEquiv {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) :
    TriArray (fun _ ↦ True) P_diag n ≃ Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 :=
  (triArrayLiftSkewBot hbot n).trans <|
    (skewTriEquiv F hU hDiag n ⊥).trans <|
      Equiv.sigmaCongrRight fun ν ↦ TauCeti.BoundedSkewSSYT.botEquiv n ν.1

/-- Exact weight preservation for `triEquiv`: `(triEquiv ... C).2.weight = triWeight C`. -/
theorem triEquiv_weight {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) (C : TriArray (fun _ ↦ True) P_diag n) (r : Fin n) :
    (triEquiv F hU hDiag hbot n C).2.weight r =
      C.1 r r + (∑ j ∈ Finset.Ioi r, C.1 r j) + (∑ i ∈ Finset.Iio r, C.1 i r) := by
  dsimp only [triEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight, Equiv.coe_fn_mk]
  rw [DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv _) r, skewTriEquiv_weight]
  dsimp only [triArrayLiftSkewBot, Equiv.coe_fn_mk]
  rw [default_skew_bot_weight, Finsupp.coe_zero, Pi.zero_apply, zero_add]

theorem triEquiv_weight_eq {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) (C : TriArray (fun _ ↦ True) P_diag n) :
    (triEquiv F hU hDiag hbot n C).2.weight = triWeight C := by
  ext r; rw [triWeight_apply, triEquiv_weight]

/-- Straight triangular dual growth bijection (`lam = ⊥`) between `{0, 1}`-off-diagonal
upper-triangular arrays `C` and pairs `(ν, P)` with `ν ∈ X` and `P ∈ BoundedSSYT n ν`. -/
noncomputable def triDualEquiv {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) :
    TriArray (· ≤ 1) P_diag n ≃ Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 :=
  have hbot' : (⊥ : YoungDiagram) ∈ YoungDiagram.transpose ⁻¹' X := by
    simpa only [Set.mem_preimage, transpose_bot_yd] using hbot
  let eBot :
      (Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
          TriArray (· ≤ 1) P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 ⊥) ≃
        (Σ μ₀ : {μ // μ ∈ YoungDiagram.transpose ⁻¹' X},
          TriArray (· ≤ 1) P_diag n ×
            TauCeti.BoundedSkewSSYT n μ₀.1 (⊥ : YoungDiagram).transpose) :=
    Equiv.sigmaCongrRight fun μ₀ ↦ Equiv.prodCongr (Equiv.refl _)
      (Equiv.cast (congrArg (TauCeti.BoundedSkewSSYT n μ₀.1) transpose_bot_yd.symm))
  (triArrayLiftSkewBot hbot' n).trans <| eBot.trans <|
    (skewTriDualEquiv Fstar hU hDiag n ⊥).trans <|
      Equiv.sigmaCongrRight fun ν ↦ TauCeti.BoundedSkewSSYT.botEquiv n ν.1

/-- Exact weight preservation for `triDualEquiv`: `(triDualEquiv ... C).2.weight = triWeight C`. -/
theorem triDualEquiv_weight {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) (C : TriArray (· ≤ 1) P_diag n) (r : Fin n) :
    (triDualEquiv Fstar hU hDiag hbot n C).2.weight r =
      C.1 r r + (∑ j ∈ Finset.Ioi r, C.1 r j) + (∑ i ∈ Finset.Iio r, C.1 i r) := by
  dsimp only [triDualEquiv, triArrayLiftSkewBot, Equiv.trans_apply, Equiv.sigmaCongrRight,
    Equiv.prodCongr, Equiv.refl, Equiv.coe_fn_mk, Prod.map, id_eq]
  rw [DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv _) r, skewTriDualEquiv_weight,
    weight_cast_right transpose_bot_yd.symm _ r, default_skew_bot_weight,
    Finsupp.coe_zero, Pi.zero_apply, zero_add]

theorem triDualEquiv_weight_eq {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (hU : IsUniformIndexSet indexSet)
    {P_diag : ℕ → Prop} (hDiag : ∀ c, P_diag c ↔ ∀ lam' d, d ∈ indexSet lam' (d + c))
    (hbot : (⊥ : YoungDiagram) ∈ X) (n : ℕ) (C : TriArray (· ≤ 1) P_diag n) :
    (triDualEquiv Fstar hU hDiag hbot n C).2.weight = triWeight C := by
  ext r; rw [triWeight_apply, triDualEquiv_weight]

/-! ### 2. Combinatorial Coefficient Expansions and Bijective Proofs -/

private def upperOffSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2

private lemma triWeight_eq_sum {P_off P_diag : ℕ → Prop} {n : ℕ}
    (C : TriArray P_off P_diag n) :
    triWeight C =
      (∑ i : Fin n, C.1 i i • Finsupp.single i 1) +
        ∑ p ∈ upperOffSet n, C.1 p.1 p.2 • (Finsupp.single p.1 1 + Finsupp.single p.2 1) := by
  ext r
  rw [triWeight_apply, Finsupp.add_apply, Finsupp.coe_finsetSum, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul,
    mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 : (∑ p ∈ upperOffSet n, if p.1 = r then C.1 p.1 p.2 else 0) =
      ∑ j ∈ Finset.Ioi r, C.1 r j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun j hj ↦ ⟨(r, j), ?_, rfl⟩) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, upperOffSet, Finset.mem_univ, true_and] at hp
      exact Finset.mem_Ioi.mpr (hp.2 ▸ hp.1)
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · simp only [Finset.mem_Ioi] at hj
      simp only [Finset.mem_filter, upperOffSet, Finset.mem_univ, true_and]
      exact ⟨hj, trivial⟩
    · simp only [Finset.mem_filter] at hp; rw [hp.2]
  have h2 : (∑ p ∈ upperOffSet n, if p.2 = r then C.1 p.1 p.2 else 0) =
      ∑ i ∈ Finset.Iio r, C.1 i r := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i hi ↦ ⟨(i, r), ?_, rfl⟩) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, upperOffSet, Finset.mem_univ, true_and] at hp
      exact Finset.mem_Iio.mpr (hp.2 ▸ hp.1)
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
    · simp only [Finset.mem_Iio] at hi
      simp only [Finset.mem_filter, upperOffSet, Finset.mem_univ, true_and]
      exact ⟨hi, trivial⟩
    · simp only [Finset.mem_filter] at hp; rw [hp.2]
  rw [h1, h2, add_assoc]

private def triArrayEquivDiagOff (P_off P_diag : ℕ → Prop) (n : ℕ) :
    TriArray P_off P_diag n ≃
      (Fin n → {c : ℕ // P_diag c}) × (↥(upperOffSet n) → {c : ℕ // P_off c}) where
  toFun C :=
    (fun i ↦ ⟨C.1 i i, C.2.2.2 i⟩,
     fun p ↦ ⟨C.1 p.1.1 p.1.2, C.2.2.1 p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2⟩)
  invFun du :=
    ⟨fun i j ↦ if h : i < j then
        (du.2 ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
      else if i = j then (du.1 i).1 else 0,
     fun i j hij ↦ by simp [not_lt.mpr hij.le, hij.ne'],
     fun i j hij ↦ by dsimp only; split_ifs; exact (du.2 _).2,
     fun i ↦ by
       dsimp only
       simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
       exact (du.1 i).2⟩
  left_inv C := Subtype.ext (funext fun i ↦ funext fun j ↦ by
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2; simp
      · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        simp [h1, h2, (C.2.1 i j h3).symm])
  right_inv du := by
    refine Prod.ext (funext fun i ↦ Subtype.ext (by simp)) (funext fun p ↦ Subtype.ext ?_)
    have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
    simp [hp]

private lemma triWeight_triArrayEquivDiagOff_symm {P_off P_diag : ℕ → Prop} {n : ℕ}
    (d : Fin n → {c : ℕ // P_diag c}) (u : ↥(upperOffSet n) → {c : ℕ // P_off c}) :
    triWeight ((triArrayEquivDiagOff P_off P_diag n).symm (d, u)) =
      (∑ i : Fin n, (d i).1 • Finsupp.single i 1) +
        ∑ p : ↥(upperOffSet n), (u p).1 • (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) := by
  rw [triWeight_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [triArrayEquivDiagOff]
  · rw [← Finset.sum_attach (upperOffSet n)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
    change ((triArrayEquivDiagOff P_off P_diag n).symm (d, u)).1 p.1.1 p.1.2 • _ = _
    simp [triArrayEquivDiagOff, hp]

private lemma coeff_prod_eq_card_fiber {α K : Type*} [CommRing K] {n : ℕ}
    (s : Finset α) (F : α → MvPowerSeries (Fin n) K) (P : α → ℕ → Prop)
    (v : α → (Fin n →₀ ℕ)) (hv : ∀ a ∈ s, ∃ r : Fin n, 0 < v a r)
    (hF₁ : ∀ a ∈ s, ∀ c : ℕ, P a c → MvPowerSeries.coeff (c • v a) (F a) = 1)
    (hF₀ : ∀ a ∈ s, ∀ d : Fin n →₀ ℕ,
      (∀ c : ℕ, P a c → d ≠ c • v a) → MvPowerSeries.coeff d (F a) = 0)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (∏ a ∈ s, F a) =
      (Nat.card {f : (a : ↥s) → {c : ℕ // P a.1 c} // ∑ a : ↥s, (f a).1 • v a.1 = e} : K) ∧
      Finite {f : (a : ↥s) → {c : ℕ // P a.1 c} // ∑ a : ↥s, (f a).1 • v a.1 = e} := by
  classical
  let good := (s.finsuppAntidiag e).filter fun l ↦ ∀ a ∈ s, ∃ c : ℕ, P a c ∧ l a = c • v a
  have huniq : ∀ a ∈ s, ∀ c₁ c₂ : ℕ, c₁ • v a = c₂ • v a → c₁ = c₂ := by
    intro a ha c₁ c₂ h12
    obtain ⟨r, hr⟩ := hv a ha
    have h12r : c₁ * v a r = c₂ * v a r := by
      simpa only [Finsupp.smul_apply, smul_eq_mul] using congrArg (· r) h12
    exact mul_right_cancel₀ hr.ne' h12r
  let E : ↥good ≃ {f : (a : ↥s) → {c : ℕ // P a.1 c} // ∑ a : ↥s, (f a).1 • v a.1 = e} :=
    { toFun := fun ⟨l, hl⟩ ↦
        have hlg := Finset.mem_filter.mp hl
        ⟨fun a ↦ ⟨Classical.choose (hlg.2 a.1 a.2), (Classical.choose_spec (hlg.2 a.1 a.2)).1⟩,
          by
            have hsum : (∑ a : ↥s, (Classical.choose (hlg.2 a.1 a.2)) • v a.1) =
                ∑ a ∈ s, l a := by
              rw [← Finset.sum_coe_sort s (fun a ↦ l a)]
              exact Finset.sum_congr rfl fun a _ ↦
                (Classical.choose_spec (hlg.2 a.1 a.2)).2.symm
            exact hsum.trans (Finset.mem_finsuppAntidiag.mp hlg.1).1⟩
      invFun := fun ⟨f, hf⟩ ↦
        let l : α →₀ (Fin n →₀ ℕ) := ∑ a : ↥s, Finsupp.single a.1 ((f a).1 • v a.1)
        have hl_at : ∀ (b : α) (hb : b ∈ s), l b = (f ⟨b, hb⟩).1 • v b := fun b hb ↦ by
          dsimp only [l]
          rw [Finsupp.coe_finsetSum, Finset.sum_apply,
            Finset.sum_eq_single ⟨b, hb⟩
              (fun a _ ha ↦ by simp [show a.1 ≠ b from fun h ↦ ha (Subtype.ext h)])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        have hl_supp : l.support ⊆ s := by
          intro b hb
          rw [Finsupp.mem_support_iff] at hb
          by_contra hns
          apply hb
          dsimp only [l]
          rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
          intro a _; simp [show a.1 ≠ b from fun h ↦ hns (h ▸ a.2)]
        have hl_sum : s.sum l = e := by
          rw [← Finset.sum_coe_sort s (fun a ↦ l a)]
          exact (Finset.sum_congr rfl fun a _ ↦ hl_at a.1 a.2).trans hf
        ⟨l, Finset.mem_filter.mpr
          ⟨Finset.mem_finsuppAntidiag.mpr ⟨hl_sum, hl_supp⟩,
            fun b hb ↦ ⟨(f ⟨b, hb⟩).1, (f ⟨b, hb⟩).2, hl_at b hb⟩⟩⟩
      left_inv := fun ⟨l, hl⟩ ↦ Subtype.ext (Finsupp.ext fun b ↦ by
        dsimp only
        by_cases hb : b ∈ s
        · rw [Finsupp.coe_finsetSum, Finset.sum_apply,
            Finset.sum_eq_single ⟨b, hb⟩
              (fun a _ ha ↦ by simp [show a.1 ≠ b from fun h ↦ ha (Subtype.ext h)])
              (fun h ↦ absurd (Finset.mem_univ _) h),
            Finsupp.single_eq_same]
          exact (Classical.choose_spec ((Finset.mem_filter.mp hl).2 b hb)).2.symm
        · have hl0 : l b = 0 := Finsupp.notMem_support_iff.mp fun h ↦
            hb ((Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp hl).1).2 h)
          rw [hl0, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
          intro a _; simp [show a.1 ≠ b from fun h ↦ hb (h ▸ a.2)])
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun a ↦ Subtype.ext (huniq a.1 a.2 _ _ <| by
        dsimp only
        have hl_eq : (∑ b : ↥s, Finsupp.single b.1 ((f b).1 • v b.1)) a.1 =
            (f a).1 • v a.1 := by
          rw [Finsupp.coe_finsetSum, Finset.sum_apply,
            Finset.sum_eq_single a
              (fun b _ hb ↦ by simp [show b.1 ≠ a.1 from fun h ↦ hb (Subtype.ext h)])
              (fun h ↦ absurd (Finset.mem_univ _) h),
            Finsupp.single_eq_same]
        have hex : ∃ c : ℕ, P a.1 c ∧
            (∑ b : ↥s, Finsupp.single b.1 ((f b).1 • v b.1)) a.1 = c • v a.1 :=
          ⟨(f a).1, (f a).2, hl_eq⟩
        exact (Classical.choose_spec hex).2.symm.trans hl_eq)) }
  refine ⟨?_, Finite.of_equiv ↥good E⟩
  rw [MvPowerSeries.coeff_prod]
  have hsum : (∑ l ∈ s.finsuppAntidiag e, ∏ a ∈ s, MvPowerSeries.coeff (l a) (F a)) =
      ∑ l ∈ good, (1 : K) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun l ↦ ∀ a ∈ s, ∃ c : ℕ, P a c ∧ l a = c • v a)
        (s.finsuppAntidiag e))]
    · refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_eq_one fun a ha ↦ ?_
      obtain ⟨c, hPc, hlc⟩ := (Finset.mem_filter.mp hl).2 a ha
      rw [hlc]; exact hF₁ a ha c hPc
    · intro l hl hng
      rw [Finset.mem_filter] at hng
      have hnot : ¬ ∀ a ∈ s, ∃ c : ℕ, P a c ∧ l a = c • v a := fun h ↦ hng ⟨hl, h⟩
      push Not at hnot
      obtain ⟨a, ha, hac⟩ := hnot
      exact Finset.prod_eq_zero ha (hF₀ a ha (l a) hac)
  have hcard : (good.card : K) = (Nat.card ↥good : K) := by
    rw [← Fintype.card_coe good, ← Nat.card_eq_fintype_card]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.card_congr E]

private lemma coeff_diag_mul_off_eq_card_triArray {K : Type*} [CommRing K] {n : ℕ}
    (P_off P_diag : ℕ → Prop)
    (D : Fin n → MvPowerSeries (Fin n) K) (E : Fin n × Fin n → MvPowerSeries (Fin n) K)
    (hD₁ : ∀ i c, P_diag c → MvPowerSeries.coeff (c • Finsupp.single i 1) (D i) = 1)
    (hD₀ : ∀ i d, (∀ c, P_diag c → d ≠ c • Finsupp.single i 1) → MvPowerSeries.coeff d (D i) = 0)
    (hE₁ : ∀ p ∈ upperOffSet n, ∀ c, P_off c →
      MvPowerSeries.coeff (c • (Finsupp.single p.1 1 + Finsupp.single p.2 1)) (E p) = 1)
    (hE₀ : ∀ p ∈ upperOffSet n, ∀ d,
      (∀ c, P_off c → d ≠ c • (Finsupp.single p.1 1 + Finsupp.single p.2 1)) →
        MvPowerSeries.coeff d (E p) = 0)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e ((∏ i : Fin n, D i) * ∏ p ∈ upperOffSet n, E p) =
      (Nat.card {C : TriArray P_off P_diag n // triWeight C = e} : K) ∧
      Finite {C : TriArray P_off P_diag n // triWeight C = e} := by
  classical
  let s := (Finset.univ : Finset (Fin n)).disjSum (upperOffSet n)
  let G : Fin n ⊕ Fin n × Fin n → MvPowerSeries (Fin n) K := Sum.elim D E
  let P : Fin n ⊕ Fin n × Fin n → ℕ → Prop := Sum.elim (fun _ ↦ P_diag) (fun _ ↦ P_off)
  let v : Fin n ⊕ Fin n × Fin n → (Fin n →₀ ℕ) :=
    Sum.elim (fun i ↦ Finsupp.single i 1) (fun p ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1)
  have hprod : (∏ i : Fin n, D i) * ∏ p ∈ upperOffSet n, E p = ∏ x ∈ s, G x :=
    (Finset.prod_disjSum Finset.univ (upperOffSet n) G).symm
  obtain ⟨hc, hfin⟩ := coeff_prod_eq_card_fiber s G P v
    (by
      rintro (i | p) _
      · exact ⟨i, by simp [v]⟩
      · exact ⟨p.1, by simp [v]⟩)
    (by
      rintro (i | p) ha c hPc
      · exact hD₁ i c hPc
      · exact hE₁ p (by simpa [s] using ha) c hPc)
    (by
      rintro (i | p) ha d hd
      · exact hD₀ i d hd
      · exact hE₀ p (by simpa [s] using ha) d hd) e
  let idxE : ↥s ≃ Fin n ⊕ ↥(upperOffSet n) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl i => Sum.inl i
        | Sum.inr p => Sum.inr ⟨p, by simpa [s] using hx⟩
      invFun := Sum.elim
        (fun i ↦ ⟨Sum.inl i, Finset.mem_disjSum.mpr (Or.inl ⟨i, Finset.mem_univ _, rfl⟩)⟩)
        (fun p ↦ ⟨Sum.inr p.1, Finset.mem_disjSum.mpr (Or.inr ⟨p.1, p.2, rfl⟩)⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with i | p <;> rfl
      right_inv := fun x ↦ by rcases x with i | p <;> rfl }
  let pairEquiv : ((x : ↥s) → {c : ℕ // P x.1 c}) ≃
      (Fin n → {c : ℕ // P_diag c}) × (↥(upperOffSet n) → {c : ℕ // P_off c}) :=
    { toFun := fun f ↦
        (fun i ↦ ⟨(f (idxE.symm (Sum.inl i))).1, (f (idxE.symm (Sum.inl i))).2⟩,
         fun p ↦ ⟨(f (idxE.symm (Sum.inr p))).1, (f (idxE.symm (Sum.inr p))).2⟩)
      invFun := fun du ⟨x, hx⟩ ↦ match x with
        | Sum.inl i => ⟨(du.1 i).1, (du.1 i).2⟩
        | Sum.inr p => ⟨(du.2 ⟨p, by simpa [s] using hx⟩).1, (du.2 _).2⟩
      left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by rcases x with i | p <;> rfl
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  have hwt : ∀ f : (x : ↥s) → {c : ℕ // P x.1 c},
      triWeight ((triArrayEquivDiagOff P_off P_diag n).symm (pairEquiv f)) =
        ∑ x : ↥s, (f x).1 • v x.1 := by
    intro f
    rw [triWeight_triArrayEquivDiagOff_symm, ← Equiv.sum_comp idxE.symm, Fintype.sum_sum_type]
    rfl
  let fibE : {f : (x : ↥s) → {c : ℕ // P x.1 c} // ∑ x : ↥s, (f x).1 • v x.1 = e} ≃
      {C : TriArray P_off P_diag n // triWeight C = e} :=
    Equiv.subtypeEquiv (pairEquiv.trans (triArrayEquivDiagOff P_off P_diag n).symm)
      fun f ↦ by simp [hwt f]
  exact ⟨hprod ▸ hc.trans (congrArg Nat.cast (Nat.card_congr fibE)), Finite.of_equiv _ fibE⟩

private lemma coeff_rename_fin1_smul {K : Type*} [CommRing K] {n : ℕ} (i : Fin n)
    (g : MvPowerSeries (Fin 1) K) (c : ℕ) :
    MvPowerSeries.coeff (c • Finsupp.single i 1)
      (MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) =
      MvPowerSeries.coeff (Finsupp.single 0 c) g := by
  let emb : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have h1 : c • Finsupp.single i 1 = Finsupp.embDomain emb (Finsupp.single 0 c) := by
    rw [Finsupp.embDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  rw [h1]
  exact MvPowerSeries.coeff_embDomain_rename emb g (Finsupp.single 0 c)

private lemma coeff_rename_fin1_ne {K : Type*} [CommRing K] {n : ℕ} (i : Fin n)
    (g : MvPowerSeries (Fin 1) K) {d : Fin n →₀ ℕ}
    (hd : ∀ c : ℕ, d ≠ c • Finsupp.single i 1) :
    MvPowerSeries.coeff d (MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) = 0 := by
  refine MvPowerSeries.coeff_rename_eq_zero _ g ?_
  rintro ⟨e, he⟩
  have he0 : e = Finsupp.single 0 (e 0) := Finsupp.ext fun s ↦ by fin_cases s; simp
  have hmap : Finsupp.mapDomain (fun _ : Fin 1 ↦ i) e = e 0 • Finsupp.single i 1 := by
    conv_lhs => rw [he0]
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact hd (e 0) (he.symm.trans hmap)

private lemma coeff_substPair_invOneSubXY_smul {K : Type*} [CommRing K] {n : ℕ}
    {p : Fin n × Fin n} (hp : p.1 < p.2) (c : ℕ) :
    MvPowerSeries.coeff (c • (Finsupp.single p.1 1 + Finsupp.single p.2 1))
      (MvPowerSeries.substPair (invOneSubXY K) p.1 p.2) = 1 := by
  classical
  let d : Fin n →₀ ℕ := c • (Finsupp.single p.1 1 + Finsupp.single p.2 1)
  change MvPowerSeries.coeff d (MvPowerSeries.substPair (invOneSubXY K) p.1 p.2) = 1
  rw [MvPowerSeries.coeff_substPair_of_ne hp.ne]
  have h1 : d p.1 = c := by simp [d, hp.ne.symm]
  have h2 : d p.2 = c := by simp [d, hp.ne]
  rw [h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd (smul_add c _ _) h), coeff_invOneSubXY]
  simp

private lemma coeff_substPair_invOneSubXY_ne {K : Type*} [CommRing K] {n : ℕ}
    {p : Fin n × Fin n} (hp : p.1 < p.2) {d : Fin n →₀ ℕ}
    (hd : ∀ c : ℕ, d ≠ c • (Finsupp.single p.1 1 + Finsupp.single p.2 1)) :
    MvPowerSeries.coeff d (MvPowerSeries.substPair (invOneSubXY K) p.1 p.2) = 0 := by
  classical
  rw [MvPowerSeries.coeff_substPair_of_ne hp.ne]
  split_ifs with he
  · rw [coeff_invOneSubXY, ite_eq_right_iff]
    intro h12
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h12
    exact absurd (he.trans (by rw [← h12, ← smul_add])) (hd (d p.1))
  · rfl

private lemma coeff_one_add_X_mul_X_smul {K : Type*} [CommRing K] {n : ℕ}
    {p : Fin n × Fin n} (hp : p.1 < p.2) {c : ℕ} (hc : c ≤ 1) :
    MvPowerSeries.coeff (c • (Finsupp.single p.1 1 + Finsupp.single p.2 1))
      (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2 : MvPowerSeries (Fin n) K) = 1 := by
  have hmul : (MvPowerSeries.X p.1 * MvPowerSeries.X p.2 : MvPowerSeries (Fin n) K) =
      MvPowerSeries.monomial (Finsupp.single p.1 1 + Finsupp.single p.2 1) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
  have hnz : Finsupp.single p.1 1 + Finsupp.single p.2 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (· p.1) h0; simp [hp.ne.symm] at this
  rw [map_add, MvPowerSeries.coeff_one, hmul, MvPowerSeries.coeff_monomial]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp [hnz.symm]
  · simp [hnz]

private lemma coeff_one_add_X_mul_X_ne {K : Type*} [CommRing K] {n : ℕ}
    {p : Fin n × Fin n} {d : Fin n →₀ ℕ}
    (hd : ∀ c : ℕ, c ≤ 1 → d ≠ c • (Finsupp.single p.1 1 + Finsupp.single p.2 1)) :
    MvPowerSeries.coeff d
      (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2 : MvPowerSeries (Fin n) K) = 0 := by
  have hmul : (MvPowerSeries.X p.1 * MvPowerSeries.X p.2 : MvPowerSeries (Fin n) K) =
      MvPowerSeries.monomial (Finsupp.single p.1 1 + Finsupp.single p.2 1) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [map_add, MvPowerSeries.coeff_one, hmul, MvPowerSeries.coeff_monomial,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd (by simp [h0]) (hd 0 (by omega))),
    ite_eq_right_iff.mpr (fun h1 ↦ absurd (by simp [h1]) (hd 1 le_rfl)), add_zero]

private lemma coeff_one_add_X_sq_smul {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) {c : ℕ}
    (hc : c = 0 ∨ c = 2) :
    MvPowerSeries.coeff (c • Finsupp.single i 1)
      (1 + MvPowerSeries.X i ^ 2 : MvPowerSeries (Fin n) K) = 1 := by
  have hsq : (MvPowerSeries.X i ^ 2 : MvPowerSeries (Fin n) K) =
      MvPowerSeries.monomial (Finsupp.single i 2) 1 := by
    rw [sq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]
  rw [map_add, MvPowerSeries.coeff_one, hsq, MvPowerSeries.coeff_monomial]
  rcases hc with rfl | rfl
  · rw [zero_smul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd (congrArg (· i) h0) (by simp)), add_zero]
  · simp

private lemma coeff_one_add_X_sq_ne {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) {d : Fin n →₀ ℕ}
    (hd : ∀ c : ℕ, c = 0 ∨ c = 2 → d ≠ c • Finsupp.single i 1) :
    MvPowerSeries.coeff d (1 + MvPowerSeries.X i ^ 2 : MvPowerSeries (Fin n) K) = 0 := by
  have hsq : (MvPowerSeries.X i ^ 2 : MvPowerSeries (Fin n) K) =
      MvPowerSeries.monomial (2 • Finsupp.single i 1) 1 := by
    rw [sq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one, two_smul]
  rw [map_add, MvPowerSeries.coeff_one, hsq, MvPowerSeries.coeff_monomial,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd (by simp [h0]) (hd 0 (Or.inl rfl))),
    ite_eq_right_iff.mpr (fun h1 ↦ absurd (by simp [h1]) (hd 2 (Or.inr rfl))), add_zero]

private lemma coeff_littlewoodEvenColProd_aux (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodEvenColProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) (· = 0) n // triWeight C = e} : K) ∧
      Finite {C : TriArray (fun _ ↦ True) (· = 0) n // triWeight C = e} := by
  rw [littlewoodEvenColProd_def,
    show ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        MvPowerSeries.substPair (invOneSubXY K) p.1 p.2 =
      (∏ _ : Fin n, (1 : MvPowerSeries (Fin n) K)) *
        ∏ p ∈ upperOffSet n, MvPowerSeries.substPair (invOneSubXY K) p.1 p.2 by
      rw [Finset.prod_const_one, one_mul]; rfl]
  refine coeff_diag_mul_off_eq_card_triArray (fun _ ↦ True) (· = 0)
    (fun _ ↦ 1) (fun p ↦ MvPowerSeries.substPair (invOneSubXY K) p.1 p.2)
    (fun _ _ hc ↦ by subst hc; simp)
    (fun _ d hd ↦ by
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff]
      exact fun h0 ↦ absurd h0 (by simpa using hd 0 rfl))
    (fun p hp c _ ↦ coeff_substPair_invOneSubXY_smul (Finset.mem_filter.mp hp).2 c)
    (fun p hp d hd ↦ coeff_substPair_invOneSubXY_ne (Finset.mem_filter.mp hp).2
      fun c ↦ hd c trivial) e

/-- Coefficient expansion of `littlewoodEvenColProd` as counting `TriArray (fun _ ↦ True) (· = 0)`.
-/
theorem coeff_littlewoodEvenColProd (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodEvenColProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) (· = 0) n // triWeight C = e} : K) :=
  (coeff_littlewoodEvenColProd_aux K n e).1

private lemma coeff_littlewoodAllProd_aux (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodAllProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) (fun _ ↦ True) n // triWeight C = e} : K) ∧
      Finite {C : TriArray (fun _ ↦ True) (fun _ ↦ True) n // triWeight C = e} := by
  rw [littlewoodAllProd_def, littlewoodEvenColProd_def]
  refine coeff_diag_mul_off_eq_card_triArray (fun _ ↦ True) (fun _ ↦ True)
    (fun i ↦ MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubX K))
    (fun p ↦ MvPowerSeries.substPair (invOneSubXY K) p.1 p.2)
    (fun i c _ ↦ by rw [coeff_rename_fin1_smul, coeff_invOneSubX])
    (fun i d hd ↦ coeff_rename_fin1_ne i _ fun c ↦ hd c trivial)
    (fun p hp c _ ↦ coeff_substPair_invOneSubXY_smul (Finset.mem_filter.mp hp).2 c)
    (fun p hp d hd ↦ coeff_substPair_invOneSubXY_ne (Finset.mem_filter.mp hp).2
      fun c ↦ hd c trivial) e

/-- Coefficient expansion of `littlewoodAllProd` as counting
`TriArray (fun _ ↦ True) (fun _ ↦ True)`. -/
theorem coeff_littlewoodAllProd (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodAllProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) (fun _ ↦ True) n // triWeight C = e} : K) :=
  (coeff_littlewoodAllProd_aux K n e).1

private lemma coeff_littlewoodEvenRowProd_aux (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodEvenRowProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) Even n // triWeight C = e} : K) ∧
      Finite {C : TriArray (fun _ ↦ True) Even n // triWeight C = e} := by
  classical
  rw [littlewoodEvenRowProd_def, littlewoodEvenColProd_def]
  refine coeff_diag_mul_off_eq_card_triArray (fun _ ↦ True) Even
    (fun i ↦ MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubXSq K))
    (fun p ↦ MvPowerSeries.substPair (invOneSubXY K) p.1 p.2)
    (fun i c hc ↦ by
      rw [coeff_rename_fin1_smul, coeff_invOneSubXSq, Finsupp.single_eq_same (a := (0 : Fin 1)),
        ite_eq_left_iff.mpr fun hnc ↦ absurd hc hnc])
    (fun i d hd ↦ by
      by_cases h : ∃ c : ℕ, d = c • Finsupp.single i 1
      · obtain ⟨c, rfl⟩ := h
        rw [coeff_rename_fin1_smul, coeff_invOneSubXSq, Finsupp.single_eq_same (a := (0 : Fin 1))]
        exact ite_eq_right_iff.mpr fun hcev ↦ absurd rfl (hd c hcev)
      · exact coeff_rename_fin1_ne i _ fun c hc ↦ h ⟨c, hc⟩)
    (fun p hp c _ ↦ coeff_substPair_invOneSubXY_smul (Finset.mem_filter.mp hp).2 c)
    (fun p hp d hd ↦ coeff_substPair_invOneSubXY_ne (Finset.mem_filter.mp hp).2
      fun c ↦ hd c trivial) e

/-- Coefficient expansion of `littlewoodEvenRowProd` as counting `TriArray (fun _ ↦ True) Even`. -/
theorem coeff_littlewoodEvenRowProd (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodEvenRowProd K n) =
      (Nat.card {C : TriArray (fun _ ↦ True) Even n // triWeight C = e} : K) :=
  (coeff_littlewoodEvenRowProd_aux K n e).1

private lemma coeff_littlewoodOneAsymProd_aux (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodOneAsymProd K n) =
      (Nat.card {C : TriArray (· ≤ 1) (· = 0) n // triWeight C = e} : K) ∧
      Finite {C : TriArray (· ≤ 1) (· = 0) n // triWeight C = e} := by
  rw [littlewoodOneAsymProd_def,
    show ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2 : MvPowerSeries (Fin n) K) =
      (∏ _ : Fin n, (1 : MvPowerSeries (Fin n) K)) *
        ∏ p ∈ upperOffSet n, (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2) by
      rw [Finset.prod_const_one, one_mul]; rfl]
  refine coeff_diag_mul_off_eq_card_triArray (· ≤ 1) (· = 0)
    (fun _ ↦ 1) (fun p ↦ 1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2)
    (fun _ _ hc ↦ by subst hc; simp)
    (fun _ d hd ↦ by
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff]
      exact fun h0 ↦ absurd h0 (by simpa using hd 0 rfl))
    (fun p hp _ hc ↦ coeff_one_add_X_mul_X_smul (Finset.mem_filter.mp hp).2 hc)
    (fun p _ _ hd ↦ coeff_one_add_X_mul_X_ne hd) e

/-- Coefficient expansion of `littlewoodOneAsymProd` as counting `TriArray (· ≤ 1) (· = 0)`. -/
theorem coeff_littlewoodOneAsymProd (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodOneAsymProd K n) =
      (Nat.card {C : TriArray (· ≤ 1) (· = 0) n // triWeight C = e} : K) :=
  (coeff_littlewoodOneAsymProd_aux K n e).1

private lemma coeff_littlewoodNegOneAsymProd_aux (K : Type*) [CommRing K] (n : ℕ)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodNegOneAsymProd K n) =
      (Nat.card {C : TriArray (· ≤ 1) (fun c ↦ c = 0 ∨ c = 2) n // triWeight C = e} : K) ∧
      Finite {C : TriArray (· ≤ 1) (fun c ↦ c = 0 ∨ c = 2) n // triWeight C = e} := by
  rw [littlewoodNegOneAsymProd_def, littlewoodOneAsymProd_def]
  refine coeff_diag_mul_off_eq_card_triArray (· ≤ 1) (fun c ↦ c = 0 ∨ c = 2)
    (fun i ↦ 1 + MvPowerSeries.X i ^ 2) (fun p ↦ 1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2)
    (fun i _ hc ↦ coeff_one_add_X_sq_smul i hc)
    (fun i _ hd ↦ coeff_one_add_X_sq_ne i hd)
    (fun p hp _ hc ↦ coeff_one_add_X_mul_X_smul (Finset.mem_filter.mp hp).2 hc)
    (fun p _ _ hd ↦ coeff_one_add_X_mul_X_ne hd) e

/-- Coefficient expansion of `littlewoodNegOneAsymProd` as counting
`TriArray (· ≤ 1) (fun c ↦ c = 0 ∨ c = 2)`. -/
theorem coeff_littlewoodNegOneAsymProd (K : Type*) [CommRing K] (n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (littlewoodNegOneAsymProd K n) =
      (Nat.card {C : TriArray (· ≤ 1) (fun c ↦ c = 0 ∨ c = 2) n // triWeight C = e} : K) :=
  (coeff_littlewoodNegOneAsymProd_aux K n e).1

private lemma coeff_seriesFinsum_skew_card_core {K : Type*} [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)]
    (T : YoungDiagram → Type*) [∀ ν, Finite (T ν)] (wt : ∀ ν, T ν → Fin n →₀ ℕ)
    (F : YoungDiagram → MvPowerSeries (Fin n) K) (d : Fin n →₀ ℕ) (S : Finset YoungDiagram)
    (hF : ∀ ν, MvPowerSeries.coeff d (F ν) =
      if ν ∈ X then (Nat.card {t : T ν // wt ν t = d} : K) else 0)
    (hmem : ∀ ν (t : T ν), wt ν t = d → ν ∈ S) :
    MvPowerSeries.coeff d (seriesFinsum F) =
      (Nat.card {y : (Σ ν : {ν // ν ∈ X}, T ν.1) // wt y.1.1 y.2 = d} : K) ∧
      Finite {y : (Σ ν : {ν // ν ∈ X}, T ν.1) // wt y.1.1 y.2 = d} := by
  classical
  let SX : Finset YoungDiagram := S.filter (· ∈ X)
  have hsupp : (Function.support fun ν ↦ MvPowerSeries.coeff d (F ν)) ⊆ (SX : Set YoungDiagram)
    := by
    intro ν hν
    rw [Function.mem_support, hF] at hν
    by_cases hX : ν ∈ X
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hX hn)] at hν
      have hne : Nat.card {t : T ν // wt ν t = d} ≠ 0 := fun hz ↦ hν (by rw [hz, Nat.cast_zero])
      obtain ⟨t, ht⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne) |>.1
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem ν t ht, hX⟩)
    · exact absurd (by simp [hX]) hν
  have heq : (Σ ν : ↥SX, {t : T ν.1 // wt ν.1 t = d}) ≃
      {y : (Σ ν : {ν // ν ∈ X}, T ν.1) // wt y.1.1 y.2 = d} :=
    { toFun := fun ⟨⟨ν, hν⟩, ⟨t, ht⟩⟩ ↦ ⟨⟨⟨ν, (Finset.mem_filter.mp hν).2⟩, t⟩, ht⟩
      invFun := fun ⟨⟨⟨ν, hν⟩, t⟩, ht⟩ ↦
        ⟨⟨ν, Finset.mem_filter.mpr ⟨hmem ν t ht, hν⟩⟩, ⟨t, ht⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨?_, Finite.of_equiv _ heq⟩
  rw [coeff_seriesFinsum, finsum_eq_sum_of_support_subset _ hsupp]
  have hsum : (∑ ν ∈ SX, MvPowerSeries.coeff d (F ν)) =
      ∑ ν ∈ SX, (Nat.card {t : T ν // wt ν t = d} : K) := by
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [hF, ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_filter.mp hν).2 hn)]
  have _ : ∀ ν : ↥SX, Fintype {t : T ν.1 // wt ν.1 t = d} := fun _ ↦ Fintype.ofFinite _
  have hcard : ∀ ν : ↥SX, Nat.card {t : T ν.1 // wt ν.1 t = d} =
      Fintype.card {t : T ν.1 // wt ν.1 t = d} := fun _ ↦ Nat.card_eq_fintype_card
  rw [hsum, ← Finset.sum_coe_sort SX (fun ν ↦ (Nat.card {t : T ν // wt ν t = d} : K))]
  simp_rw [hcard]
  rw [← Nat.cast_sum, ← Fintype.card_sigma, ← Nat.card_eq_fintype_card, Nat.card_congr heq]

private lemma coeff_seriesFinsum_skewUp_eq_card (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (lam : YoungDiagram) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (seriesFinsum fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      (Nat.card {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1 //
        y.2.weight = d} : K) ∧
      Finite {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1 // y.2.weight = d} :=
  coeff_seriesFinsum_skew_card_core n X (fun ν ↦ TauCeti.BoundedSkewSSYT n lam ν)
    (fun _ P ↦ P.weight) _ d (diagramsOfCard (lam.card + ∑ i : Fin n, d i))
    (fun ν ↦ by
      split_ifs
      · exact TauCeti.coeff_skewSchurPoly d
      · exact MvPowerSeries.coeff_zero d)
    (fun ν P hP ↦ by
      have hle : lam.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr P.1.le)
      have hwt := TauCeti.BoundedSkewSSYT.sum_weight P
      rw [hP] at hwt; exact mem_diagramsOfCard.mpr (by omega))

private lemma coeff_seriesFinsum_skewDown_eq_card (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (lam : YoungDiagram) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (seriesFinsum fun μ : YoungDiagram ↦
      if μ ∈ X then (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) =
      (Nat.card {x : Σ μ : {μ // μ ∈ X}, TauCeti.BoundedSkewSSYT n μ.1 lam //
        x.2.weight = d} : K) ∧
      Finite {x : Σ μ : {μ // μ ∈ X}, TauCeti.BoundedSkewSSYT n μ.1 lam // x.2.weight = d} :=
  coeff_seriesFinsum_skew_card_core n X (fun μ ↦ TauCeti.BoundedSkewSSYT n μ lam)
    (fun _ T ↦ T.weight) _ d (diagramsOfCard (lam.card - ∑ i : Fin n, d i))
    (fun μ ↦ by
      split_ifs
      · exact TauCeti.coeff_skewSchurPoly d
      · exact MvPowerSeries.coeff_zero d)
    (fun μ T hT ↦ by
      have hle : μ.card ≤ lam.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr T.1.le)
      have hwt := TauCeti.BoundedSkewSSYT.sum_weight T
      rw [hT] at hwt; exact mem_diagramsOfCard.mpr (by omega))

private lemma coeff_seriesFinsum_schur_eq_card (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (seriesFinsum fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      (Nat.card {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 // y.2.weight = d} : K) ∧
      Finite {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 // y.2.weight = d} := by
  have h := coeff_seriesFinsum_skewUp_eq_card K n X ⊥ d
  simp_rw [TauCeti.skewSchurPoly_bot] at h
  have heq : {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n ⊥ ν.1 // y.2.weight = d} ≃
      {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 // y.2.weight = d} :=
    Equiv.subtypeEquiv (Equiv.sigmaCongrRight fun ν ↦ TauCeti.BoundedSkewSSYT.botEquiv n ν.1)
      fun y ↦ by rw [Equiv.sigmaCongrRight_apply, TauCeti.BoundedSkewSSYT.weight_botEquiv]
  have := h.2
  exact ⟨h.1.trans (congrArg Nat.cast (Nat.card_congr heq)), Finite.of_equiv _ heq⟩

private lemma skew_littlewood_of_fiberEquiv {K : Type*} [CommRing K] {n : ℕ}
    {P_off P_diag : ℕ → Prop} {X X₀ : Set YoungDiagram}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ X₀)]
    (lam lam₀ : YoungDiagram) (prod : MvPowerSeries (Fin n) K)
    (hprod : ∀ e : Fin n →₀ ℕ,
      MvPowerSeries.coeff e prod =
        (Nat.card {C : TriArray P_off P_diag n // triWeight C = e} : K) ∧
        Finite {C : TriArray P_off P_diag n // triWeight C = e})
    (E : (Σ μ₀ : {μ // μ ∈ X₀}, TriArray P_off P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam₀) ≃
      (Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1))
    (hE : ∀ x, (E x).2.weight = x.2.2.weight + triWeight x.2.1) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      prod * seriesFinsum (fun μ : YoungDiagram ↦
        if μ ∈ X₀ then (TauCeti.skewSchurPoly n K μ lam₀ : MvPowerSeries (Fin n) K) else 0) := by
  ext d
  rw [(coeff_seriesFinsum_skewUp_eq_card K n X lam d).1, MvPowerSeries.coeff_mul]
  have hRHS : ∀ p : Fin n →₀ ℕ, MvPowerSeries.coeff p (seriesFinsum fun μ : YoungDiagram ↦
      if μ ∈ X₀ then (TauCeti.skewSchurPoly n K μ lam₀ : MvPowerSeries (Fin n) K) else 0) =
      (Nat.card {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ //
        x.2.weight = p} : K) :=
    fun p ↦ (coeff_seriesFinsum_skewDown_eq_card K n X₀ lam₀ p).1
  simp_rw [fun p ↦ (hprod p).1, hRHS, ← Nat.cast_mul, ← Nat.cast_sum]
  have hfinProd : ∀ p : Fin n →₀ ℕ, Finite {C : TriArray P_off P_diag n // triWeight C = p} :=
    fun p ↦ (hprod p).2
  have hfinDown : ∀ p : Fin n →₀ ℕ,
      Finite {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ // x.2.weight = p} :=
    fun p ↦ (coeff_seriesFinsum_skewDown_eq_card K n X₀ lam₀ p).2
  let lhsFiber := {y : Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSkewSSYT n lam ν.1 // y.2.weight = d}
  let rhsFiber :=
    {z : Σ μ₀ : {μ // μ ∈ X₀}, TriArray P_off P_diag n × TauCeti.BoundedSkewSSYT n μ₀.1 lam₀ //
      z.2.2.weight + triWeight z.2.1 = d}
  have heq1 :
      (Σ p : ↥(Finset.antidiagonal d),
        {C : TriArray P_off P_diag n // triWeight C = p.1.1} ×
          {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ // x.2.weight = p.1.2}) ≃
        rhsFiber :=
    { toFun := fun ⟨⟨⟨p₁, p₂⟩, hp⟩, ⟨C, hC⟩, ⟨⟨μ, S⟩, hS⟩⟩ ↦
        ⟨⟨μ, C, S⟩, by rw [hS, hC, add_comm, Finset.mem_antidiagonal.mp hp]⟩
      invFun := fun ⟨⟨μ, C, S⟩, hCS⟩ ↦
        ⟨⟨(triWeight C, S.weight), Finset.mem_antidiagonal.mpr ((add_comm _ _).trans hCS)⟩,
          ⟨C, rfl⟩, ⟨⟨μ, S⟩, rfl⟩⟩
      left_inv := fun ⟨⟨⟨p₁, p₂⟩, hp⟩, ⟨C, hC⟩, ⟨⟨μ, S⟩, hS⟩⟩ ↦ by
        dsimp only at hC hS; subst hC hS; rfl
      right_inv := fun _ ↦ rfl }
  have heq2 : rhsFiber ≃ lhsFiber := Equiv.subtypeEquiv E fun z ↦ by rw [hE z]
  have hsum : (∑ p ∈ Finset.antidiagonal d,
      Nat.card {C : TriArray P_off P_diag n // triWeight C = p.1} *
        Nat.card {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ //
          x.2.weight = p.2}) = Nat.card lhsFiber := by
    have _ := fun p : ↥(Finset.antidiagonal d) ↦ Fintype.ofFinite
      ({C : TriArray P_off P_diag n // triWeight C = p.1.1} ×
        {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ // x.2.weight = p.1.2})
    have _ : ∀ p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
        Fintype ({C : TriArray P_off P_diag n // triWeight C = p.1} ×
          {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ // x.2.weight = p.2}) :=
      fun _ ↦ Fintype.ofFinite _
    rw [← Nat.card_congr heq2, ← Nat.card_congr heq1, Nat.card_eq_fintype_card, Fintype.card_sigma,
      Finset.sum_coe_sort (Finset.antidiagonal d) fun p ↦
        Fintype.card ({C : TriArray P_off P_diag n // triWeight C = p.1} ×
          {x : Σ μ : {μ // μ ∈ X₀}, TauCeti.BoundedSkewSSYT n μ.1 lam₀ // x.2.weight = p.2})]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_prod]
  rw [hsum]

private lemma littlewood_of_fiberEquiv {K : Type*} [CommRing K] {n : ℕ}
    {P_off P_diag : ℕ → Prop} {X : Set YoungDiagram} [DecidablePred (· ∈ X)]
    (prod : MvPowerSeries (Fin n) K)
    (hprod : ∀ e : Fin n →₀ ℕ,
      MvPowerSeries.coeff e prod = (Nat.card {C : TriArray P_off P_diag n // triWeight C = e} : K))
    (E : TriArray P_off P_diag n ≃ Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1)
    (hE : ∀ C, (E C).2.weight = triWeight C) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      prod := by
  ext d
  rw [(coeff_seriesFinsum_schur_eq_card K n X d).1, hprod]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquiv E fun C ↦ by rw [hE C])).symm

private lemma diag_zeroDiag_iff (c : ℕ) :
    c = 0 ↔ ∀ lam' d, d ∈ zeroDiagIndexSet lam' (d + c) := by
  simp only [mem_zeroDiagIndexSet]; exact ⟨fun h _ _ ↦ by omega, fun h ↦ by have := h ⊥ 0; omega⟩

private lemma diag_allPart_iff (c : ℕ) :
    True ↔ ∀ lam' d, d ∈ allPartIndexSet lam' (d + c) := by
  simp only [mem_allPartIndexSet]; exact ⟨fun _ _ _ ↦ Nat.le_add_right _ _, fun _ ↦ trivial⟩

private lemma diag_evenRow_iff (c : ℕ) :
    Even c ↔ ∀ lam' d, d ∈ evenRowIndexSet lam' (d + c) := by
  simp only [mem_evenRowIndexSet, Nat.add_sub_cancel_left]
  exact ⟨fun h _ _ ↦ ⟨Nat.le_add_right _ _, h⟩, fun h ↦ (h ⊥ 0).2⟩

private lemma diag_negOneAsym_iff (c : ℕ) :
    (c = 0 ∨ c = 2) ↔ ∀ lam' d, d ∈ negOneAsymIndexSet lam' (d + c) := by
  simp only [mem_negOneAsymIndexSet]
  refine ⟨fun h _ d ↦ ?_, fun h ↦ by have := h ⊥ 0; omega⟩
  rcases h with rfl | rfl <;> [left; right] <;> omega

/-- **Theorem 3.6 (`L2017`) — Bijective Proof**: for arbitrary local triangular growth rules
`F : LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet`, `skewTriEquiv` yields a
bijective proof of the skew even-column Littlewood identity. -/
theorem thm_3_3_even_col_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenColPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenColProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ evenColPartitions then
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) :=
  skew_littlewood_of_fiberEquiv lam lam (littlewoodEvenColProd K n)
    (coeff_littlewoodEvenColProd_aux K n)
    (skewTriEquiv F isUniformIndexSet_zeroDiag diag_zeroDiag_iff n lam)
    (skewTriEquiv_weight_eq_add F isUniformIndexSet_zeroDiag diag_zeroDiag_iff n lam)

/-- Field inverse form of `thm_3_3_even_col_bijective`. -/
theorem thm_3_3_even_col_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenColPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ evenColPartitions then
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  rw [thm_3_3_even_col_bijective K F n lam, littlewoodEvenColProd_eq]

/-- **Theorem 3.6 (`L2019`) — Bijective Proof**: for arbitrary local triangular growth rules
`F : LocalTriangularGrowthRules allPartitions allPartIndexSet`, `skewTriEquiv` yields a bijective
proof of the skew Littlewood identity over all partitions. -/
theorem thm_3_3_all_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules allPartitions allPartIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      littlewoodAllProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  have h := skew_littlewood_of_fiberEquiv lam lam (littlewoodAllProd K n)
    (coeff_littlewoodAllProd_aux K n)
    (skewTriEquiv F isUniformIndexSet_allPart diag_allPart_iff n lam)
    (skewTriEquiv_weight_eq_add F isUniformIndexSet_allPart diag_allPart_iff n lam)
  simpa only [mem_allPartitions, ite_true] using h

/-- Field inverse form of `thm_3_3_all_bijective`. -/
theorem thm_3_3_all_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules allPartitions allPartIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  rw [thm_3_3_all_bijective K F n lam, littlewoodAllProd_eq]

/-- **Theorem 3.6 (`L2021`) — Bijective Proof**: for arbitrary local triangular growth rules
`F : LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet`, `skewTriEquiv` yields a
bijective proof of the skew even-row Littlewood identity. -/
theorem thm_3_3_even_row_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenRowPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenRowProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ evenRowPartitions then
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) :=
  skew_littlewood_of_fiberEquiv lam lam (littlewoodEvenRowProd K n)
    (coeff_littlewoodEvenRowProd_aux K n)
    (skewTriEquiv F isUniformIndexSet_evenRow diag_evenRow_iff n lam)
    (skewTriEquiv_weight_eq_add F isUniformIndexSet_evenRow diag_evenRow_iff n lam)

/-- Field inverse form of `thm_3_3_even_row_bijective`. -/
theorem thm_3_3_even_row_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenRowPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i ^ 2)⁻¹) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ evenRowPartitions then
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  rw [thm_3_3_even_row_bijective K F n lam, littlewoodEvenRowProd_eq]

/-- **Theorem 3.6 (`L2024`) — Bijective Proof**: for arbitrary local triangular dual growth rules
`Fstar : LocalTriangularDualGrowthRules (kAsymPartitions 1) zeroDiagIndexSet`, `skewTriDualEquiv`
yields a bijective proof of the skew `1`-asymmetric Littlewood identity. -/
theorem thm_3_3_one_asym_bijective (K : Type*) [CommRing K]
    (Fstar : LocalTriangularDualGrowthRules (kAsymPartitions 1) zeroDiagIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ kAsymPartitions 1 then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodOneAsymProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ kAsymPartitions (-1) then
            (TauCeti.skewSchurPoly n K μ lam.transpose : MvPowerSeries (Fin n) K) else 0) := by
  classical
  have h := skew_littlewood_of_fiberEquiv lam lam.transpose (littlewoodOneAsymProd K n)
    (coeff_littlewoodOneAsymProd_aux K n)
    (skewTriDualEquiv Fstar isUniformIndexSet_zeroDiag diag_zeroDiag_iff n lam)
    (skewTriDualEquiv_weight_eq_add Fstar isUniformIndexSet_zeroDiag diag_zeroDiag_iff n lam)
  rw [h]; congr 1; refine congrArg seriesFinsum (funext fun μ ↦ ?_)
  simp only [Set.mem_preimage, transpose_mem_kAsymPartitions_iff]

/-- **Theorem 3.6 (`L2026`) — Bijective Proof**: for arbitrary local triangular dual growth rules
`Fstar : LocalTriangularDualGrowthRules (kAsymPartitions (-1)) negOneAsymIndexSet`,
`skewTriDualEquiv` yields a bijective proof of the skew `-1`-asymmetric Littlewood identity. -/
theorem thm_3_3_neg_one_asym_bijective (K : Type*) [CommRing K]
    (Fstar : LocalTriangularDualGrowthRules (kAsymPartitions (-1)) negOneAsymIndexSet)
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ kAsymPartitions (-1) then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodNegOneAsymProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          if μ ∈ kAsymPartitions 1 then
            (TauCeti.skewSchurPoly n K μ lam.transpose : MvPowerSeries (Fin n) K) else 0) := by
  classical
  have h := skew_littlewood_of_fiberEquiv lam lam.transpose (littlewoodNegOneAsymProd K n)
    (coeff_littlewoodNegOneAsymProd_aux K n)
    (skewTriDualEquiv Fstar isUniformIndexSet_negOneAsym diag_negOneAsym_iff n lam)
    (skewTriDualEquiv_weight_eq_add Fstar isUniformIndexSet_negOneAsym diag_negOneAsym_iff n lam)
  rw [h]; congr 1; refine congrArg seriesFinsum (funext fun μ ↦ ?_)
  simp only [Set.mem_preimage, transpose_mem_kAsymPartitions_iff, neg_neg]

/-- **Equation `(4)` (`L148–150`) — Bijective Proof** via `triEquiv` for arbitrary `F`. -/
theorem littlewood_even_col_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenColPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenColProd K n :=
  littlewood_of_fiberEquiv (littlewoodEvenColProd K n) (coeff_littlewoodEvenColProd K n)
    (triEquiv F isUniformIndexSet_zeroDiag diag_zeroDiag_iff bot_mem_evenColPartitions n)
    (triEquiv_weight_eq F isUniformIndexSet_zeroDiag diag_zeroDiag_iff bot_mem_evenColPartitions n)

/-- Field inverse form of `littlewood_even_col_bijective`. -/
theorem littlewood_even_col_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenColPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_even_col_bijective K F n, littlewoodEvenColProd_eq]

/-- **Equation `(5)` (`L151–153`) — Bijective Proof** via `triEquiv` for arbitrary `F`. -/
theorem littlewood_all_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules allPartitions allPartIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K)) =
      littlewoodAllProd K n := by
  have h := littlewood_of_fiberEquiv (littlewoodAllProd K n) (coeff_littlewoodAllProd K n)
    (triEquiv F isUniformIndexSet_allPart diag_allPart_iff (mem_allPartitions ⊥) n)
    (triEquiv_weight_eq F isUniformIndexSet_allPart diag_allPart_iff (mem_allPartitions ⊥) n)
  simpa only [mem_allPartitions, ite_true] using h

/-- Field inverse form of `littlewood_all_bijective`. -/
theorem littlewood_all_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules allPartitions allPartIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_all_bijective K F n, littlewoodAllProd_eq]

/-- **Equation `(6)` (`L154–156`) — Bijective Proof** via `triEquiv` for arbitrary `F`. -/
theorem littlewood_even_row_bijective (K : Type*) [CommRing K]
    (F : LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenRowPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenRowProd K n :=
  littlewood_of_fiberEquiv (littlewoodEvenRowProd K n) (coeff_littlewoodEvenRowProd K n)
    (triEquiv F isUniformIndexSet_evenRow diag_evenRow_iff bot_mem_evenRowPartitions n)
    (triEquiv_weight_eq F isUniformIndexSet_evenRow diag_evenRow_iff bot_mem_evenRowPartitions n)

/-- Field inverse form of `littlewood_even_row_bijective`. -/
theorem littlewood_even_row_bijective_field (K : Type*) [Field K]
    (F : LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ evenRowPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i ^ 2)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_even_row_bijective K F n, littlewoodEvenRowProd_eq]

/-- **Equation `(7)` (`L158–160`) — Bijective Proof** via `triDualEquiv` for arbitrary `F*`. -/
theorem littlewood_one_asym_bijective (K : Type*) [CommRing K]
    (Fstar : LocalTriangularDualGrowthRules (kAsymPartitions 1) zeroDiagIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ kAsymPartitions 1 then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodOneAsymProd K n :=
  littlewood_of_fiberEquiv (littlewoodOneAsymProd K n) (coeff_littlewoodOneAsymProd K n)
    (triDualEquiv Fstar isUniformIndexSet_zeroDiag diag_zeroDiag_iff
      (bot_mem_kAsymPartitions 1) n)
    (triDualEquiv_weight_eq Fstar isUniformIndexSet_zeroDiag diag_zeroDiag_iff
      (bot_mem_kAsymPartitions 1) n)

/-- **Equation `(8)` (`L161–163`) — Bijective Proof** via `triDualEquiv` for arbitrary `F*`. -/
theorem littlewood_neg_one_asym_bijective (K : Type*) [CommRing K]
    (Fstar : LocalTriangularDualGrowthRules (kAsymPartitions (-1)) negOneAsymIndexSet) (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      if ν ∈ kAsymPartitions (-1) then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodNegOneAsymProd K n :=
  littlewood_of_fiberEquiv (littlewoodNegOneAsymProd K n) (coeff_littlewoodNegOneAsymProd K n)
    (triDualEquiv Fstar isUniformIndexSet_negOneAsym diag_negOneAsym_iff
      (bot_mem_kAsymPartitions (-1)) n)
    (triDualEquiv_weight_eq Fstar isUniformIndexSet_negOneAsym diag_negOneAsym_iff
      (bot_mem_kAsymPartitions (-1)) n)

end Papers.arxiv_2404_04014
