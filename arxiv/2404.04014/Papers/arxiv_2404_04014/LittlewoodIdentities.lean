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

public import Papers.arxiv_2404_04014.GeneralIdentities
public import Papers.arxiv_2404_04014.OperatorsComm
public import Papers.arxiv_2404_04014.OperatorsProj

/-!
# Classical and Skew Littlewood Identities: Algebraic Proofs

Formalization of the five Littlewood product factors, the Young-lattice instantiation of the
general ranked-poset framework (`Section 4`, `Proposition 4.1`,
`\label{prop: general setting}`, `L2144–2196`), local finiteness of skew and straight Schur
families, and algebraic operator-projection proofs of all five skew Littlewood identities
(`Theorem 3.6`, `\label{thm:skew Littlewood identities}`, `L2012–2028`) and all five classical
Littlewood identities (`Section 1`, Equations `(4)–(8)`, `L148–164`; `Section 3.1`,
`L1356–1377`) for Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood
identities*, `arXiv:2404.04014v1` (`Littlewood_revisited.tex`).
See `SkewLittlewoodBijections.lean` for the corresponding weight-preserving triangular (dual)
growth-diagram bijections and bijective proofs. All declarations rely only on standard Lean
axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. The Five Littlewood Product Factors -/

/-- Product factor `∏_{i < j} (1 - x_i x_j)⁻¹` in `MvPowerSeries (Fin n) K` for `ℙ_e'`. -/
noncomputable def littlewoodEvenColProd (K : Type*) [CommRing K] (n : ℕ) :
    MvPowerSeries (Fin n) K :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    MvPowerSeries.substPair (invOneSubXY K) p.1 p.2

theorem littlewoodEvenColProd_def (K : Type*) [CommRing K] (n : ℕ) :
    littlewoodEvenColProd K n =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        MvPowerSeries.substPair (invOneSubXY K) p.1 p.2 := by rfl

/-- Product factor `∏_i (1 - x_i)⁻¹ ∏_{i < j} (1 - x_i x_j)⁻¹` for `ℙ`. -/
noncomputable def littlewoodAllProd (K : Type*) [CommRing K] (n : ℕ) :
    MvPowerSeries (Fin n) K :=
  (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubX K)) *
    littlewoodEvenColProd K n

theorem littlewoodAllProd_def (K : Type*) [CommRing K] (n : ℕ) :
    littlewoodAllProd K n =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubX K)) *
        littlewoodEvenColProd K n := by rfl

/-- Product factor `∏_i (1 - x_i²)⁻¹ ∏_{i < j} (1 - x_i x_j)⁻¹` for `ℙ_e`. -/
noncomputable def littlewoodEvenRowProd (K : Type*) [CommRing K] (n : ℕ) :
    MvPowerSeries (Fin n) K :=
  (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubXSq K)) *
    littlewoodEvenColProd K n

theorem littlewoodEvenRowProd_def (K : Type*) [CommRing K] (n : ℕ) :
    littlewoodEvenRowProd K n =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubXSq K)) *
        littlewoodEvenColProd K n := by rfl

/-- Product factor `∏_{i < j} (1 + x_i x_j)` in `MvPowerSeries (Fin n) K` for `ℙ_asym^1`. -/
noncomputable def littlewoodOneAsymProd (K : Type*) [CommRing K] (n : ℕ) :
    MvPowerSeries (Fin n) K :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2)

theorem littlewoodOneAsymProd_def (K : Type*) [CommRing K] (n : ℕ) :
    littlewoodOneAsymProd K n =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 + MvPowerSeries.X p.1 * MvPowerSeries.X p.2) := by rfl

/-- Product factor `∏_i (1 + x_i²) ∏_{i < j} (1 + x_i x_j)` for `ℙ_asym^{-1}`. -/
noncomputable def littlewoodNegOneAsymProd (K : Type*) [CommRing K] (n : ℕ) :
    MvPowerSeries (Fin n) K :=
  (∏ i : Fin n, (1 + MvPowerSeries.X i ^ 2)) * littlewoodOneAsymProd K n

theorem littlewoodNegOneAsymProd_def (K : Type*) [CommRing K] (n : ℕ) :
    littlewoodNegOneAsymProd K n =
      (∏ i : Fin n, (1 + MvPowerSeries.X i ^ 2)) * littlewoodOneAsymProd K n := by rfl

theorem substPair_invOneSubXY_eq_inv {K σ : Type*} [Field K] (i j : σ) :
    MvPowerSeries.substPair (invOneSubXY K) i j =
      (1 - MvPowerSeries.X i * MvPowerSeries.X j)⁻¹ := by
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  have h1 : (1 - MvPowerSeries.X i * MvPowerSeries.X j : MvPowerSeries σ K) =
      MvPowerSeries.substPair (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) i j := by
    rw [MvPowerSeries.substPair_sub, MvPowerSeries.substPair_one,
      MvPowerSeries.substPair_mul, MvPowerSeries.substPair_X_zero,
      MvPowerSeries.substPair_X_one]
  rw [h1, ← MvPowerSeries.substPair_mul, one_sub_X_mul_invOneSubXY,
    MvPowerSeries.substPair_one]

theorem rename_invOneSubX_eq_inv {K σ : Type*} [Field K] (i : σ) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubX K) = (1 - MvPowerSeries.X i)⁻¹ := by
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  have h1 : (1 - MvPowerSeries.X i : MvPowerSeries σ K) =
      MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (1 - MvPowerSeries.X 0) := by
    simp
  rw [h1, ← map_mul, one_sub_X_mul_invOneSubX, map_one]

theorem rename_invOneSubXSq_eq_inv {K σ : Type*} [Field K] (i : σ) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (invOneSubXSq K) =
      (1 - MvPowerSeries.X i ^ 2)⁻¹ := by
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [MvPowerSeries.constantCoeff_X])).mpr ?_
  rw [mul_comm]
  have h1 : (1 - MvPowerSeries.X i ^ 2 : MvPowerSeries σ K) =
      MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (1 - MvPowerSeries.X 0 ^ 2) := by
    simp
  rw [h1, ← map_mul, one_sub_X_sq_mul_invOneSubXSq, map_one]

/-- Field inverse form of `littlewoodEvenColProd`. -/
theorem littlewoodEvenColProd_eq (K : Type*) [Field K] (n : ℕ) :
    littlewoodEvenColProd K n =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewoodEvenColProd_def]
  exact Finset.prod_congr rfl fun p _ ↦ substPair_invOneSubXY_eq_inv p.1 p.2

/-- Field inverse form of `littlewoodAllProd`. -/
theorem littlewoodAllProd_eq (K : Type*) [Field K] (n : ℕ) :
    littlewoodAllProd K n =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewoodAllProd_def, littlewoodEvenColProd_eq]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ rename_invOneSubX_eq_inv i

/-- Field inverse form of `littlewoodEvenRowProd`. -/
theorem littlewoodEvenRowProd_eq (K : Type*) [Field K] (n : ℕ) :
    littlewoodEvenRowProd K n =
      (∏ i : Fin n, (1 - MvPowerSeries.X i ^ 2)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewoodEvenRowProd_def, littlewoodEvenColProd_eq]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ rename_invOneSubXSq_eq_inv i

/-! ### 2. Section 4 Proposition 4.1: Young-Lattice Instantiation -/

/-- **Proposition 4.1, Part (1) (`L2147–2159`, `eq:skew Cauchy`)**: instantiating
`poset_commutation_iff_skew_cauchy` to Young's lattice with horizontal transition weights and
`youngDownOp_comp_youngUpOp` yields the skew Cauchy identity. -/
theorem young_prop_4_1_skew_cauchy (K : Type*) [CommRing K] (n m : ℕ) (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) =
      (∏ i : Fin n, ∏ j : Fin m,
        MvPowerSeries.substPair (invOneSubXY K) (Sum.inl i) (Sum.inr j)) *
        seriesFinsum (fun μ : YoungDiagram ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) := by
  have h := (poset_commutation_iff_skew_cauchy YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) (invOneSubXY K)).mp
    (by simpa only [youngUpOp_def, youngDownOp_def] using youngDownOp_comp_youngUpOp K)
    n m lam rho
  simpa only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_eq_posetDualSkewSeries] using h

/-- Field inverse form of `young_prop_4_1_skew_cauchy`. -/
theorem young_prop_4_1_skew_cauchy_field (K : Type*) [Field K] (n m : ℕ)
    (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) =
      (∏ i : Fin n, ∏ j : Fin m,
        (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) := by
  rw [young_prop_4_1_skew_cauchy]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    substPair_invOneSubXY_eq_inv _ _

/-- **Proposition 4.1, Part (1) (`L2147–2159`, `eq:skew dual Cauchy`)**: instantiating
`poset_commutation_iff_skew_cauchy` to Young's lattice with horizontal up and vertical down
weights and `youngDualDownOp_comp_youngUpOp` yields the skew dual Cauchy identity. -/
theorem young_prop_4_1_skew_dual_cauchy (K : Type*) [CommRing K] (n m : ℕ)
    (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam.transpose ν.transpose : MvPowerSeries (Fin m) K)) =
      (∏ i : Fin n, ∏ j : Fin m,
        (1 + MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))) *
        seriesFinsum (fun μ : YoungDiagram ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly m K μ.transpose rho.transpose : MvPowerSeries (Fin m) K)) := by
  have h := (poset_commutation_iff_skew_cauchy YoungDiagram.card (youngHorizWeight K)
    (youngVertWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngVertWeight K) (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)).mp
    (by simpa only [youngUpOp_def, youngDualDownOp_def] using youngDualDownOp_comp_youngUpOp K)
    n m lam rho
  simp only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_transpose_eq_posetDualSkewSeries,
    MvPowerSeries.substPair_add, MvPowerSeries.substPair_one, MvPowerSeries.substPair_mul,
    MvPowerSeries.substPair_X_zero, MvPowerSeries.substPair_X_one] at h
  exact h

/-- **Proposition 4.1, Part (2) (`L2160–2170`) on Young's lattice (horizontal down)**:
any functional `φ` satisfying `φ ∘ U_x = g(x) · (φ ∘ D_x)` gives a Littlewood identity. -/
theorem young_prop_4_1_littlewood (K : Type*) [CommRing K] (g : MvPowerSeries (Fin 1) K)
    (φ : (YoungDiagram →₀ K) →ₗ[K] K)
    (hproj : ∀ F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K),
      MvPowerSeries.liftLinear φ (youngUpOp K 0 F) =
        g * MvPowerSeries.liftLinear φ (youngDownOp K 0 F))
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      φ (Finsupp.single ν 1) • (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) * littlewoodEvenColProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          φ (Finsupp.single μ 1) •
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  have h := poset_littlewood_of_commutation_and_projection YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) (invOneSubXY K) g φ
    (by simpa only [youngUpOp_def, youngDownOp_def] using youngDownOp_comp_youngUpOp K)
    (by simpa only [youngUpOp_def, youngDownOp_def] using hproj) n lam
  simpa only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_eq_posetDualSkewSeries,
    ← littlewoodEvenColProd_def] using h

/-- Field inverse form of `young_prop_4_1_littlewood`. -/
theorem young_prop_4_1_littlewood_field (K : Type*) [Field K] (g : MvPowerSeries (Fin 1) K)
    (φ : (YoungDiagram →₀ K) →ₗ[K] K)
    (hproj : ∀ F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K),
      MvPowerSeries.liftLinear φ (youngUpOp K 0 F) =
        g * MvPowerSeries.liftLinear φ (youngDownOp K 0 F))
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      φ (Finsupp.single ν 1) • (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          φ (Finsupp.single μ 1) •
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  rw [young_prop_4_1_littlewood K g φ hproj n lam, littlewoodEvenColProd_eq]

/-- **Proposition 4.1, Part (2) (`L2160–2170`) on Young's lattice (dual vertical down)**:
any functional `φ` satisfying `φ ∘ U_x = g(x) · (φ ∘ D^*_x)` gives a dual Littlewood identity. -/
theorem young_prop_4_1_dual_littlewood (K : Type*) [CommRing K] (g : MvPowerSeries (Fin 1) K)
    (φ : (YoungDiagram →₀ K) →ₗ[K] K)
    (hproj : ∀ F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K),
      MvPowerSeries.liftLinear φ (youngUpOp K 0 F) =
        g * MvPowerSeries.liftLinear φ (youngDualDownOp K 0 F))
    (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      φ (Finsupp.single ν 1) • (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) * littlewoodOneAsymProd K n *
        seriesFinsum (fun μ : YoungDiagram ↦
          φ (Finsupp.single μ 1) •
            (TauCeti.skewSchurPoly n K μ.transpose lam.transpose : MvPowerSeries (Fin n) K)) := by
  have h := poset_littlewood_of_commutation_and_projection YoungDiagram.card (youngHorizWeight K)
    (youngVertWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngVertWeight K) (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) g φ
    (by simpa only [youngUpOp_def, youngDualDownOp_def] using youngDualDownOp_comp_youngUpOp K)
    (by simpa only [youngUpOp_def, youngDualDownOp_def] using hproj) n lam
  simp only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_transpose_eq_posetDualSkewSeries,
    MvPowerSeries.substPair_add, MvPowerSeries.substPair_one, MvPowerSeries.substPair_mul,
    MvPowerSeries.substPair_X_zero, MvPowerSeries.substPair_X_one,
    ← littlewoodOneAsymProd_def] at h
  exact h

/-! ### 3. Theorem 3.3 and Classical Littlewood Identities (Algebraic Proofs) -/

private lemma youngProj_single_smul {K σ : Type*} [CommRing K] (X : Set YoungDiagram)
    (ν : YoungDiagram) [Decidable (ν ∈ X)] (S : MvPowerSeries σ K) :
    youngProj K X (Finsupp.single ν 1) • S = if ν ∈ X then S else 0 := by
  rw [youngProj_single, ite_smul, one_smul, zero_smul]

private lemma seriesFinsum_transpose_reindex {K σ : Type*} [CommRing K]
    (F : YoungDiagram → MvPowerSeries σ K) :
    seriesFinsum F = seriesFinsum (fun μ : YoungDiagram ↦ F μ.transpose) := by
  ext e; simp only [coeff_seriesFinsum]
  let eT : YoungDiagram ≃ YoungDiagram :=
    ⟨YoungDiagram.transpose, YoungDiagram.transpose,
     YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose⟩
  exact (finsum_comp_equiv eT (f := fun μ ↦ MvPowerSeries.coeff e (F μ))).symm

private lemma transpose_bot_yd : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp

private lemma seriesFinsum_skew_bot_eq_one (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (hbot : (⊥ : YoungDiagram) ∈ X) :
    seriesFinsum (fun μ : YoungDiagram ↦
      if μ ∈ X then (TauCeti.skewSchurPoly n K μ ⊥ : MvPowerSeries (Fin n) K) else 0) = 1 := by
  ext e; rw [coeff_seriesFinsum]
  have hsingle : (fun μ : YoungDiagram ↦ MvPowerSeries.coeff e
      (if μ ∈ X then (TauCeti.skewSchurPoly n K μ ⊥ : MvPowerSeries (Fin n) K) else 0)) =
      fun μ : YoungDiagram ↦ if μ = ⊥ then MvPowerSeries.coeff e (1 : MvPowerSeries (Fin n) K)
        else 0 := by
    funext μ; by_cases hμ : μ = ⊥
    · subst hμ; simp [hbot]
    · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le fun hle ↦ hμ (le_bot_iff.mp hle)]; simp [hμ]
  rw [hsingle, finsum_eq_single _ ⊥ (fun μ hμ ↦ by simp [hμ])]; simp

/-- The skew Schur family `ν ↦ 1_{ν ∈ X} · s_{ν/lam}` is coefficientwise locally finite. -/
theorem isCoeffLocallyFinite_littlewoodFamily (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (lam : YoungDiagram) :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) := by
  have h := (isCoeffLocallyFinite_littlewood_sums YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) (youngProj K X) n lam).1
  simpa only [← skewSchurPoly_eq_posetSkewSeries, youngProj_single_smul] using h

/-- The skew Schur family `μ ↦ 1_{μ ∈ X} · s_{lam/μ}` is coefficientwise locally finite. -/
theorem isCoeffLocallyFinite_littlewoodDownFamily (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] (lam : YoungDiagram) :
    IsCoeffLocallyFinite (fun μ : YoungDiagram ↦
      if μ ∈ X then (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  have h := (isCoeffLocallyFinite_littlewood_sums YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) (youngProj K X) n lam).2
  simpa only [← skewSchurPoly_eq_posetDualSkewSeries, youngProj_single_smul] using h

/-- The straight Schur family `ν ↦ 1_{ν ∈ X} · s_ν` is coefficientwise locally finite. -/
theorem isCoeffLocallyFinite_schurFamily (K : Type*) [CommRing K] (n : ℕ)
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)] :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      if ν ∈ X then (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) := by
  simpa only [← TauCeti.skewSchurPoly_bot] using
    isCoeffLocallyFinite_littlewoodFamily K n X ⊥

/-- **Theorem 3.6 (`\label{thm:skew Littlewood identities}`, `L2017`)**: algebraic proof of the
skew even-column Littlewood identity. -/
theorem thm_3_3_even_col_alg (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenColPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenColProd K n * seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ evenColPartitions then
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  have h := young_prop_4_1_littlewood K 1 (youngProj K evenColPartitions)
    (fun F ↦ by simpa only [one_mul] using proj_evenColPartitions_up K F) n lam
  simp only [youngProj_single_smul, map_one, Finset.prod_const_one, one_mul] at h; exact h

/-- Field inverse form of `thm_3_3_even_col_alg`. -/
theorem thm_3_3_even_col_alg_field (K : Type*) [Field K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenColPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ evenColPartitions then
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  rw [thm_3_3_even_col_alg, littlewoodEvenColProd_eq]

/-- **Theorem 3.6 (`\label{thm:skew Littlewood identities}`, `L2019`)**: algebraic proof of the
skew Littlewood identity over all partitions. -/
theorem thm_3_3_all_alg (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      littlewoodAllProd K n * seriesFinsum (fun μ : YoungDiagram ↦
        (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  have h := young_prop_4_1_littlewood K (invOneSubX K) (youngProj K allPartitions)
    (proj_allPartitions_up K) n lam
  simp only [youngProj_single_smul, mem_allPartitions, ite_true, ← littlewoodAllProd_def] at h
  exact h

/-- Field inverse form of `thm_3_3_all_alg`. -/
theorem thm_3_3_all_alg_field (K : Type*) [Field K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K)) := by
  rw [thm_3_3_all_alg, littlewoodAllProd_eq]

/-- **Theorem 3.6 (`\label{thm:skew Littlewood identities}`, `L2021`)**: algebraic proof of the
skew even-row Littlewood identity. -/
theorem thm_3_3_even_row_alg (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenRowPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenRowProd K n * seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ evenRowPartitions then
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  have h := young_prop_4_1_littlewood K (invOneSubXSq K) (youngProj K evenRowPartitions)
    (proj_evenRowPartitions_up K) n lam
  simp only [youngProj_single_smul, ← littlewoodEvenRowProd_def] at h; exact h

/-- Field inverse form of `thm_3_3_even_row_alg`. -/
theorem thm_3_3_even_row_alg_field (K : Type*) [Field K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenRowPartitions then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i ^ 2)⁻¹) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹) *
        seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ evenRowPartitions then
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) else 0) := by
  rw [thm_3_3_even_row_alg, littlewoodEvenRowProd_eq]

/-- **Theorem 3.6 (`\label{thm:skew Littlewood identities}`, `L2024`)**: algebraic proof of the
skew `1`-asymmetric Littlewood identity. -/
theorem thm_3_3_one_asym_alg (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ kAsymPartitions 1 then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodOneAsymProd K n * seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ kAsymPartitions (-1)
        then (TauCeti.skewSchurPoly n K μ lam.transpose : MvPowerSeries (Fin n) K) else 0) := by
  have h := young_prop_4_1_dual_littlewood K 1 (youngProj K (kAsymPartitions 1))
    (fun F ↦ by simpa only [one_mul] using proj_oneAsymPartitions_up K F) n lam
  simp only [youngProj_single_smul, map_one, Finset.prod_const_one, one_mul] at h
  rw [h]; congr 1; rw [seriesFinsum_transpose_reindex]
  refine congrArg seriesFinsum (funext fun μ ↦ ?_)
  simp only [transpose_mem_kAsymPartitions_iff, YoungDiagram.transpose_transpose]

/-- **Theorem 3.6 (`\label{thm:skew Littlewood identities}`, `L2026`)**: algebraic proof of the
skew `-1`-asymmetric Littlewood identity. -/
theorem thm_3_3_neg_one_asym_alg (K : Type*) [CommRing K] (n : ℕ) (lam : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ kAsymPartitions (-1) then
        (TauCeti.skewSchurPoly n K lam ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodNegOneAsymProd K n * seriesFinsum (fun μ : YoungDiagram ↦ if μ ∈ kAsymPartitions 1
        then (TauCeti.skewSchurPoly n K μ lam.transpose : MvPowerSeries (Fin n) K) else 0) := by
  have h := young_prop_4_1_dual_littlewood K (1 + MvPowerSeries.X 0 ^ 2)
    (youngProj K (kAsymPartitions (-1))) (proj_negOneAsymPartitions_up K) n lam
  simp only [youngProj_single_smul, map_add, map_one, map_pow, MvPowerSeries.rename_X,
    ← littlewoodNegOneAsymProd_def] at h
  rw [h]; congr 1; rw [seriesFinsum_transpose_reindex]
  refine congrArg seriesFinsum (funext fun μ ↦ ?_)
  simp only [transpose_mem_kAsymPartitions_iff, neg_neg, YoungDiagram.transpose_transpose]

/-- **Equation `(4)` (`L148–150`)**: algebraic specialization of `thm_3_3_even_col_alg`. -/
theorem littlewood_even_col_alg (K : Type*) [CommRing K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenColPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenColProd K n := by
  have h := thm_3_3_even_col_alg K n ⊥; simp_rw [TauCeti.skewSchurPoly_bot] at h
  rw [h, seriesFinsum_skew_bot_eq_one K n evenColPartitions bot_mem_evenColPartitions, mul_one]

/-- Field inverse form of `littlewood_even_col_alg`. -/
theorem littlewood_even_col_alg_field (K : Type*) [Field K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenColPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_even_col_alg, littlewoodEvenColProd_eq]

/-- **Equation `(5)` (`L151–153`, `L1356–1377`)**: algebraic specialization of `thm_3_3_all_alg`. -/
theorem littlewood_all_alg (K : Type*) [CommRing K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K)) = littlewoodAllProd K n := by
  have h := thm_3_3_all_alg K n ⊥; simp_rw [TauCeti.skewSchurPoly_bot] at h
  have hr : seriesFinsum (fun μ : YoungDiagram ↦
      (TauCeti.skewSchurPoly n K μ ⊥ : MvPowerSeries (Fin n) K)) = 1 := by
    simpa only [mem_allPartitions, ite_true] using
      seriesFinsum_skew_bot_eq_one K n allPartitions (mem_allPartitions ⊥)
  rw [h, hr, mul_one]

/-- Field inverse form of `littlewood_all_alg`. -/
theorem littlewood_all_alg_field (K : Type*) [Field K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K)) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_all_alg, littlewoodAllProd_eq]

/-- **Equation `(6)` (`L154–156`)**: algebraic specialization of `thm_3_3_even_row_alg`. -/
theorem littlewood_even_row_alg (K : Type*) [CommRing K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenRowPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodEvenRowProd K n := by
  have h := thm_3_3_even_row_alg K n ⊥; simp_rw [TauCeti.skewSchurPoly_bot] at h
  rw [h, seriesFinsum_skew_bot_eq_one K n evenRowPartitions bot_mem_evenRowPartitions, mul_one]

/-- Field inverse form of `littlewood_even_row_alg`. -/
theorem littlewood_even_row_alg_field (K : Type*) [Field K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ evenRowPartitions then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      (∏ i : Fin n, (1 - MvPowerSeries.X i ^ 2)⁻¹) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)⁻¹ := by
  rw [littlewood_even_row_alg, littlewoodEvenRowProd_eq]

/-- **Equation `(7)` (`L158–160`)**: algebraic specialization of `thm_3_3_one_asym_alg`. -/
theorem littlewood_one_asym_alg (K : Type*) [CommRing K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ kAsymPartitions 1 then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodOneAsymProd K n := by
  have h := thm_3_3_one_asym_alg K n ⊥; simp_rw [TauCeti.skewSchurPoly_bot, transpose_bot_yd] at h
  rw [h, seriesFinsum_skew_bot_eq_one K n (kAsymPartitions (-1)) (bot_mem_kAsymPartitions (-1)),
    mul_one]

/-- **Equation `(8)` (`L161–163`)**: algebraic specialization of `thm_3_3_neg_one_asym_alg`. -/
theorem littlewood_neg_one_asym_alg (K : Type*) [CommRing K] (n : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦ if ν ∈ kAsymPartitions (-1) then
        (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) else 0) =
      littlewoodNegOneAsymProd K n := by
  have h := thm_3_3_neg_one_asym_alg K n ⊥
  simp_rw [TauCeti.skewSchurPoly_bot, transpose_bot_yd] at h
  rw [h, seriesFinsum_skew_bot_eq_one K n (kAsymPartitions 1) (bot_mem_kAsymPartitions 1), mul_one]

end Papers.arxiv_2404_04014
