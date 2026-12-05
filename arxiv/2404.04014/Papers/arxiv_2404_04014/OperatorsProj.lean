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

public import Papers.arxiv_2404_04014.OperatorsComm
public import Papers.arxiv_2404_04014.PartitionFamilies
public import Papers.arxiv_2404_04014.AsymOnePartitions
public import Papers.arxiv_2404_04014.AsymNegOneDown
public import Papers.arxiv_2404_04014.RibbonIdentities

/-!
# Projection Identities for the Five Littlewood Partition Families

Formalization of Theorem 3.1 (`\label{thm:projection identities}`, Equations `(15)–(19)`) of
Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*,
`arXiv:2404.04014v1` (`Littlewood_revisited.tex`, Section 3.1).
All declarations in this module rely only on standard Lean axioms.

## Main declarations

- Formal univariate geometric series: `invOneSubX`, `one_sub_X_mul_invOneSubX`, `invOneSubX_eq_inv`,
  `invOneSubXSq`, `one_sub_X_sq_mul_invOneSubXSq`, `invOneSubXSq_eq_inv`.
- Coefficient evaluation lemmas: `coeff_liftLinear_youngProj_up`, `coeff_liftLinear_youngProj_down`,
  `coeff_liftLinear_youngProj_dualDown`.
- Theorem 3.1 projection identities (functional and `LinearMap` composition forms, plus field
  inverse forms): `proj_allPartitions_up`, `proj_allPartitions_up_field`,
  `proj_evenRowPartitions_up`, `proj_evenRowPartitions_up_field`, `proj_evenColPartitions_up`,
  `proj_oneAsymPartitions_up`, `proj_negOneAsymPartitions_up`, and their `*_comp` forms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. Univariate Formal Geometric Series `(1 - x)⁻¹` and `(1 - x²)⁻¹` -/

/-- Formal geometric series `∑_{k ≥ 0} X_0^k` in `MvPowerSeries (Fin 1) K`. -/
noncomputable def invOneSubX (K : Type*) [CommRing K] : MvPowerSeries (Fin 1) K :=
  fun _ ↦ 1

theorem invOneSubX_def (K : Type*) [CommRing K] :
    invOneSubX K = (fun _ ↦ (1 : K)) := by rfl

@[simp, grind =] theorem coeff_invOneSubX (K : Type*) [CommRing K] (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (invOneSubX K) = 1 := by rfl

theorem one_sub_X_mul_invOneSubX (K : Type*) [CommRing K] :
    (1 - MvPowerSeries.X 0) * invOneSubX K = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_one, coeff_invOneSubX]
  change (1 : K) - (if Finsupp.single 0 1 ≤ e then 1 * MvPowerSeries.coeff _ _ else 0) = _
  have hle : Finsupp.single (0 : Fin 1) 1 ≤ e ↔ 1 ≤ e 0 :=
    ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩
  by_cases he : e = 0
  · subst he; simp [hle]
  · have hpos : 1 ≤ e 0 := by
      by_contra h
      apply he; refine Finsupp.ext fun i ↦ ?_
      fin_cases i; simp only [Finsupp.coe_zero, Pi.zero_apply]; change e 0 = 0; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h he,
      ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr hpos) h]
    simp

theorem invOneSubX_eq_inv (K : Type*) [Field K] :
    invOneSubX K = (1 - MvPowerSeries.X 0)⁻¹ :=
  (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    ((mul_comm _ _).trans (one_sub_X_mul_invOneSubX K))

/-- Formal even geometric series `∑_{k ≥ 0} X_0^{2k}` in `MvPowerSeries (Fin 1) K`. -/
noncomputable def invOneSubXSq (K : Type*) [CommRing K] : MvPowerSeries (Fin 1) K :=
  fun e ↦ if Even (e 0) then 1 else 0

theorem invOneSubXSq_def (K : Type*) [CommRing K] :
    invOneSubXSq K = (fun e ↦ if Even (e 0) then (1 : K) else 0) := by rfl

@[simp, grind =] theorem coeff_invOneSubXSq (K : Type*) [CommRing K] (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (invOneSubXSq K) = if Even (e 0) then 1 else 0 := by rfl

private lemma X0_sq_eq_monomial (K : Type*) [CommRing K] :
    (MvPowerSeries.X (0 : Fin 1) ^ 2 : MvPowerSeries (Fin 1) K) =
      MvPowerSeries.monomial (Finsupp.single 0 2) 1 := by
  rw [sq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one, ← Finsupp.single_add]

theorem one_sub_X_sq_mul_invOneSubXSq (K : Type*) [CommRing K] :
    (1 - MvPowerSeries.X 0 ^ 2) * invOneSubXSq K = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, X0_sq_eq_monomial, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_one, coeff_invOneSubXSq]
  change (if Even (e 0) then (1 : K) else 0) -
    (if Finsupp.single 0 2 ≤ e then 1 * MvPowerSeries.coeff (e - Finsupp.single 0 2) _ else 0) = _
  have hle : Finsupp.single (0 : Fin 1) 2 ≤ e ↔ 2 ≤ e 0 :=
    ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩
  by_cases he : e = 0
  · subst he; simp [hle]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    have hpos : 1 ≤ e 0 := by
      by_contra h
      apply he; refine Finsupp.ext fun i ↦ ?_
      fin_cases i; simp only [Finsupp.coe_zero, Pi.zero_apply]; change e 0 = 0; omega
    by_cases h2 : 2 ≤ e 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr h2) h, one_mul, coeff_invOneSubXSq,
        Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hev : Even (e 0 - 2) ↔ Even (e 0) := by
        rw [Nat.even_iff, Nat.even_iff]; omega
      simp [hev]
    · have he1 : e 0 = 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hle.mp h) h2, he1]
      simp

theorem invOneSubXSq_eq_inv (K : Type*) [Field K] :
    invOneSubXSq K = (1 - MvPowerSeries.X 0 ^ 2)⁻¹ :=
  (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [MvPowerSeries.constantCoeff_X])).mpr
    ((mul_comm _ _).trans (one_sub_X_sq_mul_invOneSubXSq K))

/-! ### 2. Reduction to Basis Elements and Coefficient Evaluation -/

private lemma fin1_finsupp_eq_single (e : Fin 1 →₀ ℕ) :
    e = Finsupp.single (0 : Fin 1) (e 0) := by
  refine Finsupp.ext fun i ↦ ?_; fin_cases i; simp

private lemma coeff_liftLinear_youngProj_single_step {K : Type*} [CommRing K]
    (X : Set YoungDiagram) [DecidablePred (· ∈ X)]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K))
    (step : ℕ → YoungDiagram →₀ K)
    (hF : ∀ d : Fin 1 →₀ ℕ, MvPowerSeries.moduleCoeff K d F =
      if d = Finsupp.single 0 (d 0) then step (d 0) else 0)
    (k : ℕ) (S : Finset YoungDiagram)
    (hstep : step k = ∑ μ ∈ S, Finsupp.single μ (1 : K)) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        (MvPowerSeries.liftLinear (youngProj K X) F) =
      ((S.filter (· ∈ X)).card : K) := by
  change MvPowerSeries.moduleCoeff K (Finsupp.single (0 : Fin 1) k)
      (MvPowerSeries.liftLinear (youngProj K X) F) = _
  rw [MvPowerSeries.moduleCoeff_liftLinear, hF, Finsupp.single_eq_same,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hstep, map_sum]
  simp_rw [youngProj_single, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- Coefficient of `x^k` in `π_X (U_x lam)` equals `|𝒰_X(lam, k)|`. -/
theorem coeff_liftLinear_youngProj_up (K : Type*) [CommRing K] (X : Set YoungDiagram)
    (lam : YoungDiagram) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        (MvPowerSeries.liftLinear (youngProj K X) (youngUpOp K (0 : Fin 1) (posetBasis lam))) =
      ((projUpSet X lam k).card : K) := by
  classical
  rw [youngUpOp_def, posetUpOp_posetBasis,
    coeff_liftLinear_youngProj_single_step X _ (posetUpStep YoungDiagram.card (youngHorizWeight K)
      (isRankedWeight_youngHorizWeight K) lam)
      (fun d ↦ moduleCoeff_posetUpOnBasis _ _ _ 0 lam d) k
      (projUpSet allPartitions lam k) (posetUpStep_youngHorizWeight_eq_sum K lam k)]
  congr 1; congr 1
  refine Finset.ext fun ν ↦ ?_; simp [and_comm]

/-- Coefficient of `x^k` in `π_X (D_x lam)` equals `|𝒟_X(lam, k)|`. -/
theorem coeff_liftLinear_youngProj_down (K : Type*) [CommRing K] (X : Set YoungDiagram)
    (lam : YoungDiagram) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        (MvPowerSeries.liftLinear (youngProj K X) (youngDownOp K (0 : Fin 1) (posetBasis lam))) =
      ((projDownSet X lam k).card : K) := by
  classical
  rw [youngDownOp_def, posetDownOp_posetBasis,
    coeff_liftLinear_youngProj_single_step X _ (posetDownStep YoungDiagram.card (youngHorizWeight K)
      (isDualRankedWeight_youngHorizWeight K) lam)
      (fun d ↦ moduleCoeff_posetDownOnBasis _ _ _ 0 lam d) k
      (projDownSet allPartitions lam k) (posetDownStep_youngHorizWeight_eq_sum K lam k)]
  congr 1; congr 1
  refine Finset.ext fun μ ↦ ?_; simp [and_comm]

/-- Coefficient of `x^k` in `π_X (D^*_x lam)` equals `|𝒟^*_X(lam, k)|`. -/
theorem coeff_liftLinear_youngProj_dualDown (K : Type*) [CommRing K] (X : Set YoungDiagram)
    (lam : YoungDiagram) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        (MvPowerSeries.liftLinear (youngProj K X)
          (youngDualDownOp K (0 : Fin 1) (posetBasis lam))) =
      ((projDualDownSet X lam k).card : K) := by
  classical
  rw [youngDualDownOp_def, posetDownOp_posetBasis,
    coeff_liftLinear_youngProj_single_step X _ (posetDownStep YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) lam)
      (fun d ↦ moduleCoeff_posetDownOnBasis _ _ _ 0 lam d) k
      (projDualDownSet allPartitions lam k) (posetDownStep_youngVertWeight_eq_sum K lam k)]
  congr 1; congr 1
  refine Finset.ext fun μ ↦ ?_; simp [and_comm]

private lemma proj_op_eq_iff {K : Type*} [CommRing K]
    (X : Set YoungDiagram) (ψPerp : YoungDiagram → YoungDiagram → K)
    (hψPerp : IsDualRankedWeight YoungDiagram.card ψPerp) (g : MvPowerSeries (Fin 1) K) :
    (MvPowerSeries.liftLinear (youngProj K X)).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul g).comp
        ((MvPowerSeries.liftLinear (youngProj K X)).comp
          (posetDownOp YoungDiagram.card ψPerp hψPerp (0 : Fin 1))) ↔
    ∀ (lam : YoungDiagram) (k : ℕ),
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
          (MvPowerSeries.liftLinear (youngProj K X) (youngUpOp K (0 : Fin 1) (posetBasis lam))) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
          (g * MvPowerSeries.liftLinear (youngProj K X)
            (posetDownOp YoungDiagram.card ψPerp hψPerp (0 : Fin 1) (posetBasis lam))) := by
  refine ⟨fun h lam k ↦ ?_, fun h ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h (posetBasis lam)
    simp only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self] at h1
    exact congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)) h1
  · rw [youngUpOp_def, posetUpOp_def, posetDownOp_def,
      MvPowerSeries.liftLinear_comp_liftSeriesLinear,
      MvPowerSeries.liftLinear_comp_liftSeriesLinear,
      seriesSMul_comp_liftSeriesLinear]
    refine congrArg MvPowerSeries.liftSeriesLinear (Finsupp.lhom_ext' fun lam ↦
      LinearMap.ext_ring ?_)
    ext e
    rw [fin1_finsupp_eq_single e]
    simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul, MvPowerSeries.seriesSMul_eq_mul_self, ← posetUpOp_posetBasis,
      ← posetDownOp_posetBasis, ← youngUpOp_def] using h lam (e 0)

private lemma coeff_mul_single_fin1 {K : Type*} [CommRing K]
    (g h : MvPowerSeries (Fin 1) K) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (g * h) =
      ∑ i ∈ Finset.range (k + 1),
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) i) g *
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (k - i)) h := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_bij' (fun p _ ↦ p.1 0)
    (fun i _ ↦ (Finsupp.single (0 : Fin 1) i, Finsupp.single (0 : Fin 1) (k - i)))
    (fun ⟨p₁, p₂⟩ hp ↦ ?_) (fun i hi ↦ ?_) (fun ⟨p₁, p₂⟩ hp ↦ ?_) (fun i _ ↦ by simp)
    (fun ⟨p₁, p₂⟩ hp ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hp
    have h0 : p₁ 0 + p₂ 0 = k := by simpa using congrArg (· (0 : Fin 1)) hp
    exact Finset.mem_range.mpr (by dsimp only; omega)
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]
  · rw [Finset.mem_antidiagonal] at hp
    have h0 : p₁ 0 + p₂ 0 = k := by simpa using congrArg (· (0 : Fin 1)) hp
    refine Prod.ext (fin1_finsupp_eq_single p₁).symm ?_
    dsimp only
    rw [show k - p₁ 0 = p₂ 0 by omega]
    exact (fin1_finsupp_eq_single p₂).symm
  · rw [Finset.mem_antidiagonal] at hp
    have h0 : p₁ 0 + p₂ 0 = k := by simpa using congrArg (· (0 : Fin 1)) hp
    have hp1 : p₁ = Finsupp.single (0 : Fin 1) (p₁ 0) := fin1_finsupp_eq_single p₁
    have hp2 : p₂ = Finsupp.single (0 : Fin 1) (k - p₁ 0) := by
      rw [show k - p₁ 0 = p₂ 0 by omega]; exact fin1_finsupp_eq_single p₂
    dsimp only
    conv_lhs => rw [hp1, hp2]

/-! ### 3. Theorem 3.1: The Five Projection Identities `(15)–(19)` -/

/-- Theorem 3.1, Equation `(15)` (operator form): `π_ℙ ∘ U_x = (1 - x)⁻¹ • (π_ℙ ∘ D_x)`. -/
theorem proj_allPartitions_up_comp (K : Type*) [CommRing K] :
    (MvPowerSeries.liftLinear (youngProj K allPartitions)).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul (invOneSubX K)).comp
        ((MvPowerSeries.liftLinear (youngProj K allPartitions)).comp
          (youngDownOp K (0 : Fin 1))) := by
  classical
  rw [youngDownOp_def, proj_op_eq_iff]; intro lam k
  rw [← youngDownOp_def, coeff_liftLinear_youngProj_up, coeff_mul_single_fin1]
  simp_rw [coeff_invOneSubX, one_mul, coeff_liftLinear_youngProj_down]
  have hup : projUpSet allPartitions lam k = upSet lam lam k := by
    ext ν; simp [mem_upSet]
  have hdown : ∀ j, projDownSet allPartitions lam j = downSet lam lam j := fun j ↦ by
    ext μ; simp [mem_downSet]
  simp_rw [hup, hdown, ← Nat.cast_sum]
  have href : (∑ i ∈ Finset.range (k + 1), (downSet lam lam (k - i)).card) =
      ∑ i ∈ Finset.range (k + 1), (downSet lam lam i).card := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun j ↦ (downSet lam lam j).card) (k + 1)
  rw [href, ← card_upSet_eq_sum_card_downSet]

/-- Theorem 3.1, Equation `(15)` (pointwise form): `π_ℙ (U_x F) = (1 - x)⁻¹ · π_ℙ (D_x F)`. -/
theorem proj_allPartitions_up (K : Type*) [CommRing K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K allPartitions) (youngUpOp K 0 F) =
      invOneSubX K * MvPowerSeries.liftLinear (youngProj K allPartitions) (youngDownOp K 0 F) := by
  simpa only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self] using
    LinearMap.congr_fun (proj_allPartitions_up_comp K) F

/-- Theorem 3.1, Equation `(15)` over a field: `π_ℙ (U_x F) = (1 - x)⁻¹ · π_ℙ (D_x F)`. -/
theorem proj_allPartitions_up_field (K : Type*) [Field K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K allPartitions) (youngUpOp K 0 F) =
      (1 - MvPowerSeries.X 0)⁻¹ *
        MvPowerSeries.liftLinear (youngProj K allPartitions) (youngDownOp K 0 F) := by
  rw [← invOneSubX_eq_inv]; exact proj_allPartitions_up K F

/-- Theorem 3.1, Equation `(16)` (operator form): `π_{ℙ_e} ∘ U_x = (1 - x²)⁻¹ • (π_{ℙ_e} ∘ D_x)`. -/
theorem proj_evenRowPartitions_up_comp (K : Type*) [CommRing K] :
    (MvPowerSeries.liftLinear (youngProj K evenRowPartitions)).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul (invOneSubXSq K)).comp
        ((MvPowerSeries.liftLinear (youngProj K evenRowPartitions)).comp
          (youngDownOp K (0 : Fin 1))) := by
  classical
  rw [youngDownOp_def, proj_op_eq_iff]; intro lam k
  rw [← youngDownOp_def, coeff_liftLinear_youngProj_up, coeff_mul_single_fin1]
  simp_rw [coeff_invOneSubXSq, Finsupp.single_eq_same, coeff_liftLinear_youngProj_down]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (if Even i then (1 : K) else 0) * ((projDownSet evenRowPartitions lam (k - i)).card : K)) =
      ((∑ j ∈ Finset.range (k / 2 + 1),
        (projDownSet evenRowPartitions lam (k - 2 * j)).card : ℕ) : K) := by
    rw [Nat.cast_sum]
    have hfilt : (∑ i ∈ Finset.range (k + 1),
        (if Even i then (1 : K) else 0) *
          ((projDownSet evenRowPartitions lam (k - i)).card : K)) =
        ∑ i ∈ (Finset.range (k + 1)).filter Even,
          ((projDownSet evenRowPartitions lam (k - i)).card : K) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij' (fun i _ ↦ i / 2) (fun j _ ↦ 2 * j)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ by omega) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hi; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
    · rw [Finset.mem_filter] at hi; rcases hi.2 with ⟨m, hm⟩; omega
    · rw [Finset.mem_filter] at hi; rcases hi.2 with ⟨m, hm⟩
      rw [show k - 2 * (i / 2) = k - i by omega]
  rw [hsum, ← card_projUpSet_evenRow_eq_sum rowGrowthRules lam k]

/-- Theorem 3.1, Equation `(16)` (pointwise form): `π_{ℙ_e} (U_x F) = (1 - x²)⁻¹ · π_{ℙ_e} (D_x F)`.
-/
theorem proj_evenRowPartitions_up (K : Type*) [CommRing K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K evenRowPartitions) (youngUpOp K 0 F) =
      invOneSubXSq K *
        MvPowerSeries.liftLinear (youngProj K evenRowPartitions) (youngDownOp K 0 F) := by
  simpa only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self] using
    LinearMap.congr_fun (proj_evenRowPartitions_up_comp K) F

/-- Theorem 3.1, Equation `(16)` over a field: `π_{ℙ_e} (U_x F) = (1 - x²)⁻¹ · π_{ℙ_e} (D_x F)`. -/
theorem proj_evenRowPartitions_up_field (K : Type*) [Field K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K evenRowPartitions) (youngUpOp K 0 F) =
      (1 - MvPowerSeries.X 0 ^ 2)⁻¹ *
        MvPowerSeries.liftLinear (youngProj K evenRowPartitions) (youngDownOp K 0 F) := by
  rw [← invOneSubXSq_eq_inv]; exact proj_evenRowPartitions_up K F

/-- Theorem 3.1, Equation `(17)` (operator form): `π_{ℙ_e'} ∘ U_x = π_{ℙ_e'} ∘ D_x`. -/
theorem proj_evenColPartitions_up_comp (K : Type*) [CommRing K] :
    (MvPowerSeries.liftLinear (youngProj K evenColPartitions)).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.liftLinear (youngProj K evenColPartitions)).comp
        (youngDownOp K (0 : Fin 1)) := by
  classical
  have h1 : (MvPowerSeries.liftLinear (youngProj K evenColPartitions)).comp
      (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul (1 : MvPowerSeries (Fin 1) K)).comp
        ((MvPowerSeries.liftLinear (youngProj K evenColPartitions)).comp
          (youngDownOp K (0 : Fin 1))) := by
    rw [youngDownOp_def, proj_op_eq_iff]; intro lam k
    rw [← youngDownOp_def, one_mul, coeff_liftLinear_youngProj_up, coeff_liftLinear_youngProj_down,
      card_projUpSet_evenCol_eq]
  refine LinearMap.ext fun F ↦ ?_
  have hF := LinearMap.congr_fun h1 F
  simpa only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self, one_mul] using hF

/-- Theorem 3.1, Equation `(17)` (pointwise form): `π_{ℙ_e'} (U_x F) = π_{ℙ_e'} (D_x F)`. -/
theorem proj_evenColPartitions_up (K : Type*) [CommRing K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K evenColPartitions) (youngUpOp K 0 F) =
      MvPowerSeries.liftLinear (youngProj K evenColPartitions) (youngDownOp K 0 F) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (proj_evenColPartitions_up_comp K) F

/-- Theorem 3.1, Equation `(18)` (operator form): `π_{ℙ_asym^1} ∘ U_x = π_{ℙ_asym^1} ∘ D^*_x`. -/
theorem proj_oneAsymPartitions_up_comp (K : Type*) [CommRing K] :
    (MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1))).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1))).comp
        (youngDualDownOp K (0 : Fin 1)) := by
  classical
  have h1 : (MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1))).comp
      (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul (1 : MvPowerSeries (Fin 1) K)).comp
        ((MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1))).comp
          (youngDualDownOp K (0 : Fin 1))) := by
    rw [youngDualDownOp_def, proj_op_eq_iff]; intro lam k
    rw [← youngDualDownOp_def, one_mul, coeff_liftLinear_youngProj_up,
      coeff_liftLinear_youngProj_dualDown, card_projUpSet_oneAsym_eq]
  refine LinearMap.ext fun F ↦ ?_
  have hF := LinearMap.congr_fun h1 F
  simpa only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self, one_mul] using hF

/-- Theorem 3.1, Equation `(18)` (pointwise form): `π_{ℙ_asym^1} (U_x F) = π_{ℙ_asym^1} (D^*_x F)`.
-/
theorem proj_oneAsymPartitions_up (K : Type*) [CommRing K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1)) (youngUpOp K 0 F) =
      MvPowerSeries.liftLinear (youngProj K (kAsymPartitions 1)) (youngDualDownOp K 0 F) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (proj_oneAsymPartitions_up_comp K) F

/-- Theorem 3.1, Equation `(19)` (operator form):
`π_{ℙ_asym^{-1}} ∘ U_x = (1 + x²) • (π_{ℙ_asym^{-1}} ∘ D^*_x)`. -/
theorem proj_negOneAsymPartitions_up_comp (K : Type*) [CommRing K] :
    (MvPowerSeries.liftLinear (youngProj K (kAsymPartitions (-1)))).comp (youngUpOp K (0 : Fin 1)) =
      (MvPowerSeries.seriesSMul (1 + MvPowerSeries.X 0 ^ 2)).comp
        ((MvPowerSeries.liftLinear (youngProj K (kAsymPartitions (-1)))).comp
          (youngDualDownOp K (0 : Fin 1))) := by
  classical
  rw [youngDualDownOp_def, proj_op_eq_iff]; intro lam k
  rw [← youngDualDownOp_def, add_mul, one_mul, map_add, X0_sq_eq_monomial,
    MvPowerSeries.coeff_monomial_mul, coeff_liftLinear_youngProj_up,
    coeff_liftLinear_youngProj_dualDown]
  change ((projUpSet (kAsymPartitions (-1)) lam k).card : K) =
    ((projDualDownSet (kAsymPartitions (-1)) lam k).card : K) +
      if Finsupp.single (0 : Fin 1) 2 ≤ Finsupp.single (0 : Fin 1) k then
        1 * MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k - Finsupp.single (0 : Fin 1) 2) _
      else 0
  have hle : Finsupp.single (0 : Fin 1) 2 ≤ Finsupp.single (0 : Fin 1) k ↔ 2 ≤ k :=
    ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩
  by_cases hk : k < 2
  · rw [ite_eq_right_iff.mpr fun h ↦ by have := hle.mp h; omega, add_zero,
      card_projUpSet_negOneAsym_of_lt_two hk]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr (by omega)) h, one_mul]
    have hsub : Finsupp.single (0 : Fin 1) (m + 2) - Finsupp.single (0 : Fin 1) 2 =
        Finsupp.single (0 : Fin 1) m := by
      refine Finsupp.ext fun i ↦ ?_; fin_cases i; simp
    rw [hsub, coeff_liftLinear_youngProj_dualDown, ← Nat.cast_add,
      card_projUpSet_negOneAsym_add_two]

/-- Theorem 3.1, Equation `(19)` (pointwise form):
`π_{ℙ_asym^{-1}} (U_x F) = (1 + x²) · π_{ℙ_asym^{-1}} (D^*_x F)`. -/
theorem proj_negOneAsymPartitions_up (K : Type*) [CommRing K]
    (F : MvPowerSeries (Fin 1) (YoungDiagram →₀ K)) :
    MvPowerSeries.liftLinear (youngProj K (kAsymPartitions (-1))) (youngUpOp K 0 F) =
      (1 + MvPowerSeries.X 0 ^ 2) *
        MvPowerSeries.liftLinear (youngProj K (kAsymPartitions (-1))) (youngDualDownOp K 0 F) := by
  simpa only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self] using
    LinearMap.congr_fun (proj_negOneAsymPartitions_up_comp K) F

end Papers.arxiv_2404_04014
