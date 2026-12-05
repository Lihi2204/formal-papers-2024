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
public import Papers.arxiv_2404_04014.GrowthDiagrams
public import Papers.arxiv_2404_04014.GrowthInsertion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Cauchy, Dual Cauchy, and Skew Cauchy Identities

Formalization of the Cauchy, dual Cauchy, skew Cauchy, and skew dual Cauchy identities (both
algebraically from Theorem 2.4 and bijectively from skew/rectangular RSK and dual RSK) and the
equivalence between Theorem 2.4 and Theorem 2.13 for Florian Schreier-Aigner, *Growth diagram
proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Sections 1, 2.1, and 2.4). The
squarefree specialization (`(125)`) and Pieri / dual Pieri rules (`(1302)`, `(1305)`,
`(1311)`–`(1312)`) are formalized in `Papers.«arxiv-2404.04014».PieriIdentities`. All declarations
in this module rely only on standard Lean axioms.

## Main declarations

- Cauchy formal products: `cauchyProduct`, `one_sub_X_mul_cauchyProduct`,
  `cauchyProduct_eq_prod_inv`, `cauchyProduct_eq_inv_prod`, `dualCauchyProduct`,
  `substPair_one_add_X_mul_X`, `substPair_one_add_prod_eq_dualCauchyProduct`,
  `coeff_cauchyProduct`, `coeff_dualCauchyProduct`.
- Skew Cauchy & equivalence with Theorem 2.4 (Theorem 2.13): `isCoeffLocallyFinite_skewCauchy`,
  `isCoeffLocallyFinite_skewDualCauchy`, `commutation_iff_skew_cauchy`,
  `dual_commutation_iff_skew_dual_cauchy`, `skew_cauchy_alg`, `skew_cauchy_alg_field`,
  `skew_dual_cauchy_alg`.
- Combinatorial/bijective skew Cauchy proofs: `skewCauchyFiberEquiv`,
  `coeff_skew_cauchy_card_bij`, `skew_cauchy_bijective`, `skewDualCauchyFiberEquiv`,
  `coeff_skew_dual_cauchy_card_bij`, `skew_dual_cauchy_bijective`.
- Straight Cauchy (Theorem 2.3): `cauchy_identity_alg`, `cauchy_identity_alg_field`,
  `cauchy_identity_bijective`, `coeff_cauchy_card_bij`, `dual_cauchy_identity_alg`,
  `dual_cauchy_identity_bijective`, `coeff_dual_cauchy_card_bij`.
-/

public section
open scoped BigOperators Nat
namespace Papers.arxiv_2404_04014

/-! ### 1. Cauchy and Dual Cauchy Formal Products -/

/-- Formal Cauchy product `∏_{i,j} (1 - x_i y_j)^{-1}` in `MvPowerSeries (Fin n ⊕ Fin m) K`. -/
noncomputable def cauchyProduct (K : Type*) [CommRing K] (n m : ℕ) :
    MvPowerSeries (Fin n ⊕ Fin m) K :=
  ∏ i : Fin n, ∏ j : Fin m, MvPowerSeries.substPair (invOneSubXY K) (Sum.inl i) (Sum.inr j)

theorem cauchyProduct_def (K : Type*) [CommRing K] (n m : ℕ) :
    cauchyProduct K n m =
      ∏ i : Fin n, ∏ j : Fin m,
        MvPowerSeries.substPair (invOneSubXY K) (Sum.inl i) (Sum.inr j) := by rfl

/-- Formal dual Cauchy product `∏_{i,j} (1 + x_i y_j)` in `MvPowerSeries (Fin n ⊕ Fin m) K`. -/
noncomputable def dualCauchyProduct (K : Type*) [CommRing K] (n m : ℕ) :
    MvPowerSeries (Fin n ⊕ Fin m) K :=
  ∏ i : Fin n, ∏ j : Fin m, (1 + MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))

theorem dualCauchyProduct_def (K : Type*) [CommRing K] (n m : ℕ) :
    dualCauchyProduct K n m =
      ∏ i : Fin n, ∏ j : Fin m,
        (1 + MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j)) := by rfl

theorem substPair_one_sub_X_mul_X (K : Type*) [CommRing K] {σ : Type*} (i j : σ) :
    MvPowerSeries.substPair (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)
        i j = 1 - MvPowerSeries.X i * MvPowerSeries.X j := by
  rw [MvPowerSeries.substPair_sub, MvPowerSeries.substPair_one, MvPowerSeries.substPair_mul,
    MvPowerSeries.substPair_X_zero, MvPowerSeries.substPair_X_one]

theorem substPair_one_add_X_mul_X (K : Type*) [CommRing K] {σ : Type*} (i j : σ) :
    MvPowerSeries.substPair (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)
        i j = 1 + MvPowerSeries.X i * MvPowerSeries.X j := by
  rw [MvPowerSeries.substPair_add, MvPowerSeries.substPair_one, MvPowerSeries.substPair_mul,
    MvPowerSeries.substPair_X_zero, MvPowerSeries.substPair_X_one]

theorem substPair_one_add_prod_eq_dualCauchyProduct (K : Type*) [CommRing K] (n m : ℕ) :
    (∏ i : Fin n, ∏ j : Fin m,
      MvPowerSeries.substPair
        (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)
        (Sum.inl i) (Sum.inr j)) = dualCauchyProduct K n m := by
  rw [dualCauchyProduct_def]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    substPair_one_add_X_mul_X K (Sum.inl i) (Sum.inr j)

theorem one_sub_X_mul_cauchyProduct (K : Type*) [CommRing K] (n m : ℕ) :
    (∏ i : Fin n, ∏ j : Fin m,
      (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))) *
        cauchyProduct K n m = 1 := by
  rw [cauchyProduct_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← substPair_one_sub_X_mul_X K (Sum.inl i) (Sum.inr j), ← MvPowerSeries.substPair_mul,
    one_sub_X_mul_invOneSubXY K, MvPowerSeries.substPair_one]

theorem cauchyProduct_eq_prod_inv (K : Type*) [Field K] (n m : ℕ) :
    cauchyProduct K n m =
      ∏ i : Fin n, ∏ j : Fin m,
        (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))⁻¹ := by
  rw [cauchyProduct_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [← substPair_one_sub_X_mul_X K (Sum.inl i) (Sum.inr j), ← MvPowerSeries.substPair_mul,
    mul_comm (invOneSubXY K), one_sub_X_mul_invOneSubXY K, MvPowerSeries.substPair_one]

theorem cauchyProduct_eq_inv_prod (K : Type*) [Field K] (n m : ℕ) :
    cauchyProduct K n m =
      (∏ i : Fin n, ∏ j : Fin m,
        (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j)))⁻¹ :=
  (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [map_prod])).mpr
    ((mul_comm _ _).trans (one_sub_X_mul_cauchyProduct K n m))

private lemma mapDomain_inl_add_inr {n m : ℕ} (d : Fin n ⊕ Fin m →₀ ℕ) :
    Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)) +
      Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)) = d := by
  ext x; rcases x with i | j
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, h⟩; cases h), add_zero]; rfl
  · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, h⟩; cases h),
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]; rfl

private lemma coeff_rename_mapDomain_inj {σ τ K : Type*} [CommRing K]
    {f : σ → τ} (hf : Function.Injective f) [Filter.TendstoCofinite f]
    (p : MvPowerSeries σ K) (x : σ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain f x) (MvPowerSeries.rename f p) =
      MvPowerSeries.coeff x p := by
  have h : MvPowerSeries.rename f p = MvPowerSeries.rename (⇑(⟨f, hf⟩ : σ ↪ τ)) p := by congr!
  have hemb : Finsupp.embDomain ⟨f, hf⟩ x = Finsupp.mapDomain f x := by
    classical
    ext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hy
      simp only [Finsupp.embDomain_apply, Function.Embedding.coeFn_mk,
        Finsupp.mapDomain_apply_of_injective hf]
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      rw [dite_eq_left hex, hf hex.choose_spec]
    · rw [Finsupp.embDomain_of_notMem_range ⟨f, hf⟩ x y hy,
      Finsupp.mapDomain_of_notMem_range _ _ hy]
  rw [h, ← hemb]
  exact MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ p x

theorem coeff_rename_inl_mul_rename_inr {n m : ℕ} {K : Type*} [CommRing K]
    (P : MvPowerSeries (Fin n) K) (Q : MvPowerSeries (Fin m) K) (d : Fin n ⊕ Fin m →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) P *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) Q) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)) P *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)) Q := by
  classical
  let q₁ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)
  let q₂ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)
  have huniq : ∀ r₁ r₂, Finsupp.mapDomain Sum.inl r₁ + Finsupp.mapDomain Sum.inr r₂ = d →
      r₁ = q₁ ∧ r₂ = q₂ := fun r₁ r₂ hd ↦ ⟨Finsupp.ext fun i ↦ by
      have ha := congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inl i)) hd
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; cases hj), add_zero] at ha
      exact ha,
    Finsupp.ext fun j ↦ by
      have hb := congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inr j)) hd
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; cases hi),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add] at hb
      exact hb⟩
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
    (Finsupp.mapDomain Sum.inl q₁, Finsupp.mapDomain Sum.inr q₂)]
  · rw [coeff_rename_mapDomain_inj Sum.inl_injective,
      coeff_rename_mapDomain_inj Sum.inr_injective]
  · rintro ⟨p₁, p₂⟩ hp hne
    by_cases hr₁ : p₁ ∈ Set.range (Finsupp.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin m))
    · by_cases hr₂ : p₂ ∈ Set.range (Finsupp.mapDomain (Sum.inr : Fin m → Fin n ⊕ Fin m))
      · rcases hr₁ with ⟨r₁, rfl⟩; rcases hr₂ with ⟨r₂, rfl⟩
        rcases huniq r₁ r₂ (Finset.mem_antidiagonal.mp hp) with ⟨rfl, rfl⟩; exact absurd rfl hne
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr₂, mul_zero]
    · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr₁, zero_mul]
  · intro hn; exact absurd (Finset.mem_antidiagonal.mpr (mapDomain_inl_add_inr d)) hn

private lemma coeff_mul_rename_inl_mul_rename_inr {n m : ℕ} {K : Type*} [CommRing K]
    (A : MvPowerSeries (Fin n ⊕ Fin m) K) (P : MvPowerSeries (Fin n) K)
    (Q : MvPowerSeries (Fin m) K) (d : Fin n ⊕ Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (A * (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) P *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) Q)) =
      ∑ p ∈ Finset.antidiagonal d, MvPowerSeries.coeff p.1 A *
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)) P *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ p.2 (Sum.inr j)) Q) := by
  rw [MvPowerSeries.coeff_mul]; simp_rw [coeff_rename_inl_mul_rename_inr]

theorem coeff_cauchyProduct (K : Type*) [CommRing K] (n m : ℕ)
    (d : Fin n ⊕ Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (cauchyProduct K n m) =
      (Nat.card {A : Fin n → Fin m → ℕ //
        (∀ i : Fin n, ∑ j : Fin m, A i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A i j = d (Sum.inr j))} : K) := by
  classical
  have hprod : cauchyProduct K n m = ∏ p : Fin n × Fin m,
      MvPowerSeries.substPair (invOneSubXY K) (Sum.inl p.1) (Sum.inr p.2) :=
    (Fintype.prod_prod_type (f := fun p : Fin n × Fin m ↦
      MvPowerSeries.substPair (invOneSubXY K) (Sum.inl p.1) (Sum.inr p.2))).symm
  rw [hprod, MvPowerSeries.coeff_prod]
  let cond : (Fin n × Fin m) → (Fin n ⊕ Fin m →₀ ℕ) → Prop := fun p u ↦
    u = u (Sum.inl p.1) • Finsupp.single (Sum.inl p.1) 1 +
      u (Sum.inr p.2) • Finsupp.single (Sum.inr p.2) 1 ∧ u (Sum.inl p.1) = u (Sum.inr p.2)
  have hterm : ∀ (p : Fin n × Fin m) (u : Fin n ⊕ Fin m →₀ ℕ),
      MvPowerSeries.coeff u
          (MvPowerSeries.substPair (invOneSubXY K) (Sum.inl p.1) (Sum.inr p.2)) =
        if cond p u then (1 : K) else 0 := fun p u ↦ by
    rw [MvPowerSeries.coeff_substPair_of_ne Sum.inl_ne_inr]
    by_cases h1 : u = u (Sum.inl p.1) • Finsupp.single (Sum.inl p.1) 1 +
        u (Sum.inr p.2) • Finsupp.single (Sum.inr p.2) 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, coeff_invOneSubXY]
      by_cases h2 : u (Sum.inl p.1) = u (Sum.inr p.2)
      · have he01 : (u (Sum.inl p.1) • Finsupp.single (0 : Fin 2) 1 +
            u (Sum.inr p.2) • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 =
            (u (Sum.inl p.1) • Finsupp.single (0 : Fin 2) 1 +
            u (Sum.inr p.2) • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 := by simp [h2]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd he01 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h1, h2⟩ hn]
      · have hne : (u (Sum.inl p.1) • Finsupp.single (0 : Fin 2) 1 +
            u (Sum.inr p.2) • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 ≠
            (u (Sum.inl p.1) • Finsupp.single (0 : Fin 2) 1 +
            u (Sum.inr p.2) • Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 := by simp [h2]
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp.2 h2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, ite_eq_right_iff.mpr fun hp ↦ absurd hp.1 h1]
  have hprod_term : ∀ l : (Fin n × Fin m) →₀ (Fin n ⊕ Fin m →₀ ℕ),
      (∏ p : Fin n × Fin m, MvPowerSeries.coeff (l p)
          (MvPowerSeries.substPair (invOneSubXY K) (Sum.inl p.1) (Sum.inr p.2))) =
        if ∀ p : Fin n × Fin m, cond p (l p) then (1 : K) else 0 := fun l ↦ by
    simp_rw [hterm]
    by_cases h : ∀ p : Fin n × Fin m, cond p (l p)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      exact Finset.prod_eq_one fun p _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (h p) hn
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
      obtain ⟨p, hp⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right_iff.mpr fun hc ↦ absurd hc hp)
  simp_rw [hprod_term, Finset.sum_boole]
  let eqv : {l : (Fin n × Fin m) →₀ (Fin n ⊕ Fin m →₀ ℕ) //
      l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n × Fin m)) d ∧
        ∀ p, cond p (l p)} ≃
      {A : Fin n → Fin m → ℕ //
        (∀ i : Fin n, ∑ j : Fin m, A i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A i j = d (Sum.inr j))} :=
    { toFun := fun ⟨l, hl, hcond⟩ ↦ ⟨fun i j ↦ l (i, j) (Sum.inl i),
        fun i ↦ by
          have hd := (Finset.mem_finsuppAntidiag.mp hl).1
          rw [← hd]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = _) fun j _ ↦ ?_
          rw [Finset.sum_eq_single i (fun i' _ hne ↦ by rw [(hcond (i', j)).1]; simp [hne])
            (fun hn ↦ absurd (Finset.mem_univ i) hn)],
        fun j ↦ by
          have hd := (Finset.mem_finsuppAntidiag.mp hl).1
          rw [← hd]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun i _ ↦ ?_
          rw [Finset.sum_eq_single j (fun j' _ hne ↦ by rw [(hcond (i, j')).1]; simp [hne])
            (fun hn ↦ absurd (Finset.mem_univ j) hn)]
          exact (hcond (i, j)).2⟩
      invFun := fun ⟨A, hr, hc⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm fun p ↦
          A p.1 p.2 • Finsupp.single (Sum.inl p.1) 1 + A p.1 p.2 • Finsupp.single (Sum.inr p.2) 1,
        Finset.mem_finsuppAntidiag.mpr ⟨Finsupp.ext fun x ↦ by
          rcases x with i | j
          · simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
            simpa [Finsupp.single_apply] using hr i
          · simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
            rw [Finset.sum_comm]; simpa [Finsupp.single_apply] using hc j,
          fun _ _ ↦ Finset.mem_univ _⟩,
        fun p ↦ ⟨by simp, by simp⟩⟩
      left_inv := fun ⟨l, _, hcond⟩ ↦ Subtype.ext (Finsupp.ext fun p ↦ by
        simp only [Finsupp.equivFunOnFinite]
        have hc := hcond p; conv_rhs => rw [hc.1, ← hc.2]
        simp)
      right_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ by simp) }
  have hfilt : ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin n × Fin m)) d).filter
      fun l ↦ ∀ p, cond p (l p)).card =
      Nat.card {A : Fin n → Fin m → ℕ //
        (∀ i : Fin n, ∑ j : Fin m, A i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A i j = d (Sum.inr j))} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun l ↦ by simp [Finset.mem_filter]).trans eqv)
  rw [hfilt]

theorem coeff_dualCauchyProduct (K : Type*) [CommRing K] (n m : ℕ)
    (d : Fin n ⊕ Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (dualCauchyProduct K n m) =
      (Nat.card {B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} //
        (∀ i : Fin n, ∑ j : Fin m, B.1 i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, B.1 i j = d (Sum.inr j))} : K) := by
  classical
  have hprod : dualCauchyProduct K n m = ∏ p : Fin n × Fin m,
      (1 + MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2)) :=
    (Fintype.prod_prod_type (f := fun p : Fin n × Fin m ↦
      1 + MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2))).symm
  rw [hprod, Finset.prod_one_add, map_sum]
  let wt : Finset (Fin n × Fin m) → (Fin n ⊕ Fin m →₀ ℕ) := fun S ↦
    ∑ p ∈ S, (Finsupp.single (Sum.inl p.1) 1 + Finsupp.single (Sum.inr p.2) 1)
  have hmon : ∀ S : Finset (Fin n × Fin m),
      (∏ p ∈ S, (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
          MvPowerSeries (Fin n ⊕ Fin m) K)) = MvPowerSeries.monomial (wt S) 1 := fun S ↦ by
    have hX : ∀ p : Fin n × Fin m,
        (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
            MvPowerSeries (Fin n ⊕ Fin m) K) =
          MvPowerSeries.monomial
            (Finsupp.single (Sum.inl p.1) 1 + Finsupp.single (Sum.inr p.2) 1) 1 := fun p ↦ by
      rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
    simp_rw [hX, MvPowerSeries.prod_monomial]; simp [wt]
  simp_rw [hmon, MvPowerSeries.coeff_monomial, eq_comm (a := d)]
  have hwt_inl : ∀ (S : Finset (Fin n × Fin m)) (i : Fin n),
      wt S (Sum.inl i) = ∑ j : Fin m, if (i, j) ∈ S then 1 else 0 := fun S i ↦ by
    dsimp [wt]; rw [Finsupp.coe_finsetSum, Finset.sum_apply, ← Finset.univ_inter S,
      ← Finset.sum_ite_mem Finset.univ S, Fintype.sum_prod_type]
    have h1 : ∀ (x : Fin n) (y : Fin m),
        (if (x, y) ∈ S then (Finsupp.single (Sum.inl x) 1 +
          Finsupp.single (Sum.inr y) 1 : Fin n ⊕ Fin m →₀ ℕ) (Sum.inl i) else 0) =
          if x = i then (if (i, y) ∈ S then 1 else 0) else 0 := fun x y ↦ by
      by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    simp_rw [h1]; simp [Finset.sum_ite_eq']
  have hwt_inr : ∀ (S : Finset (Fin n × Fin m)) (j : Fin m),
      wt S (Sum.inr j) = ∑ i : Fin n, if (i, j) ∈ S then 1 else 0 := fun S j ↦ by
    dsimp [wt]; rw [Finsupp.coe_finsetSum, Finset.sum_apply, ← Finset.univ_inter S,
      ← Finset.sum_ite_mem Finset.univ S, Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ (y : Fin m) (x : Fin n),
        (if (x, y) ∈ S then (Finsupp.single (Sum.inl x) 1 +
          Finsupp.single (Sum.inr y) 1 : Fin n ⊕ Fin m →₀ ℕ) (Sum.inr j) else 0) =
          if y = j then (if (x, j) ∈ S then 1 else 0) else 0 := fun y x ↦ by
      by_cases hy : y = j
      · subst hy; simp
      · simp [hy]
    simp_rw [h1]; simp [Finset.sum_ite_eq']
  let eqv : {S : Finset (Fin n × Fin m) // wt S = d} ≃
      {B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} //
        (∀ i : Fin n, ∑ j : Fin m, B.1 i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, B.1 i j = d (Sum.inr j))} :=
    { toFun := fun ⟨S, hS⟩ ↦
        ⟨⟨fun i j ↦ if (i, j) ∈ S then 1 else 0, fun _ _ ↦ by dsimp only; split_ifs <;> omega⟩,
          fun i ↦ by rw [← hwt_inl S i, hS], fun j ↦ by rw [← hwt_inr S j, hS]⟩
      invFun := fun ⟨B, hr, hc⟩ ↦
        ⟨Finset.univ.filter fun p : Fin n × Fin m ↦ B.1 p.1 p.2 = 1, Finsupp.ext fun x ↦ by
          have h1 : ∀ i j, (if (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin m ↦ B.1 p.1 p.2 = 1)
              then 1 else 0) = B.1 i j := fun i j ↦ by
            have := B.2 i j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          rcases x with i | j
          · rw [hwt_inl]; simp_rw [h1]; exact hr i
          · rw [hwt_inr]; simp_rw [h1]; exact hc j⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext ⟨i, j⟩; simp)
      right_inv := fun ⟨B, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ funext fun j ↦ by
        have := B.2 i j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega)) }
  rw [Finset.sum_boole, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact congrArg Nat.cast
    (Nat.card_congr ((Equiv.subtypeEquivRight fun S ↦ by simp).trans eqv))

/-! ### 2. Theorem 2.13 — Algebraic Proof and Equivalence with Theorem 2.4 -/

theorem isCoeffLocallyFinite_skewCauchy (n m : ℕ) (K : Type*) [CommRing K]
    (lam rho : YoungDiagram) :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) ∧
    IsCoeffLocallyFinite (fun μ : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) := by
  have h := isCoeffLocallyFinite_skew_cauchy_sums YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) n m lam rho
  simpa only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_eq_posetDualSkewSeries] using h

theorem isCoeffLocallyFinite_skewDualCauchy (n m : ℕ) (K : Type*) [CommRing K]
    (lam rho : YoungDiagram) :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam.transpose ν.transpose : MvPowerSeries (Fin m) K)) ∧
    IsCoeffLocallyFinite (fun μ : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K μ.transpose rho.transpose : MvPowerSeries (Fin m) K)) := by
  have h := isCoeffLocallyFinite_skew_cauchy_sums YoungDiagram.card (youngHorizWeight K)
    (youngVertWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngVertWeight K) n m lam rho
  simpa only [← skewSchurPoly_eq_posetSkewSeries,
    ← skewSchurPoly_transpose_eq_posetDualSkewSeries] using h

/-- Equivalence between Theorem 2.4 (`D_1 ∘ U_0 = (1 - X_0 X_1)⁻¹ • U_0 ∘ D_1`) and the skew
Cauchy identity of Theorem 2.13 across all `(n, m, lam, rho)`. -/
theorem commutation_iff_skew_cauchy (K : Type*) [CommRing K] :
    ((youngDownOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul (invOneSubXY K)).comp
        ((youngUpOp K (0 : Fin 2)).comp (youngDownOp K (1 : Fin 2)))) ↔
      ∀ (n m : ℕ) (lam rho : YoungDiagram),
        seriesFinsum (fun ν : YoungDiagram ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) =
          cauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
            MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
              MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
                (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) := by
  rw [youngDownOp_def, youngUpOp_def]
  have h := poset_commutation_iff_skew_cauchy YoungDiagram.card (youngHorizWeight K)
    (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) (invOneSubXY K)
  simpa only [← skewSchurPoly_eq_posetSkewSeries, ← skewSchurPoly_eq_posetDualSkewSeries,
    ← cauchyProduct_def] using h

/-- Equivalence between Theorem 2.4 (`D^*_1 ∘ U_0 = (1 + X_0 X_1) • U_0 ∘ D^*_1`) and the skew
dual Cauchy identity of Theorem 2.13 across all `(n, m, lam, rho)`. -/
theorem dual_commutation_iff_skew_dual_cauchy (K : Type*) [CommRing K] :
    ((youngDualDownOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)).comp
        ((youngUpOp K (0 : Fin 2)).comp (youngDualDownOp K (1 : Fin 2)))) ↔
      ∀ (n m : ℕ) (lam rho : YoungDiagram),
        seriesFinsum (fun ν : YoungDiagram ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (TauCeti.skewSchurPoly m K lam.transpose ν.transpose :
                MvPowerSeries (Fin m) K)) =
          dualCauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
            MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
              MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
                (TauCeti.skewSchurPoly m K μ.transpose rho.transpose :
                  MvPowerSeries (Fin m) K)) := by
  rw [youngDualDownOp_def, youngUpOp_def]
  have h := poset_commutation_iff_skew_cauchy YoungDiagram.card (youngHorizWeight K)
    (youngVertWeight K) (isRankedWeight_youngHorizWeight K)
    (isDualRankedWeight_youngVertWeight K) (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)
  simpa only [← skewSchurPoly_eq_posetSkewSeries,
    ← skewSchurPoly_transpose_eq_posetDualSkewSeries,
    substPair_one_add_prod_eq_dualCauchyProduct] using h

/-- Theorem 2.13 (skew Cauchy identity, algebraic proof via Theorem 2.4). -/
theorem skew_cauchy_alg (K : Type*) [CommRing K] (n m : ℕ) (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) =
      cauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) :=
  (commutation_iff_skew_cauchy K).mp (youngDownOp_comp_youngUpOp K) n m lam rho

/-- Theorem 2.13 (skew Cauchy identity over a field, inverse-product form). -/
theorem skew_cauchy_alg_field (K : Type*) [Field K] (n m : ℕ) (lam rho : YoungDiagram) :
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
  rw [← cauchyProduct_eq_prod_inv]; exact skew_cauchy_alg K n m lam rho

/-- Theorem 2.13 (skew dual Cauchy identity, algebraic proof via Theorem 2.4). -/
theorem skew_dual_cauchy_alg (K : Type*) [CommRing K] (n m : ℕ) (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam.transpose ν.transpose : MvPowerSeries (Fin m) K)) =
      dualCauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly m K μ.transpose rho.transpose : MvPowerSeries (Fin m) K)) :=
  (dual_commutation_iff_skew_dual_cauchy K).mp (youngDualDownOp_comp_youngUpOp K) n m lam rho

/-! ### 3. Theorem 2.13 — Combinatorial / Bijective Proof via `skewRSKEquiv` & `skewDualRSKEquiv` -/

private lemma coeff_skewSchurPoly_transpose (m : ℕ) (K : Type*) [CommRing K]
    (inner outer : YoungDiagram) (d : Fin m →₀ ℕ) :
    (TauCeti.skewSchurPoly m K inner.transpose outer.transpose).coeff d =
      (Nat.card {T : YoungDiagram.BoundedSkewDualSSYT m inner outer // T.weight = d} : K) := by
  classical
  rw [YoungDiagram.skewSchurPoly_transpose_eq_sum_boundedSkewDualSSYT, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

private lemma card_pair_weight_fiber {n m : ℕ} {α β : YoungDiagram → Type*}
    (w₁ : ∀ {ν}, α ν → (Fin n →₀ ℕ)) (w₂ : ∀ {ν}, β ν → (Fin m →₀ ℕ))
    (hfin : ∀ ν, Finite (α ν) ∧ Finite (β ν)) (d : Fin n ⊕ Fin m →₀ ℕ) (N : ℕ)
    (hcard : ∀ ν (P : α ν), (∀ i, w₁ P i = d (Sum.inl i)) → ν.card = N) :
    Nat.card {y : Σ ν : YoungDiagram, α ν × β ν //
        (∀ i : Fin n, w₁ y.2.1 i = d (Sum.inl i)) ∧
          (∀ j : Fin m, w₂ y.2.2 j = d (Sum.inr j))} =
      ∑ ν ∈ diagramsOfCard N,
        Nat.card {P : α ν // w₁ P = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} *
          Nat.card {Q : β ν // w₂ Q = Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)} := by
  let q₁ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)
  let q₂ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)
  let eqv : {y : Σ ν : YoungDiagram, α ν × β ν //
        (∀ i : Fin n, w₁ y.2.1 i = d (Sum.inl i)) ∧
          (∀ j : Fin m, w₂ y.2.2 j = d (Sum.inr j))} ≃
      Σ ν : ↥(diagramsOfCard N), {P : α ν.1 // w₁ P = q₁} × {Q : β ν.1 // w₂ Q = q₂} :=
    { toFun := fun ⟨⟨ν, P, Q⟩, hp, hq⟩ ↦
        ⟨⟨ν, mem_diagramsOfCard.mpr (hcard ν P hp)⟩, ⟨P, Finsupp.ext hp⟩, ⟨Q, Finsupp.ext hq⟩⟩
      invFun := fun ⟨ν, P, Q⟩ ↦
        ⟨⟨ν.1, P.1, Q.1⟩, fun i ↦ by rw [P.2]; rfl, fun j ↦ by rw [Q.2]; rfl⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have instFin : ∀ ν : ↥(diagramsOfCard N),
      Finite ({P : α ν.1 // w₁ P = q₁} × {Q : β ν.1 // w₂ Q = q₂}) := fun ν ↦ by
    have := (hfin ν.1).1; have := (hfin ν.1).2; infer_instance
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp_rw [Nat.card_prod]
  exact Finset.sum_coe_sort (diagramsOfCard N)
    fun ν ↦ Nat.card {P : α ν // w₁ P = q₁} * Nat.card {Q : β ν // w₂ Q = q₂}

private lemma card_triple_weight_fiber {n m : ℕ} (lam : YoungDiagram)
    {M : Type*} [Finite M] (mr : M → Fin n → ℕ) (mc : M → Fin m → ℕ)
    {α β : YoungDiagram → Type*} (w₁ : ∀ {μ}, α μ → (Fin n →₀ ℕ)) (w₂ : ∀ {μ}, β μ → (Fin m →₀ ℕ))
    (hfin : ∀ μ, Finite (α μ) ∧ Finite (β μ))
    (hle : ∀ μ, α μ → μ.card ≤ lam.card) (d : Fin n ⊕ Fin m →₀ ℕ) :
    Nat.card {x : Σ μ : YoungDiagram, M × α μ × β μ //
        (∀ i : Fin n, w₁ x.2.2.1 i + mr x.2.1 i = d (Sum.inl i)) ∧
          (∀ j : Fin m, w₂ x.2.2.2 j + mc x.2.1 j = d (Sum.inr j))} =
      ∑ μ ∈ (Finset.range (lam.card + 1)).biUnion diagramsOfCard,
        ∑ p ∈ Finset.antidiagonal d,
          Nat.card {A : M //
              (∀ i : Fin n, mr A i = p.1 (Sum.inl i)) ∧
                (∀ j : Fin m, mc A j = p.1 (Sum.inr j))} *
            (Nat.card {S : α μ //
                w₁ S = Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)} *
              Nat.card {T : β μ //
                w₂ T = Finsupp.equivFunOnFinite.symm fun j ↦ p.2 (Sum.inr j)}) := by
  let Sμ := (Finset.range (lam.card + 1)).biUnion diagramsOfCard
  let Triple := fun μ : YoungDiagram ↦
    {t : M × α μ × β μ // (∀ i : Fin n, w₁ t.2.1 i + mr t.1 i = d (Sum.inl i)) ∧
      (∀ j : Fin m, w₂ t.2.2 j + mc t.1 j = d (Sum.inr j))}
  let eqv1 : {x : Σ μ : YoungDiagram, M × α μ × β μ //
        (∀ i : Fin n, w₁ x.2.2.1 i + mr x.2.1 i = d (Sum.inl i)) ∧
          (∀ j : Fin m, w₂ x.2.2.2 j + mc x.2.1 j = d (Sum.inr j))} ≃ Σ μ : ↥Sμ, Triple μ.1 :=
    { toFun := fun ⟨⟨μ, A, S, T⟩, h1, h2⟩ ↦ ⟨⟨μ, Finset.mem_biUnion.mpr
        ⟨μ.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hle μ S)), mem_diagramsOfCard.mpr rfl⟩⟩,
        ⟨(A, S, T), h1, h2⟩⟩
      invFun := fun ⟨μ, t⟩ ↦ ⟨⟨μ.1, t.1⟩, t.2⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  have hfinT : ∀ μ : ↥Sμ, Finite (Triple μ.1) := fun μ ↦ by
    have := (hfin μ.1).1; have := (hfin μ.1).2; infer_instance
  rw [Nat.card_congr eqv1, Nat.card_sigma]
  have hsum_sort : (∑ a : ↥Sμ, Nat.card (Triple a.1)) = ∑ μ ∈ Sμ, Nat.card (Triple μ) :=
    Finset.sum_coe_sort Sμ (fun μ ↦ Nat.card (Triple μ))
  rw [hsum_sort]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  let g : Triple μ → ↥(Finset.antidiagonal d) := fun ⟨⟨A, S, T⟩, h1, h2⟩ ↦
    ⟨(Finsupp.equivFunOnFinite.symm (Sum.elim (mr A) (mc A)),
        Finsupp.equivFunOnFinite.symm (Sum.elim (fun i ↦ w₁ S i) (fun j ↦ w₂ T j))),
      Finset.mem_antidiagonal.mpr (Finsupp.ext fun z ↦ by
        rcases z with i | j
        · simpa [add_comm] using h1 i
        · simpa [add_comm] using h2 j)⟩
  let eqv2 : Triple μ ≃
      Σ p : ↥(Finset.antidiagonal d),
        {A : M // (∀ i, mr A i = p.1.1 (Sum.inl i)) ∧ (∀ j, mc A j = p.1.1 (Sum.inr j))} ×
          ({S : α μ // w₁ S = Finsupp.equivFunOnFinite.symm fun i ↦ p.1.2 (Sum.inl i)} ×
            {T : β μ // w₂ T = Finsupp.equivFunOnFinite.symm fun j ↦ p.1.2 (Sum.inr j)}) :=
    (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun p ↦
      { toFun := fun ⟨⟨⟨A, S, T⟩, _, _⟩, hgp⟩ ↦
          have hp1 := (Prod.mk.inj (congrArg Subtype.val hgp)).1
          have hp2 := (Prod.mk.inj (congrArg Subtype.val hgp)).2
          by
            dsimp [g] at hp1 hp2
            exact ⟨⟨A,
              fun i ↦ by simpa using congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inl i)) hp1,
              fun j ↦ by simpa using congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inr j)) hp1⟩,
              ⟨S, Finsupp.ext fun i ↦ by
                simpa using congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inl i)) hp2⟩,
              ⟨T, Finsupp.ext fun j ↦ by
                simpa using congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inr j)) hp2⟩⟩
        invFun := fun ⟨⟨A, hA1, hA2⟩, ⟨S, hS⟩, ⟨T, hT⟩⟩ ↦ ⟨⟨(A, S, T),
          fun i ↦ by
            have hd := congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inl i))
              (Finset.mem_antidiagonal.mp p.2)
            have hSi : w₁ S i = p.1.2 (Sum.inl i) := by rw [hS]; rfl
            have hAi := hA1 i; dsimp only; rw [Finsupp.add_apply] at hd; omega,
          fun j ↦ by
            have hd := congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inr j))
              (Finset.mem_antidiagonal.mp p.2)
            have hTj : w₂ T j = p.1.2 (Sum.inr j) := by rw [hT]; rfl
            have hAj := hA2 j; dsimp only; rw [Finsupp.add_apply] at hd; omega⟩,
          by
            dsimp [g]
            exact Subtype.ext (Prod.ext
              (Finsupp.ext fun z ↦ by
                rcases z with i | j
                · dsimp only; exact hA1 i
                · dsimp only; exact hA2 j)
              (Finsupp.ext fun z ↦ by
                rcases z with i | j
                · dsimp only; exact congrArg (fun u : Fin n →₀ ℕ ↦ u i) hS
                · dsimp only; exact congrArg (fun u : Fin m →₀ ℕ ↦ u j) hT))⟩
        left_inv := fun ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl })
  have hfinP : ∀ p : ↥(Finset.antidiagonal d),
      Finite ({A : M // (∀ i, mr A i = p.1.1 (Sum.inl i)) ∧ (∀ j, mc A j = p.1.1 (Sum.inr j))} ×
        ({S : α μ // w₁ S = Finsupp.equivFunOnFinite.symm fun i ↦ p.1.2 (Sum.inl i)} ×
          {T : β μ // w₂ T = Finsupp.equivFunOnFinite.symm fun j ↦ p.1.2 (Sum.inr j)})) :=
    fun _ ↦ by have := (hfin μ).1; have := (hfin μ).2; infer_instance
  rw [Nat.card_congr eqv2, Nat.card_sigma]
  simp_rw [Nat.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal d) (fun p ↦
    Nat.card {A : M // (∀ i : Fin n, mr A i = p.1 (Sum.inl i)) ∧
        (∀ j : Fin m, mc A j = p.1 (Sum.inr j))} *
      (Nat.card {S : α μ // w₁ S = Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)} *
        Nat.card {T : β μ // w₂ T = Finsupp.equivFunOnFinite.symm fun j ↦ p.2 (Sum.inr j)}))

private lemma support_skew_lhs_subset {n m : ℕ} {K : Type*} [CommRing K]
    (rho : YoungDiagram) (Q : YoungDiagram → MvPowerSeries (Fin m) K) (d : Fin n ⊕ Fin m →₀ ℕ) :
    (Function.support fun ν : YoungDiagram ↦
      MvPowerSeries.coeff d
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) (Q ν))) ⊆
      ↑(diagramsOfCard (rho.card + ∑ i : Fin n, d (Sum.inl i))) := fun ν hν ↦ by
  classical
  rw [Function.mem_support, coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_coe,
    TauCeti.coeff_skewSchurPoly] at hν
  have hne : Nat.card {P : TauCeti.BoundedSkewSSYT n rho ν //
      P.weight = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} ≠ 0 := fun hz ↦
    hν (by rw [hz, Nat.cast_zero, zero_mul])
  obtain ⟨P, hP⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  have hle : rho.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr P.1.le)
  have hsum := P.sum_weight
  have hpi : ∑ i : Fin n, P.weight i = ∑ i : Fin n, d (Sum.inl i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hP]; rfl
  rw [Finset.mem_coe, mem_diagramsOfCard]; omega

private lemma support_skew_rhs_subset {n m : ℕ} {K : Type*} [CommRing K]
    (lam : YoungDiagram) (P : MvPowerSeries (Fin n ⊕ Fin m) K)
    (R : YoungDiagram → MvPowerSeries (Fin m) K) (d : Fin n ⊕ Fin m →₀ ℕ) :
    (Function.support fun μ : YoungDiagram ↦
      MvPowerSeries.coeff d (P *
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) (R μ)))) ⊆
      ↑((Finset.range (lam.card + 1)).biUnion diagramsOfCard) := fun μ hμ ↦ by
  classical
  rw [Function.mem_support, MvPowerSeries.coeff_mul] at hμ
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have hr := right_ne_zero_of_mul hp
  rw [coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_coe, TauCeti.coeff_skewSchurPoly] at hr
  have hne : Nat.card {S : TauCeti.BoundedSkewSSYT n μ lam //
      S.weight = Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)} ≠ 0 := fun hz ↦
    hr (by rw [hz, Nat.cast_zero, zero_mul])
  obtain ⟨S, _⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  have hle : μ.card ≤ lam.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr S.1.le)
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨μ.card,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hle), mem_diagramsOfCard.mpr rfl⟩)

/-- Explicit weight-`d` fiber bijection induced by `skewRSKEquiv F n m lam rho` (`L1195–1206`). -/
noncomputable def skewCauchyFiberEquiv (F : LocalGrowthRules) (n m : ℕ)
    (lam rho : YoungDiagram) (d : Fin n ⊕ Fin m →₀ ℕ) :
    {x : Σ μ : YoungDiagram, (Fin n → Fin m → ℕ) ×
        TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT m μ rho //
      (∀ i : Fin n, x.2.2.1.weight i + ∑ j : Fin m, x.2.1 i j = d (Sum.inl i)) ∧
        (∀ j : Fin m, x.2.2.2.weight j + ∑ i : Fin n, x.2.1 i j = d (Sum.inr j))} ≃
      {y : Σ ν : YoungDiagram,
          TauCeti.BoundedSkewSSYT n rho ν × TauCeti.BoundedSkewSSYT m lam ν //
        (∀ i : Fin n, y.2.1.weight i = d (Sum.inl i)) ∧
          (∀ j : Fin m, y.2.2.weight j = d (Sum.inr j))} :=
  Equiv.subtypeEquiv (skewRSKEquiv F n m lam rho) fun ⟨_, A, S, T⟩ ↦ by
    simp only [weight_skewRSKEquiv_fst, weight_skewRSKEquiv_snd]

/-- Exponent-`d` finite cardinality identity for Theorem 2.13 (first skew Cauchy identity) via
`skewRSKEquiv F n m lam rho`. -/
theorem coeff_skew_cauchy_card_bij (F : LocalGrowthRules) (n m : ℕ) (lam rho : YoungDiagram)
    (d : Fin n ⊕ Fin m →₀ ℕ) :
    (∑ ν ∈ diagramsOfCard (rho.card + ∑ i : Fin n, d (Sum.inl i)),
      Nat.card {P : TauCeti.BoundedSkewSSYT n rho ν //
          P.weight = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} *
        Nat.card {Q : TauCeti.BoundedSkewSSYT m lam ν //
          Q.weight = Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)}) =
      ∑ μ ∈ (Finset.range (lam.card + 1)).biUnion diagramsOfCard,
        ∑ p ∈ Finset.antidiagonal d,
          Nat.card {A : Fin n → Fin m → ℕ //
              (∀ i : Fin n, ∑ j : Fin m, A i j = p.1 (Sum.inl i)) ∧
                (∀ j : Fin m, ∑ i : Fin n, A i j = p.1 (Sum.inr j))} *
            (Nat.card {S : TauCeti.BoundedSkewSSYT n μ lam //
                S.weight = Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)} *
              Nat.card {T : TauCeti.BoundedSkewSSYT m μ rho //
                T.weight = Finsupp.equivFunOnFinite.symm fun j ↦ p.2 (Sum.inr j)}) := by
  let N := ∑ i : Fin n, d (Sum.inl i)
  let M := {A : Fin n → Fin m → ℕ // ∀ i j, A i j ≤ N}
  have _ : Finite M := Finite.of_injective
    (fun A : M ↦ fun i j ↦ (⟨A.1 i j, Nat.lt_succ_of_le (A.2 i j)⟩ : Fin (N + 1)))
    fun _ _ h ↦ Subtype.ext (funext fun i ↦ funext fun j ↦
      congrArg Fin.val (congrFun (congrFun h i) j))
  have hlhs := card_pair_weight_fiber (fun {ν} (P : TauCeti.BoundedSkewSSYT n rho ν) ↦ P.weight)
    (fun {ν} (Q : TauCeti.BoundedSkewSSYT m lam ν) ↦ Q.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩) d (rho.card + N) fun ν P hp ↦ by
      have hle : rho.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr P.1.le)
      have hsum := P.sum_weight; simp_rw [hp] at hsum; omega
  have hrhs := card_triple_weight_fiber lam
    (M := M) (fun A i ↦ ∑ j : Fin m, A.1 i j) (fun A j ↦ ∑ i : Fin n, A.1 i j)
    (fun {μ} (S : TauCeti.BoundedSkewSSYT n μ lam) ↦ S.weight)
    (fun {μ} (T : TauCeti.BoundedSkewSSYT m μ rho) ↦ T.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩)
    (fun _ S ↦ Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr S.1.le)) d
  have hle_mat : ∀ (A : Fin n → Fin m → ℕ), (∀ i, ∑ j : Fin m, A i j ≤ d (Sum.inl i)) →
      ∀ i j, A i j ≤ N := fun A hS i j ↦ by
    have h1 : A i j ≤ ∑ j' : Fin m, A i j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 : d (Sum.inl i) ≤ N := Finset.single_le_sum (f := fun i' ↦ d (Sum.inl i'))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hSi := hS i; omega
  have hsub1 : Nat.card {x : Σ μ : YoungDiagram, (Fin n → Fin m → ℕ) ×
        TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT m μ rho //
      (∀ i : Fin n, x.2.2.1.weight i + ∑ j : Fin m, x.2.1 i j = d (Sum.inl i)) ∧
        (∀ j : Fin m, x.2.2.2.weight j + ∑ i : Fin n, x.2.1 i j = d (Sum.inr j))} =
      Nat.card {x : Σ μ : YoungDiagram, M ×
        TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT m μ rho //
      (∀ i : Fin n, x.2.2.1.weight i + ∑ j : Fin m, x.2.1.1 i j = d (Sum.inl i)) ∧
        (∀ j : Fin m, x.2.2.2.weight j + ∑ i : Fin n, x.2.1.1 i j = d (Sum.inr j))} :=
    Nat.card_congr
      { toFun := fun ⟨⟨μ, A, S, T⟩, h1, h2⟩ ↦ ⟨⟨μ, ⟨A, hle_mat A fun i ↦ by
          dsimp only at h1; have := h1 i; omega⟩, S, T⟩, h1, h2⟩
        invFun := fun ⟨⟨μ, A, S, T⟩, h1, h2⟩ ↦ ⟨⟨μ, A.1, S, T⟩, h1, h2⟩
        left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ ↦ rfl }
  have hsub2 : ∀ p ∈ Finset.antidiagonal d,
      Nat.card {A : M // (∀ i : Fin n, ∑ j : Fin m, A.1 i j = p.1 (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A.1 i j = p.1 (Sum.inr j))} =
        Nat.card {A : Fin n → Fin m → ℕ //
          (∀ i : Fin n, ∑ j : Fin m, A i j = p.1 (Sum.inl i)) ∧
            (∀ j : Fin m, ∑ i : Fin n, A i j = p.1 (Sum.inr j))} := fun p hp ↦
    Nat.card_congr
      { toFun := fun ⟨A, h1, h2⟩ ↦ ⟨A.1, h1, h2⟩
        invFun := fun ⟨A, h1, h2⟩ ↦ ⟨⟨A, hle_mat A fun i ↦ by
          have hd := congrArg (fun u : Fin n ⊕ Fin m →₀ ℕ ↦ u (Sum.inl i))
            (Finset.mem_antidiagonal.mp hp)
          rw [Finsupp.add_apply] at hd; have := h1 i; omega⟩, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← hlhs, ← (Nat.card_congr (skewCauchyFiberEquiv F n m lam rho d)), hsub1, hrhs]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_; rw [hsub2 p hp]

/-- Theorem 2.13 (skew Cauchy identity, direct bijective proof via `skewRSKEquiv F`). -/
theorem skew_cauchy_bijective (F : LocalGrowthRules) (K : Type*) [CommRing K]
    (n m : ℕ) (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam ν : MvPowerSeries (Fin m) K)) =
      cauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly m K μ rho : MvPowerSeries (Fin m) K)) := by
  classical
  rw [mul_seriesFinsum (isCoeffLocallyFinite_skewCauchy n m K lam rho).2]
  ext d
  rw [coeff_seriesFinsum, coeff_seriesFinsum,
    finsum_eq_sum_of_support_subset _ (support_skew_lhs_subset rho _ d),
    finsum_eq_sum_of_support_subset _ (support_skew_rhs_subset lam _ _ d)]
  simp_rw [coeff_rename_inl_mul_rename_inr, coeff_mul_rename_inl_mul_rename_inr,
    coeff_cauchyProduct, MvPolynomial.coeff_coe, TauCeti.coeff_skewSchurPoly,
    ← Nat.cast_mul, ← Nat.cast_sum]
  exact congrArg Nat.cast (coeff_skew_cauchy_card_bij F n m lam rho d)

/-- Explicit weight-`d` fiber bijection induced by `skewDualRSKEquiv Fstar n m lam rho`. -/
noncomputable def skewDualCauchyFiberEquiv (Fstar : LocalDualGrowthRules) (n m : ℕ)
    (lam rho : YoungDiagram) (d : Fin n ⊕ Fin m →₀ ℕ) :
    {x : Σ μ : YoungDiagram, {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ×
        TauCeti.BoundedSkewSSYT n μ lam × YoungDiagram.BoundedSkewDualSSYT m μ rho //
      (∀ i : Fin n, x.2.2.1.weight i + ∑ j : Fin m, x.2.1.1 i j = d (Sum.inl i)) ∧
        (∀ j : Fin m, x.2.2.2.weight j + ∑ i : Fin n, x.2.1.1 i j = d (Sum.inr j))} ≃
      {y : Σ ν : YoungDiagram,
          TauCeti.BoundedSkewSSYT n rho ν × YoungDiagram.BoundedSkewDualSSYT m lam ν //
        (∀ i : Fin n, y.2.1.weight i = d (Sum.inl i)) ∧
          (∀ j : Fin m, y.2.2.weight j = d (Sum.inr j))} :=
  Equiv.subtypeEquiv (skewDualRSKEquiv Fstar n m lam rho) fun ⟨_, B, S, T⟩ ↦ by
    simp only [weight_skewDualRSKEquiv_fst, weight_skewDualRSKEquiv_snd]

private lemma finite_binary_matrix (n m : ℕ) :
    Finite {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} :=
  Finite.of_injective (fun B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ↦
      fun i j ↦ (⟨B.1 i j, Nat.lt_succ_of_le (B.2 i j)⟩ : Fin 2))
    fun _ _ h ↦ Subtype.ext (funext fun i ↦ funext fun j ↦
      congrArg Fin.val (congrFun (congrFun h i) j))

/-- Exponent-`d` finite cardinality identity for Theorem 2.13 (skew dual Cauchy identity) via
`skewDualRSKEquiv Fstar n m lam rho`. -/
theorem coeff_skew_dual_cauchy_card_bij (Fstar : LocalDualGrowthRules) (n m : ℕ)
    (lam rho : YoungDiagram) (d : Fin n ⊕ Fin m →₀ ℕ) :
    (∑ ν ∈ diagramsOfCard (rho.card + ∑ i : Fin n, d (Sum.inl i)),
      Nat.card {P : TauCeti.BoundedSkewSSYT n rho ν //
          P.weight = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} *
        Nat.card {Q : YoungDiagram.BoundedSkewDualSSYT m lam ν //
          Q.weight = Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)}) =
      ∑ μ ∈ (Finset.range (lam.card + 1)).biUnion diagramsOfCard,
        ∑ p ∈ Finset.antidiagonal d,
          Nat.card {B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} //
              (∀ i : Fin n, ∑ j : Fin m, B.1 i j = p.1 (Sum.inl i)) ∧
                (∀ j : Fin m, ∑ i : Fin n, B.1 i j = p.1 (Sum.inr j))} *
            (Nat.card {S : TauCeti.BoundedSkewSSYT n μ lam //
                S.weight = Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Sum.inl i)} *
              Nat.card {T : YoungDiagram.BoundedSkewDualSSYT m μ rho //
                T.weight = Finsupp.equivFunOnFinite.symm fun j ↦ p.2 (Sum.inr j)}) := by
  have _ := finite_binary_matrix n m
  have hlhs := card_pair_weight_fiber (fun {ν} (P : TauCeti.BoundedSkewSSYT n rho ν) ↦ P.weight)
    (fun {ν} (Q : YoungDiagram.BoundedSkewDualSSYT m lam ν) ↦ Q.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩) d (rho.card + ∑ i : Fin n, d (Sum.inl i))
    fun ν P hp ↦ by
      have hle : rho.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr P.1.le)
      have hsum := P.sum_weight; simp_rw [hp] at hsum; omega
  have hrhs := card_triple_weight_fiber lam
    (M := {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1})
    (fun B i ↦ ∑ j : Fin m, B.1 i j) (fun B j ↦ ∑ i : Fin n, B.1 i j)
    (fun {μ} (S : TauCeti.BoundedSkewSSYT n μ lam) ↦ S.weight)
    (fun {μ} (T : YoungDiagram.BoundedSkewDualSSYT m μ rho) ↦ T.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩)
    (fun _ S ↦ Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr S.1.le)) d
  rw [← hlhs, ← hrhs]
  exact (Nat.card_congr (skewDualCauchyFiberEquiv Fstar n m lam rho d)).symm

/-- Theorem 2.13 (skew dual Cauchy identity, direct bijective proof via `skewDualRSKEquiv Fstar`).
-/
theorem skew_dual_cauchy_bijective (Fstar : LocalDualGrowthRules) (K : Type*) [CommRing K]
    (n m : ℕ) (lam rho : YoungDiagram) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K rho ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly m K lam.transpose ν.transpose : MvPowerSeries (Fin m) K)) =
      dualCauchyProduct K n m * seriesFinsum (fun μ : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
            (TauCeti.skewSchurPoly m K μ.transpose rho.transpose : MvPowerSeries (Fin m) K)) := by
  classical
  rw [mul_seriesFinsum (isCoeffLocallyFinite_skewDualCauchy n m K lam rho).2]
  ext d
  rw [coeff_seriesFinsum, coeff_seriesFinsum,
    finsum_eq_sum_of_support_subset _ (support_skew_lhs_subset rho _ d),
    finsum_eq_sum_of_support_subset _ (support_skew_rhs_subset lam _ _ d)]
  simp_rw [coeff_rename_inl_mul_rename_inr, coeff_mul_rename_inl_mul_rename_inr,
    coeff_dualCauchyProduct, MvPolynomial.coeff_coe, coeff_skewSchurPoly_transpose,
    TauCeti.coeff_skewSchurPoly, ← Nat.cast_mul, ← Nat.cast_sum]
  exact congrArg Nat.cast (coeff_skew_dual_cauchy_card_bij Fstar n m lam rho d)

/-! ### 4. Theorem 2.3 (Cauchy & Dual Cauchy Identities) -/

theorem isCoeffLocallyFinite_cauchy (n m : ℕ) (K : Type*) [CommRing K] :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν : MvPowerSeries (Fin m) K)) := by
  have h := (isCoeffLocallyFinite_skewCauchy n m K ⊥ ⊥).1
  simpa only [TauCeti.skewSchurPoly_bot] using h

theorem isCoeffLocallyFinite_dualCauchy (n m : ℕ) (K : Type*) [CommRing K] :
    IsCoeffLocallyFinite (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν.transpose : MvPowerSeries (Fin m) K)) := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp [YoungDiagram.mem_transpose]
  have h := (isCoeffLocallyFinite_skewDualCauchy n m K ⊥ ⊥).1
  simpa only [TauCeti.skewSchurPoly_bot, hbot] using h

theorem skew_rhs_bot_eq_one_gen {n m : ℕ} {K : Type*} [CommRing K]
    (Q : YoungDiagram → MvPowerSeries (Fin m) K) (hQ : Q ⊥ = 1) :
    seriesFinsum (fun μ : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.skewSchurPoly n K μ ⊥ : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) (Q μ)) = 1 := by
  ext d
  rw [coeff_seriesFinsum, finsum_eq_single _ (⊥ : YoungDiagram) fun μ hne ↦ by
    have hnot : ¬ μ ≤ ⊥ := fun h ↦ hne (le_bot_iff.mp h)
    rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hnot, MvPolynomial.coe_zero, map_zero, zero_mul,
      map_zero]]
  simp [TauCeti.skewSchurPoly_self, hQ]

/-- Theorem 2.3 (Cauchy identity, algebraic proof via `skew_cauchy_alg`). -/
theorem cauchy_identity_alg (K : Type*) [CommRing K] (n m : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν : MvPowerSeries (Fin m) K)) =
      cauchyProduct K n m := by
  have h := skew_cauchy_alg K n m ⊥ ⊥
  rw [skew_rhs_bot_eq_one_gen _ (by simp [TauCeti.skewSchurPoly_self]), mul_one] at h
  simpa only [← TauCeti.skewSchurPoly_bot] using h

/-- Theorem 2.3 (Cauchy identity over a field, inverse-product form). -/
theorem cauchy_identity_alg_field (K : Type*) [Field K] (n m : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν : MvPowerSeries (Fin m) K)) =
      ∏ i : Fin n, ∏ j : Fin m,
        (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j))⁻¹ := by
  rw [← cauchyProduct_eq_prod_inv]; exact cauchy_identity_alg K n m

/-- Exponent-`d` finite cardinality identity for Theorem 2.3 (Cauchy identity) via `rskEquiv F`. -/
theorem coeff_cauchy_card_bij (F : LocalGrowthRules) (n m : ℕ) (d : Fin n ⊕ Fin m →₀ ℕ) :
    (∑ ν ∈ diagramsOfCard (∑ i : Fin n, d (Sum.inl i)),
      Nat.card {P : TauCeti.BoundedSSYT n ν //
          P.weight = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} *
        Nat.card {Q : TauCeti.BoundedSSYT m ν //
          Q.weight = Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)}) =
      Nat.card {A : Fin n → Fin m → ℕ //
        (∀ i : Fin n, ∑ j : Fin m, A i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A i j = d (Sum.inr j))} := by
  have heqv : {A : Fin n → Fin m → ℕ //
        (∀ i : Fin n, ∑ j : Fin m, A i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, A i j = d (Sum.inr j))} ≃
      {y : Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT m ν //
        (∀ i : Fin n, y.2.1.weight i = d (Sum.inl i)) ∧
          (∀ j : Fin m, y.2.2.weight j = d (Sum.inr j))} :=
    Equiv.subtypeEquiv (rskEquiv F n m) fun A ↦ by
      simp only [weight_rskEquiv_fst, weight_rskEquiv_snd]
  rw [Nat.card_congr heqv]
  exact (card_pair_weight_fiber (fun {ν} (P : TauCeti.BoundedSSYT n ν) ↦ P.weight)
    (fun {ν} (Q : TauCeti.BoundedSSYT m ν) ↦ Q.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩) d (∑ i : Fin n, d (Sum.inl i))
    fun ν P hp ↦ by have hsum := P.sum_weight; simp_rw [hp] at hsum; exact hsum.symm).symm

/-- Theorem 2.3 (Cauchy identity, direct bijective proof via `skewRSKEquiv F`). -/
theorem cauchy_identity_bijective (F : LocalGrowthRules) (K : Type*) [CommRing K]
    (n m : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν : MvPowerSeries (Fin m) K)) =
      cauchyProduct K n m := by
  have h := skew_cauchy_bijective F K n m ⊥ ⊥
  rw [skew_rhs_bot_eq_one_gen _ (by simp [TauCeti.skewSchurPoly_self]), mul_one] at h
  simpa only [← TauCeti.skewSchurPoly_bot] using h

/-- Theorem 2.3 (dual Cauchy identity, algebraic proof via `skew_dual_cauchy_alg`). -/
theorem dual_cauchy_identity_alg (K : Type*) [CommRing K] (n m : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν.transpose : MvPowerSeries (Fin m) K)) =
      dualCauchyProduct K n m := by
  have h := skew_dual_cauchy_alg K n m ⊥ ⊥
  rw [skew_rhs_bot_eq_one_gen _ (by simp [TauCeti.skewSchurPoly_self]), mul_one] at h
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp [YoungDiagram.mem_transpose]
  simpa only [← TauCeti.skewSchurPoly_bot, hbot] using h

/-- Exponent-`d` finite cardinality identity for Theorem 2.3 (dual Cauchy identity) via
`dualRskEquiv Fstar`. -/
theorem coeff_dual_cauchy_card_bij (Fstar : LocalDualGrowthRules) (n m : ℕ)
    (d : Fin n ⊕ Fin m →₀ ℕ) :
    (∑ ν ∈ diagramsOfCard (∑ i : Fin n, d (Sum.inl i)),
      Nat.card {P : TauCeti.BoundedSSYT n ν //
          P.weight = Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)} *
        Nat.card {Q : YoungDiagram.BoundedDualSSYT m ν //
          Q.weight = Finsupp.equivFunOnFinite.symm fun j ↦ d (Sum.inr j)}) =
      Nat.card {B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} //
        (∀ i : Fin n, ∑ j : Fin m, B.1 i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, B.1 i j = d (Sum.inr j))} := by
  have heqv : {B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} //
        (∀ i : Fin n, ∑ j : Fin m, B.1 i j = d (Sum.inl i)) ∧
          (∀ j : Fin m, ∑ i : Fin n, B.1 i j = d (Sum.inr j))} ≃
      {y : Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × YoungDiagram.BoundedDualSSYT m ν //
        (∀ i : Fin n, y.2.1.weight i = d (Sum.inl i)) ∧
          (∀ j : Fin m, y.2.2.weight j = d (Sum.inr j))} :=
    Equiv.subtypeEquiv (dualRskEquiv Fstar n m) fun B ↦ by
      simp only [weight_dualRskEquiv_fst, weight_dualRskEquiv_snd]
  rw [Nat.card_congr heqv]
  exact (card_pair_weight_fiber (fun {ν} (P : TauCeti.BoundedSSYT n ν) ↦ P.weight)
    (fun {ν} (Q : YoungDiagram.BoundedDualSSYT m ν) ↦ Q.weight)
    (fun _ ↦ ⟨inferInstance, inferInstance⟩) d (∑ i : Fin n, d (Sum.inl i))
    fun ν P hp ↦ by have hsum := P.sum_weight; simp_rw [hp] at hsum; exact hsum.symm).symm

/-- Theorem 2.3 (dual Cauchy identity, direct bijective proof via `skewDualRSKEquiv Fstar`). -/
theorem dual_cauchy_identity_bijective (Fstar : LocalDualGrowthRules) (K : Type*) [CommRing K]
    (n m : ℕ) :
    seriesFinsum (fun ν : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (TauCeti.diagramSchurPoly m K ν.transpose : MvPowerSeries (Fin m) K)) =
      dualCauchyProduct K n m := by
  have h := skew_dual_cauchy_bijective Fstar K n m ⊥ ⊥
  rw [skew_rhs_bot_eq_one_gen _ (by simp [TauCeti.skewSchurPoly_self]), mul_one] at h
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp [YoungDiagram.mem_transpose]
  simpa only [← TauCeti.skewSchurPoly_bot, hbot] using h

end Papers.arxiv_2404_04014
