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

public import Papers.arxiv_2404_04014.GeneralOperators

/-!
# Skew Cauchy Equivalence and Generalized Littlewood Identities on Ranked Posets

Equivalence between the two-variable commutation relation `D_y U_x = f(x, y) U_x D_y` and the
generalized skew Cauchy identities (`poset_commutation_iff_skew_cauchy_one_one`,
`poset_commutation_iff_skew_cauchy`), local finiteness of the skew Cauchy and Littlewood sums
(`isCoeffLocallyFinite_skew_cauchy_sums`, `isCoeffLocallyFinite_littlewood_sums`), and the
generalized Littlewood identities under boundary projections
(`poset_littlewood_of_commutation_and_series_projection`,
`poset_littlewood_of_commutation_and_projection`,
`poset_littlewood_of_commutation_and_powerSeries_projection`) for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 4, `\label{sec:vier}`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_04014

/-! ### Equivalence of commutation and skew Cauchy identities, and generalized Littlewood -/

section CommutationAndLittlewood

variable {P K σ : Type*} [CommRing K]

private lemma moduleCoeff_renameModuleSeries_emb {τ : Type*}
    (e : τ ↪ σ) (H : MvPowerSeries τ (P →₀ K)) :
    (∀ q : τ →₀ ℕ,
      MvPowerSeries.moduleCoeff K (Finsupp.mapDomain e q) (renameModuleSeries (K := K) e H) =
        MvPowerSeries.moduleCoeff K q H) ∧
    (∀ p : σ →₀ ℕ, p ∉ Set.range (Finsupp.mapDomain e) →
      MvPowerSeries.moduleCoeff K p (renameModuleSeries (K := K) e H) = 0) := by
  classical
  refine ⟨fun q ↦ ?_, fun p hp ↦ ?_⟩
  · rw [moduleCoeff_renameModuleSeries, Finset.sum_eq_single q (fun q' hq' hne ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hq'
      exact absurd (Finsupp.mapDomain_injective e.injective hq') hne)
      (fun hn ↦ absurd (by simp) hn)]
  · rw [moduleCoeff_renameModuleSeries, Finset.sum_eq_zero]
    intro q hq; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hq
    exact absurd ⟨q, hq⟩ hp

private lemma disjoint_sum_antidiagonal {τ₁ τ₂ : Type*} [Finite τ₁] [Finite τ₂] [DecidableEq σ]
    (e₁ : τ₁ ↪ σ) (e₂ : τ₂ ↪ σ) (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    (d : σ →₀ ℕ) (A : (σ →₀ ℕ) → (σ →₀ ℕ) → K)
    (hA₁ : ∀ p₁ p₂, p₁ ∉ Set.range (Finsupp.mapDomain e₁) → A p₁ p₂ = 0)
    (hA₂ : ∀ p₁ p₂, p₂ ∉ Set.range (Finsupp.mapDomain e₂) → A p₁ p₂ = 0) :
    let q₁ : τ₁ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a ↦ d (e₁ a)
    let q₂ : τ₂ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b ↦ d (e₂ b)
    ∑ p ∈ Finset.antidiagonal d, A p.1 p.2 =
      if Finsupp.mapDomain e₁ q₁ + Finsupp.mapDomain e₂ q₂ = d then
        A (Finsupp.mapDomain e₁ q₁) (Finsupp.mapDomain e₂ q₂) else 0 := by
  classical
  intro q₁ q₂
  have huniq : ∀ r₁ r₂, Finsupp.mapDomain e₁ r₁ + Finsupp.mapDomain e₂ r₂ = d →
      r₁ = q₁ ∧ r₂ = q₂ := fun r₁ r₂ hd ↦ by
    refine ⟨?_, ?_⟩ <;> ext x
    · have ha := congrArg (fun u : σ →₀ ℕ ↦ u (e₁ x)) hd
      rw [Finsupp.add_apply, ← Finsupp.embDomain_eq_mapDomain e₁,
        ← Finsupp.embDomain_eq_mapDomain e₂, Finsupp.embDomain_apply_self,
        Finsupp.embDomain_of_notMem_range e₂ r₂ (e₁ x)
          (by rintro ⟨b, hb⟩; exact hdisj x b hb.symm), add_zero] at ha
      simpa [q₁] using ha
    · have hb := congrArg (fun u : σ →₀ ℕ ↦ u (e₂ x)) hd
      rw [Finsupp.add_apply, ← Finsupp.embDomain_eq_mapDomain e₁,
        ← Finsupp.embDomain_eq_mapDomain e₂, Finsupp.embDomain_apply_self,
        Finsupp.embDomain_of_notMem_range e₁ r₁ (e₂ x)
          (by rintro ⟨a, ha⟩; exact hdisj a x ha), zero_add] at hb
      simpa [q₂] using hb
  have hvan : ∀ p ∈ Finset.antidiagonal d,
      p ≠ (Finsupp.mapDomain e₁ q₁, Finsupp.mapDomain e₂ q₂) → A p.1 p.2 = 0 := by
    rintro ⟨p₁, p₂⟩ hp hne
    by_cases hr₁ : p₁ ∈ Set.range (Finsupp.mapDomain e₁)
    · by_cases hr₂ : p₂ ∈ Set.range (Finsupp.mapDomain e₂)
      · rcases hr₁ with ⟨r₁, rfl⟩; rcases hr₂ with ⟨r₂, rfl⟩
        rcases huniq r₁ r₂ (Finset.mem_antidiagonal.mp hp) with ⟨rfl, rfl⟩; exact absurd rfl hne
      · exact hA₂ p₁ p₂ hr₂
    · exact hA₁ p₁ p₂ hr₁
  split_ifs with hd
  · exact Finset.sum_eq_single _ hvan (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr hd) hn)
  · exact Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp ↦ hvan _ hp fun heq ↦
      by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hd (Finset.mem_antidiagonal.mp hp)

private lemma disjoint_rename_posetInner_eq_seriesFinsum {τ₁ τ₂ : Type*} [Finite τ₁] [Finite τ₂]
    (e₁ : τ₁ ↪ σ) (e₂ : τ₂ ↪ σ) (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    (H₁ : MvPowerSeries τ₁ (P →₀ K)) (G₂ : P → MvPowerSeries τ₂ (P →₀ K)) (lam : P) :
    IsCoeffLocallyFinite (fun ν : P ↦
      MvPowerSeries.rename (⇑e₁) (posetInner H₁ ν) *
        MvPowerSeries.rename (⇑e₂) (posetInner (G₂ ν) lam)) ∧
    posetInner
      (MvPowerSeries.liftSeriesLinear
        (Finsupp.linearCombination K fun ν ↦ renameModuleSeries (K := K) (⇑e₂) (G₂ ν))
        (renameModuleSeries (K := K) (⇑e₁) H₁)) lam =
      seriesFinsum (fun ν : P ↦
        MvPowerSeries.rename (⇑e₁) (posetInner H₁ ν) *
          MvPowerSeries.rename (⇑e₂) (posetInner (G₂ ν) lam)) := by
  classical
  obtain ⟨hmap₁, hzero₁⟩ := moduleCoeff_renameModuleSeries_emb e₁ H₁
  let q₁Of : (σ →₀ ℕ) → (τ₁ →₀ ℕ) := fun d ↦ Finsupp.equivFunOnFinite.symm fun a ↦ d (e₁ a)
  let q₂Of : (σ →₀ ℕ) → (τ₂ →₀ ℕ) := fun d ↦ Finsupp.equivFunOnFinite.symm fun b ↦ d (e₂ b)
  have hterm : ∀ (d : σ →₀ ℕ) (ν : P),
      MvPowerSeries.coeff d (MvPowerSeries.rename (⇑e₁) (posetInner H₁ ν) *
          MvPowerSeries.rename (⇑e₂) (posetInner (G₂ ν) lam)) =
        if Finsupp.mapDomain e₁ (q₁Of d) + Finsupp.mapDomain e₂ (q₂Of d) = d then
          MvPowerSeries.coeff (q₁Of d) (posetInner H₁ ν) *
            MvPowerSeries.coeff (q₂Of d) (posetInner (G₂ ν) lam)
        else 0 := fun d ν ↦ by
    obtain ⟨hmap₂, _⟩ := moduleCoeff_renameModuleSeries_emb e₂ (G₂ ν)
    rw [MvPowerSeries.coeff_mul, disjoint_sum_antidiagonal e₁ e₂ hdisj d
      (fun p₁ p₂ ↦ MvPowerSeries.coeff p₁ (MvPowerSeries.rename (⇑e₁) (posetInner H₁ ν)) *
        MvPowerSeries.coeff p₂ (MvPowerSeries.rename (⇑e₂) (posetInner (G₂ ν) lam)))
      (fun p₁ _ hr₁ ↦ by rw [MvPowerSeries.coeff_rename_eq_zero (⇑e₁) _ hr₁, zero_mul])
      (fun _ p₂ hr₂ ↦ by rw [MvPowerSeries.coeff_rename_eq_zero (⇑e₂) _ hr₂, mul_zero])]
    split_ifs <;> [rw [← posetInner_renameModuleSeries, coeff_posetInner, hmap₁, coeff_posetInner,
      ← posetInner_renameModuleSeries, coeff_posetInner, hmap₂, coeff_posetInner]; rfl]
  refine ⟨isCoeffLocallyFinite_iff.mpr fun d ↦
    (MvPowerSeries.moduleCoeff K (q₁Of d) H₁).support.finite_toSet.subset fun ν hν ↦ ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hterm] at hν
    split_ifs at hν
    · exact Finsupp.mem_support_iff.mpr ((coeff_posetInner (q₁Of d) H₁ ν).symm ▸
        left_ne_zero_of_mul hν)
    · exact absurd rfl hν
  · ext d
    rw [coeff_posetInner, MvPowerSeries.moduleCoeff_liftSeriesLinear, ← posetCoeffLinear_apply,
      map_sum, coeff_seriesFinsum, disjoint_sum_antidiagonal e₁ e₂ hdisj d
      (fun p₁ p₂ ↦ posetCoeffLinear lam (MvPowerSeries.moduleCoeff K p₂
        (Finsupp.linearCombination K (fun ν ↦ renameModuleSeries (K := K) (⇑e₂) (G₂ ν))
          (MvPowerSeries.moduleCoeff K p₁ (renameModuleSeries (K := K) (⇑e₁) H₁)))))
      (fun p₁ _ hr₁ ↦ by rw [hzero₁ p₁ hr₁, map_zero, map_zero, map_zero])
      (fun p₁ p₂ hr₂ ↦ by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
        exact Finset.sum_eq_zero fun ν _ ↦ by
          rw [map_smul, map_smul, (moduleCoeff_renameModuleSeries_emb e₂ (G₂ ν)).2 p₂ hr₂,
            map_zero, smul_zero])]
    simp_rw [hterm d]
    split_ifs with hd
    · have hsub : (Function.support fun ν : P ↦ MvPowerSeries.coeff (q₁Of d) (posetInner H₁ ν) *
          MvPowerSeries.coeff (q₂Of d) (posetInner (G₂ ν) lam)) ⊆
          ↑(MvPowerSeries.moduleCoeff K (q₁Of d) H₁).support := fun ν hν ↦
        Finset.mem_coe.mpr <| Finsupp.mem_support_iff.mpr <|
          (coeff_posetInner (q₁Of d) H₁ ν).symm ▸ left_ne_zero_of_mul hν
      rw [finsum_eq_sum_of_support_subset _ hsub, hmap₁, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, posetCoeffLinear_apply,
        (moduleCoeff_renameModuleSeries_emb e₂ (G₂ ν)).1, coeff_posetInner, coeff_posetInner]
    · simp

private lemma rename_inl_emb_eq {n m : ℕ} (p : MvPowerSeries (Fin n) K) :
    MvPowerSeries.rename (⇑(Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m)) p =
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) p := by congr!

private lemma rename_inr_emb_eq {n m : ℕ} (p : MvPowerSeries (Fin m) K) :
    MvPowerSeries.rename (⇑(Function.Embedding.inr : Fin m ↪ Fin n ⊕ Fin m)) p =
      MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m) p := by congr!

variable [PartialOrder P]

/-- Both skew Cauchy formal sums in `MvPowerSeries (Fin n ⊕ Fin m) K` are coefficientwise locally
finite for all `n, m : ℕ` and all `lam, rho : P`. -/
theorem isCoeffLocallyFinite_skew_cauchy_sums (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp) (n m : ℕ) (lam rho : P) :
    IsCoeffLocallyFinite (fun ν : P ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (posetSkewSeries rk ψ hψ n ν rho) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (posetDualSkewSeries rk ψPerp hψPerp m ν lam)) ∧
    IsCoeffLocallyFinite (fun μ : P ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (posetSkewSeries rk ψ hψ n lam μ) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (posetDualSkewSeries rk ψPerp hψPerp m rho μ)) := by
  have h1 := (disjoint_rename_posetInner_eq_seriesFinsum Function.Embedding.inl
    Function.Embedding.inr (fun _ _ ↦ Sum.inl_ne_inr) (posetUpChain rk ψ hψ n id (posetBasis rho))
    (fun ν ↦ posetDownChain rk ψPerp hψPerp m id (posetBasis ν)) lam).1
  have h2 := (disjoint_rename_posetInner_eq_seriesFinsum Function.Embedding.inr
    Function.Embedding.inl (fun _ _ ↦ Sum.inr_ne_inl)
    (posetDownChain rk ψPerp hψPerp m id (posetBasis rho))
    (fun μ ↦ posetUpChain rk ψ hψ n id (posetBasis μ)) lam).1
  refine ⟨isCoeffLocallyFinite_iff.mpr fun d ↦ ?_, isCoeffLocallyFinite_iff.mpr fun d ↦ ?_⟩
  · simpa only [posetSkewSeries_def, posetDualSkewSeries_def, rename_inl_emb_eq,
      rename_inr_emb_eq] using (isCoeffLocallyFinite_iff.mp h1) d
  · simpa only [mul_comm, posetSkewSeries_def, posetDualSkewSeries_def, rename_inl_emb_eq,
      rename_inr_emb_eq] using (isCoeffLocallyFinite_iff.mp h2) d

private lemma posetDownOp_posetUpOp_of_comm (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))))
    (i j : σ) (F : MvPowerSeries σ (P →₀ K)) :
    posetDownOp rk ψPerp hψPerp j (posetUpOp rk ψ hψ i F) =
      MvPowerSeries.seriesSMul (MvPowerSeries.substPair f i j)
        (posetUpOp rk ψ hψ i (posetDownOp rk ψPerp hψPerp j F)) := by
  have hop : (posetDownOp rk ψPerp hψPerp j).comp (posetUpOp rk ψ hψ i) =
      (MvPowerSeries.seriesSMul (MvPowerSeries.substPair f i j)).comp
        ((posetUpOp rk ψ hψ i).comp (posetDownOp rk ψPerp hψPerp j)) := by
    rw [posetDownOp_def, posetUpOp_def, MvPowerSeries.liftSeriesLinear_comp,
      MvPowerSeries.liftSeriesLinear_comp, seriesSMul_comp_liftSeriesLinear]
    refine liftSeriesLinear_posetBasis_ext fun rho ↦ ?_
    rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftSeriesLinear_comp,
      ← MvPowerSeries.liftSeriesLinear_comp, ← posetDownOp_def, ← posetUpOp_def]
    simpa only [LinearMap.comp_apply, renameModuleSeries_posetDownOp, renameModuleSeries_posetUpOp,
      renameModuleSeries_seriesSMul, renameModuleSeries_posetBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← MvPowerSeries.substPair_eq_rename] using
      congrArg (renameModuleSeries (K := K) ![i, j]) (LinearMap.congr_fun hcomm (posetBasis rho))
  exact LinearMap.congr_fun hop F

private lemma posetDownOp_posetUpChain_of_comm (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2)))) :
    ∀ (n : ℕ) (xs : Fin n → σ) (j : σ) (F : MvPowerSeries σ (P →₀ K)),
      posetDownOp rk ψPerp hψPerp j (posetUpChain rk ψ hψ n xs F) =
        MvPowerSeries.seriesSMul (∏ i : Fin n, MvPowerSeries.substPair f (xs i) j)
          (posetUpChain rk ψ hψ n xs (posetDownOp rk ψPerp hψPerp j F))
  | 0, _, _, _ => by simp
  | k + 1, xs, j, F => by
      rw [posetUpChain_succ, LinearMap.comp_apply,
        posetDownOp_posetUpOp_of_comm rk ψ ψPerp hψ hψPerp f hcomm,
        posetDownOp_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f hcomm k (xs ∘ Fin.castSucc) j F,
        posetUpOp_seriesSMul, ← MvPowerSeries.seriesSMul_mul, Fin.prod_univ_castSucc, mul_comm]; rfl

private lemma posetDownChain_posetUpChain_of_comm (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2)))) :
    ∀ (n m : ℕ) (xs : Fin n → σ) (ys : Fin m → σ) (F : MvPowerSeries σ (P →₀ K)),
      posetDownChain rk ψPerp hψPerp m ys (posetUpChain rk ψ hψ n xs F) =
        MvPowerSeries.seriesSMul
          (∏ i : Fin n, ∏ j : Fin m, MvPowerSeries.substPair f (xs i) (ys j))
          (posetUpChain rk ψ hψ n xs (posetDownChain rk ψPerp hψPerp m ys F))
  | _, 0, _, _, _ => by simp
  | n, k + 1, xs, ys, F => by
      rw [posetDownChain_succ, LinearMap.comp_apply,
        posetDownOp_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f hcomm n xs (ys (Fin.last k)) F,
        posetDownChain_seriesSMul, posetDownChain_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f
          hcomm n k xs (ys ∘ Fin.castSucc) _, ← MvPowerSeries.seriesSMul_mul, LinearMap.comp_apply]
      congr 2; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.prod_univ_castSucc, mul_comm]; rfl

/-- Left-hand side of the generalized skew Cauchy identity expressed as the `posetInner` pairing
`⟨D_y U_x [rho], lam⟩`. -/
theorem lhs_skew_cauchy_eq_posetInner (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp) (n m : ℕ) (lam rho : P) :
    seriesFinsum (fun ν : P ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (posetSkewSeries rk ψ hψ n ν rho) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (posetDualSkewSeries rk ψPerp hψPerp m ν lam)) =
      posetInner (posetDownChain rk ψPerp hψPerp m Sum.inr
        (posetUpChain rk ψ hψ n Sum.inl (posetBasis rho))) lam := by
  have h := (disjoint_rename_posetInner_eq_seriesFinsum Function.Embedding.inl
    Function.Embedding.inr (fun _ _ ↦ Sum.inl_ne_inr) (posetUpChain rk ψ hψ n id (posetBasis rho))
    (fun ν ↦ posetDownChain rk ψPerp hψPerp m id (posetBasis ν)) lam).2.symm
  simp only [rename_inl_emb_eq, rename_inr_emb_eq, ← posetSkewSeries_def,
    ← posetDualSkewSeries_def] at h
  rw [h, renameModuleSeries_posetUpChain, renameModuleSeries_posetBasis,
    show (fun ν : P ↦ renameModuleSeries (K := K)
      (⇑(Function.Embedding.inr : Fin m ↪ Fin n ⊕ Fin m))
        (posetDownChain rk ψPerp hψPerp m id (posetBasis ν))) =
      fun ν : P ↦ posetDownChain rk ψPerp hψPerp m Sum.inr (posetBasis ν) from funext fun ν ↦ by
        rw [renameModuleSeries_posetDownChain, renameModuleSeries_posetBasis]; rfl,
    ← posetDownChain_eq_liftSeriesLinear]; rfl

/-- Right-hand side sum of the generalized skew Cauchy identity expressed as the `posetInner`
pairing `⟨U_x D_y [rho], lam⟩`. -/
theorem rhs_skew_cauchy_eq_posetInner (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp) (n m : ℕ) (lam rho : P) :
    seriesFinsum (fun μ : P ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (posetSkewSeries rk ψ hψ n lam μ) *
        MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (posetDualSkewSeries rk ψPerp hψPerp m rho μ)) =
      posetInner (posetUpChain rk ψ hψ n Sum.inl
        (posetDownChain rk ψPerp hψPerp m Sum.inr (posetBasis rho))) lam := by
  have h := (disjoint_rename_posetInner_eq_seriesFinsum Function.Embedding.inr
    Function.Embedding.inl (fun _ _ ↦ Sum.inr_ne_inl)
    (posetDownChain rk ψPerp hψPerp m id (posetBasis rho))
    (fun μ ↦ posetUpChain rk ψ hψ n id (posetBasis μ)) lam).2.symm
  simp only [rename_inl_emb_eq, rename_inr_emb_eq, ← posetSkewSeries_def,
    ← posetDualSkewSeries_def] at h
  simp_rw [mul_comm (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) _)]
  rw [h, renameModuleSeries_posetDownChain, renameModuleSeries_posetBasis,
    show (fun μ : P ↦ renameModuleSeries (K := K)
      (⇑(Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))
        (posetUpChain rk ψ hψ n id (posetBasis μ))) =
      fun μ : P ↦ posetUpChain rk ψ hψ n Sum.inl (posetBasis μ) from funext fun μ ↦ by
        rw [renameModuleSeries_posetUpChain, renameModuleSeries_posetBasis]; rfl,
    ← posetUpChain_eq_liftSeriesLinear]; rfl

/-- Two-variable commutation `D_{x_1} U_{x_0} = f(x_0, x_1) U_{x_0} D_{x_1}` is equivalent to the
single-variable skew Cauchy identity (`n = 1, m = 1`) for all `lam, rho : P`. -/
theorem poset_commutation_iff_skew_cauchy_one_one (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) :
    ((posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2)))) ↔
      ∀ lam rho : P,
        seriesFinsum (fun ν : P ↦
          MvPowerSeries.rename (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)
              (posetSkewSeries rk ψ hψ 1 ν rho) *
            MvPowerSeries.rename (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)
              (posetDualSkewSeries rk ψPerp hψPerp 1 ν lam)) =
          (∏ i : Fin 1, ∏ j : Fin 1, MvPowerSeries.substPair f (Sum.inl i) (Sum.inr j)) *
            seriesFinsum (fun μ : P ↦
              MvPowerSeries.rename (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)
                  (posetSkewSeries rk ψ hψ 1 lam μ) *
                MvPowerSeries.rename (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)
                  (posetDualSkewSeries rk ψPerp hψPerp 1 rho μ)) := by
  refine ⟨fun hcomm lam rho ↦ by rw [lhs_skew_cauchy_eq_posetInner, rhs_skew_cauchy_eq_posetInner,
      posetDownChain_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f hcomm, posetInner_seriesSMul],
    fun hcauchy ↦ ?_⟩
  rw [posetDownOp_def, posetUpOp_def, MvPowerSeries.liftSeriesLinear_comp,
    MvPowerSeries.liftSeriesLinear_comp, seriesSMul_comp_liftSeriesLinear]
  refine liftSeriesLinear_posetBasis_ext fun rho ↦ ext_posetInner fun lam ↦ ?_
  rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftSeriesLinear_comp,
    ← MvPowerSeries.liftSeriesLinear_comp, ← posetDownOp_def, ← posetUpOp_def]
  let g : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hid := hcauchy lam rho
  rw [lhs_skew_cauchy_eq_posetInner, rhs_skew_cauchy_eq_posetInner, Finset.univ_unique,
    Finset.prod_singleton, Finset.prod_singleton] at hid
  have hren := congrArg (MvPowerSeries.rename g) hid
  rw [show (default : Fin 1) = 0 from rfl] at hren
  have hf : MvPowerSeries.rename g
      (MvPowerSeries.substPair f (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))) = f := by
    have hc : ∀ (h₁ h₂ : Fin 2 → Fin 2) [Filter.TendstoCofinite h₁] [Filter.TendstoCofinite h₂],
        h₁ = h₂ → MvPowerSeries.rename h₁ f = MvPowerSeries.rename h₂ f := by
      rintro _ _ _ _ rfl; congr!
    rw [MvPowerSeries.substPair_eq_rename, MvPowerSeries.rename_rename,
      hc _ id (by funext s; fin_cases s <;> rfl), MvPowerSeries.rename_id_apply]
  rw [map_mul, hf, ← posetInner_renameModuleSeries, ← posetInner_renameModuleSeries,
    posetDownChain_succ, posetDownChain_zero, posetUpChain_succ, posetUpChain_zero,
    LinearMap.id_comp, LinearMap.comp_id, renameModuleSeries_posetDownOp,
    renameModuleSeries_posetUpOp, renameModuleSeries_posetUpOp, renameModuleSeries_posetDownOp,
    renameModuleSeries_posetBasis] at hren
  simpa only [LinearMap.comp_apply, posetInner_seriesSMul, g, Sum.elim_inl, Sum.elim_inr] using hren

/-- Equivalence between `D_y U_x = f(x, y) U_x D_y` and the skew Cauchy identities across all
variable counts `n, m : ℕ` and all poset elements `lam, rho : P`. -/
theorem poset_commutation_iff_skew_cauchy (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) :
    ((posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2)))) ↔
      ∀ (n m : ℕ) (lam rho : P),
        seriesFinsum (fun ν : P ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (posetSkewSeries rk ψ hψ n ν rho) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
              (posetDualSkewSeries rk ψPerp hψPerp m ν lam)) =
          (∏ i : Fin n, ∏ j : Fin m, MvPowerSeries.substPair f (Sum.inl i) (Sum.inr j)) *
            seriesFinsum (fun μ : P ↦
              MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                  (posetSkewSeries rk ψ hψ n lam μ) *
                MvPowerSeries.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
                  (posetDualSkewSeries rk ψPerp hψPerp m rho μ)) :=
  ⟨fun hcomm _ _ _ _ ↦ by rw [lhs_skew_cauchy_eq_posetInner, rhs_skew_cauchy_eq_posetInner,
      posetDownChain_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f hcomm, posetInner_seriesSMul],
   fun hcauchy ↦ (poset_commutation_iff_skew_cauchy_one_one rk ψ ψPerp hψ hψPerp f).mpr
     (hcauchy 1 1)⟩

private lemma prod_upper_tri_succ {M : Type*} [CommMonoid M] (k : ℕ)
    (w : Fin (k + 1) → Fin (k + 1) → M) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2), w p.1 p.2) =
      (∏ q ∈ Finset.univ.filter (fun q : Fin k × Fin k ↦ q.1 < q.2),
        w q.1.castSucc q.2.castSucc) * ∏ i : Fin k, w i.castSucc (Fin.last k) := by
  simp only [Finset.prod_filter, Fintype.prod_prod_type]; rw [Fin.prod_univ_castSucc]
  have hlast : (∏ x : Fin (k + 1), if Fin.last k < x then w (Fin.last k) x else 1) = 1 :=
    Finset.prod_eq_one fun x _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (Fin.le_last x))
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]

private lemma seriesProjection_posetUpOp_of_proj (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (g : MvPowerSeries (Fin 1) K) (φ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin 1) K)
    (hproj : ∀ F : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.liftSeriesLinear φ (posetUpOp rk ψ hψ 0 F) =
        g * MvPowerSeries.liftSeriesLinear φ (posetDownOp rk ψPerp hψPerp 0 F))
    (Φ : (P →₀ K) →ₗ[K] MvPowerSeries σ K)
    (hΦ : ∀ i : σ, ∀ v : P →₀ K, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (φ v) = Φ v)
    (i : σ) (F : MvPowerSeries σ (P →₀ K)) :
    MvPowerSeries.liftSeriesLinear Φ (posetUpOp rk ψ hψ i F) =
      MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g *
        MvPowerSeries.liftSeriesLinear Φ (posetDownOp rk ψPerp hψPerp i F) := by
  let gi : MvPowerSeries σ K := MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g
  have hid : ∀ S : MvPowerSeries (Fin 1) K,
      renameModuleSeries (K := K) (fun _ : Fin 1 ↦ i) S = MvPowerSeries.rename (fun _ ↦ i) S :=
    fun S ↦ by simpa only [MvPowerSeries.liftLinear_id, LinearMap.id_apply] using
      liftLinear_renameModuleSeries (LinearMap.id (R := K) (M := K)) (fun _ : Fin 1 ↦ i) S
  have hren_lift : ∀ H : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (MvPowerSeries.liftSeriesLinear φ H) =
        MvPowerSeries.liftSeriesLinear Φ (renameModuleSeries (K := K) (fun _ : Fin 1 ↦ i) H) :=
    fun H ↦ (hid _).symm.trans <|
      renameModuleSeries_liftSeriesLinear (fun _ : Fin 1 ↦ i) φ Φ
        (fun v ↦ (hid (φ v)).trans (hΦ i v)) H
  rw [← MvPowerSeries.seriesSMul_eq_mul_self gi]
  have hop : (MvPowerSeries.liftSeriesLinear Φ).comp (posetUpOp rk ψ hψ i) =
      (MvPowerSeries.seriesSMul gi).comp
        ((MvPowerSeries.liftSeriesLinear Φ).comp (posetDownOp rk ψPerp hψPerp i)) := by
    rw [posetUpOp_def, posetDownOp_def, MvPowerSeries.liftSeriesLinear_comp,
      MvPowerSeries.liftSeriesLinear_comp, seriesSMul_comp_liftSeriesLinear]
    refine liftSeriesLinear_posetBasis_ext fun lam ↦ ?_
    rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftSeriesLinear_comp,
      ← MvPowerSeries.liftSeriesLinear_comp, ← posetUpOp_def, ← posetDownOp_def]
    have hren := congrArg (MvPowerSeries.rename (fun _ : Fin 1 ↦ i)) (hproj (posetBasis lam))
    rw [map_mul, hren_lift, hren_lift, renameModuleSeries_posetUpOp,
      renameModuleSeries_posetDownOp, renameModuleSeries_posetBasis,
      ← MvPowerSeries.seriesSMul_eq_mul_self] at hren
    exact hren
  exact LinearMap.congr_fun hop F

private lemma seriesProjection_posetUpChain_of_comm_and_proj (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) (g : MvPowerSeries (Fin 1) K)
    (φ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin 1) K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))))
    (hproj : ∀ F : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.liftSeriesLinear φ (posetUpOp rk ψ hψ 0 F) =
        g * MvPowerSeries.liftSeriesLinear φ (posetDownOp rk ψPerp hψPerp 0 F))
    (Φ : (P →₀ K) →ₗ[K] MvPowerSeries σ K)
    (hΦ : ∀ i : σ, ∀ v : P →₀ K, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (φ v) = Φ v) :
    ∀ (n : ℕ) (xs : Fin n → σ) (F : MvPowerSeries σ (P →₀ K)),
      MvPowerSeries.liftSeriesLinear Φ (posetUpChain rk ψ hψ n xs F) =
        (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ xs i) g) *
          (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            MvPowerSeries.substPair f (xs p.1) (xs p.2)) *
          MvPowerSeries.liftSeriesLinear Φ (posetDownChain rk ψPerp hψPerp n xs F)
  | 0, _, _ => by simp
  | k + 1, xs, F => by
      rw [posetUpChain_succ, LinearMap.comp_apply,
        seriesProjection_posetUpOp_of_proj rk ψ ψPerp hψ hψPerp g φ hproj Φ hΦ,
        posetDownOp_posetUpChain_of_comm rk ψ ψPerp hψ hψPerp f hcomm,
        MvPowerSeries.liftSeriesLinear_seriesSMul, MvPowerSeries.seriesSMul_eq_mul_self,
        seriesProjection_posetUpChain_of_comm_and_proj rk ψ ψPerp hψ hψPerp f g φ hcomm hproj
          Φ hΦ k (xs ∘ Fin.castSucc) (posetDownOp rk ψPerp hψPerp (xs (Fin.last k)) F),
        posetDownChain_succ, LinearMap.comp_apply, Fin.prod_univ_castSucc,
        prod_upper_tri_succ k (fun a b ↦ MvPowerSeries.substPair f (xs a) (xs b))]
      simp only [Function.comp_apply]; ring

/-- Generalized Littlewood identity for a `K⟦x⟧`-linear projection `liftSeriesLinear φ` whose
values on `(P →₀ K)` extend consistently to `Fin n` via `Φ`. -/
theorem poset_littlewood_of_commutation_and_series_projection (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) (g : MvPowerSeries (Fin 1) K)
    (φ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin 1) K)
    (n : ℕ) (Φ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin n) K)
    (hΦ : ∀ i : Fin n, ∀ v : P →₀ K, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (φ v) = Φ v)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))))
    (hproj : ∀ F : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.liftSeriesLinear φ (posetUpOp rk ψ hψ 0 F) =
        g * MvPowerSeries.liftSeriesLinear φ (posetDownOp rk ψPerp hψPerp 0 F))
    (lam : P) :
    seriesFinsum (fun ν : P ↦ Φ (Finsupp.single ν 1) * posetSkewSeries rk ψ hψ n ν lam) =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          MvPowerSeries.substPair f p.1 p.2) *
        seriesFinsum (fun μ : P ↦
          Φ (Finsupp.single μ 1) * posetDualSkewSeries rk ψPerp hψPerp n lam μ) := by
  have h := seriesProjection_posetUpChain_of_comm_and_proj rk ψ ψPerp hψ hψPerp f g φ hcomm hproj
    Φ hΦ n id (posetBasis lam)
  rw [liftSeriesLinear_eq_seriesFinsum, liftSeriesLinear_eq_seriesFinsum] at h
  simpa only [posetSkewSeries_def, posetDualSkewSeries_def, id_eq] using h

/-- Both formal sums in the generalized Littlewood identity are coefficientwise locally finite. -/
theorem isCoeffLocallyFinite_littlewood_sums (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (φ : (P →₀ K) →ₗ[K] K) (n : ℕ) (lam : P) :
    IsCoeffLocallyFinite (fun ν : P ↦ φ (Finsupp.single ν 1) • posetSkewSeries rk ψ hψ n ν lam) ∧
    IsCoeffLocallyFinite
      (fun μ : P ↦ φ (Finsupp.single μ 1) • posetDualSkewSeries rk ψPerp hψPerp n lam μ) :=
  ⟨by simpa only [posetSkewSeries_def] using
      isCoeffLocallyFinite_smul_posetInner φ (posetUpChain rk ψ hψ n id (posetBasis lam)),
   by simpa only [posetDualSkewSeries_def] using
      isCoeffLocallyFinite_smul_posetInner φ (posetDownChain rk ψPerp hψPerp n id (posetBasis lam))⟩

/-- Generalized Littlewood identity from `D_y U_x = f(x, y) U_x D_y` and
`φ ∘ U_x = g(x) · (φ ∘ D_x)` for `φ : (P →₀ K) →ₗ[K] K`. -/
theorem poset_littlewood_of_commutation_and_projection (rk : P → ℕ) (ψ ψPerp : P → P → K)
    (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) (g : MvPowerSeries (Fin 1) K) (φ : (P →₀ K) →ₗ[K] K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))))
    (hproj : ∀ F : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.liftLinear φ (posetUpOp rk ψ hψ 0 F) =
        g * MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 F))
    (n : ℕ) (lam : P) :
    seriesFinsum (fun ν : P ↦ φ (Finsupp.single ν 1) • posetSkewSeries rk ψ hψ n ν lam) =
      (∏ i : Fin n, MvPowerSeries.rename (fun _ : Fin 1 ↦ i) g) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          MvPowerSeries.substPair f p.1 p.2) *
        seriesFinsum (fun μ : P ↦
          φ (Finsupp.single μ 1) • posetDualSkewSeries rk ψPerp hψPerp n lam μ) := by
  let φ₁ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin 1) K := (MvPowerSeries.toMvPowerSeriesConst K).comp φ
  let Φ : (P →₀ K) →ₗ[K] MvPowerSeries (Fin n) K := (MvPowerSeries.toMvPowerSeriesConst K).comp φ
  have h := poset_littlewood_of_commutation_and_series_projection rk ψ ψPerp hψ hψPerp f g φ₁ n Φ
    (fun i v ↦ by simp [φ₁, Φ, MvPowerSeries.toMvPowerSeriesConst_def,
      MvPowerSeries.moduleSingle_eq_monomial, MvPowerSeries.monomial_zero_eq_C_apply])
    hcomm (fun F ↦ by simpa only [φ₁, MvPowerSeries.liftSeriesLinear_eq_liftLinear] using hproj F)
    lam
  have hsmul : ∀ (a : K) (S : MvPowerSeries (Fin n) K),
      MvPowerSeries.toMvPowerSeriesConst K a * S = a • S := fun a S ↦ by
    rw [MvPowerSeries.toMvPowerSeriesConst_def, MvPowerSeries.moduleSingle_eq_monomial,
      MvPowerSeries.monomial_zero_eq_C_apply, ← MvPowerSeries.seriesSMul_eq_mul_self,
      MvPowerSeries.seriesSMul_C]
  simpa only [Φ, LinearMap.comp_apply, hsmul] using h

/-- Specialization of `poset_littlewood_of_commutation_and_projection` to `g : PowerSeries K`. -/
theorem poset_littlewood_of_commutation_and_powerSeries_projection (rk : P → ℕ)
    (ψ ψPerp : P → P → K) (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp)
    (f : MvPowerSeries (Fin 2) K) (g : PowerSeries K) (φ : (P →₀ K) →ₗ[K] K)
    (hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))))
    (hproj : ∀ F : MvPowerSeries (Fin 1) (P →₀ K),
      MvPowerSeries.liftLinear φ (posetUpOp rk ψ hψ 0 F) =
        g.toMvPowerSeries 0 * MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 F))
    (n : ℕ) (lam : P) :
    seriesFinsum (fun ν : P ↦ φ (Finsupp.single ν 1) • posetSkewSeries rk ψ hψ n ν lam) =
      (∏ i : Fin n, g.toMvPowerSeries i) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          MvPowerSeries.substPair f p.1 p.2) *
        seriesFinsum (fun μ : P ↦
          φ (Finsupp.single μ 1) • posetDualSkewSeries rk ψPerp hψPerp n lam μ) := by
  simpa only [MvPowerSeries.rename_toMvPowerSeries (fun _ : Fin 1 ↦ (_ : Fin n)) (0 : Fin 1) g]
    using poset_littlewood_of_commutation_and_projection rk ψ ψPerp hψ hψPerp f
      (g.toMvPowerSeries 0) φ hcomm hproj n lam

end CommutationAndLittlewood

end Papers.arxiv_2404_04014
