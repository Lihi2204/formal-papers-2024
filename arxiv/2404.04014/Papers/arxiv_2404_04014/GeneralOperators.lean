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

public import Papers.arxiv_2404_04014.GeneralPoset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Ranked-Poset Up/Down Operators, Iterated Chains, and Skew Polynomials

Up and down operators (`posetUpOp`, `posetDownOp`), iterated chains (`posetUpChain`,
`posetDownChain`), skew series/polynomials (`posetSkewSeries`, `posetDualSkewSeries`,
`posetSkewPoly`, `posetDualSkewPoly`), degree bounds (`le_and_degree_of_coeff_posetUpChain_ne_zero`,
`le_and_degree_of_coeff_posetDownChain_ne_zero`), and symmetry (`rename_posetSkewSeries_perm`,
`posetSkewPoly_isSymmetric`, `rename_posetDualSkewSeries_perm`, `posetDualSkewPoly_isSymmetric`)
for Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*,
`arXiv:2404.04014v1` (`Littlewood_revisited.tex`, Section 4,
`\label{sec:vier}`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_04014

/-! ### Up and down operators, iterated chains, and generalized skew polynomials -/

section OperatorsAndSkewSeries

variable {P K σ τ : Type*} [PartialOrder P] [CommRing K]

/-- Finite formal sum `∑_{rk ν - rk lam = k} ψ(ν, lam) • [ν]`. -/
noncomputable def posetUpStep (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (lam : P) (k : ℕ) : P →₀ K :=
  Finsupp.onFinset ((isRankedWeight_iff.mp hψ).2 lam k).toFinset
    (fun ν ↦ if rk ν - rk lam = k then ψ ν lam else 0)
    fun ν hν ↦ ((isRankedWeight_iff.mp hψ).2 lam k).mem_toFinset.mpr <| by
      split_ifs at hν with hk; exacts [⟨hν, hk⟩, absurd rfl hν]
@[simp, grind =] theorem posetUpStep_apply (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (lam : P) (k : ℕ) (ν : P) :
    posetUpStep rk ψ hψ lam k ν = if rk ν - rk lam = k then ψ ν lam else 0 := by rfl

/-- Finite formal sum `∑_{rk lam - rk μ = k} ψPerp(lam, μ) • [μ]`. -/
noncomputable def posetDownStep (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (lam : P) (k : ℕ) : P →₀ K :=
  Finsupp.onFinset ((isDualRankedWeight_iff.mp hψPerp).2 lam k).toFinset
    (fun μ ↦ if rk lam - rk μ = k then ψPerp lam μ else 0)
    fun μ hμ ↦ ((isDualRankedWeight_iff.mp hψPerp).2 lam k).mem_toFinset.mpr <| by
      split_ifs at hμ with hk; exacts [⟨hμ, hk⟩, absurd rfl hμ]
@[simp, grind =] theorem posetDownStep_apply (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (lam : P) (k : ℕ) (μ : P) :
    posetDownStep rk ψPerp hψPerp lam k μ =
      if rk lam - rk μ = k then ψPerp lam μ else 0 := by rfl

/-- Action of the up operator in coordinate `i : σ` on a basis element `lam : P`. -/
noncomputable def posetUpOnBasis (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (i : σ) (lam : P) : MvPowerSeries σ (P →₀ K) :=
  fun e ↦ @ite _ (e = Finsupp.single i (e i)) (Classical.propDecidable _)
    (posetUpStep rk ψ hψ lam (e i)) 0
theorem posetUpOnBasis_def [DecidableEq σ] (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (i : σ) (lam : P) : posetUpOnBasis rk ψ hψ i lam =
      ((fun e ↦ if e = Finsupp.single i (e i) then posetUpStep rk ψ hψ lam (e i) else 0) :
        MvPowerSeries σ (P →₀ K)) :=
  funext fun e ↦ congrArg (fun d ↦ @ite _ (e = Finsupp.single i (e i)) d _ 0)
    (Subsingleton.elim _ _)
@[simp, grind =] theorem moduleCoeff_posetUpOnBasis [DecidableEq σ] (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (i : σ) (lam : P) (e : σ →₀ ℕ) :
    MvPowerSeries.moduleCoeff K e (posetUpOnBasis rk ψ hψ i lam) =
      if e = Finsupp.single i (e i) then posetUpStep rk ψ hψ lam (e i) else 0 :=
  congrArg (MvPowerSeries.moduleCoeff K e) (posetUpOnBasis_def rk ψ hψ i lam)

/-- Action of the down operator in coordinate `j : σ` on a basis element `lam : P`. -/
noncomputable def posetDownOnBasis (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) (lam : P) : MvPowerSeries σ (P →₀ K) :=
  fun e ↦ @ite _ (e = Finsupp.single j (e j)) (Classical.propDecidable _)
    (posetDownStep rk ψPerp hψPerp lam (e j)) 0
theorem posetDownOnBasis_def [DecidableEq σ] (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) (lam : P) :
    posetDownOnBasis rk ψPerp hψPerp j lam = ((fun e ↦ if e = Finsupp.single j (e j)
      then posetDownStep rk ψPerp hψPerp lam (e j) else 0) : MvPowerSeries σ (P →₀ K)) :=
  funext fun e ↦ congrArg (fun d ↦ @ite _ (e = Finsupp.single j (e j)) d _ 0)
    (Subsingleton.elim _ _)
@[simp, grind =] theorem moduleCoeff_posetDownOnBasis [DecidableEq σ] (rk : P → ℕ)
    (ψPerp : P → P → K) (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) (lam : P) (e : σ →₀ ℕ) :
    MvPowerSeries.moduleCoeff K e (posetDownOnBasis rk ψPerp hψPerp j lam) =
      if e = Finsupp.single j (e j) then posetDownStep rk ψPerp hψPerp lam (e j) else 0 :=
  congrArg (MvPowerSeries.moduleCoeff K e) (posetDownOnBasis_def rk ψPerp hψPerp j lam)

/-- The `K⟦X_σ⟧`-linear up operator `U_{x_i}` on `MvPowerSeries σ (P →₀ K)`. -/
noncomputable def posetUpOp (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (i : σ) : MvPowerSeries σ (P →₀ K) →ₗ[K] MvPowerSeries σ (P →₀ K) :=
  MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K (posetUpOnBasis rk ψ hψ i))
theorem posetUpOp_def (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ) (i : σ) :
    posetUpOp rk ψ hψ i =
      MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K (posetUpOnBasis rk ψ hψ i)) :=
  by rfl

/-- The `K⟦X_σ⟧`-linear down operator `D_{y_j}` on `MvPowerSeries σ (P →₀ K)`. -/
noncomputable def posetDownOp (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) :
    MvPowerSeries σ (P →₀ K) →ₗ[K] MvPowerSeries σ (P →₀ K) :=
  MvPowerSeries.liftSeriesLinear
    (Finsupp.linearCombination K (posetDownOnBasis rk ψPerp hψPerp j))
theorem posetDownOp_def (rk : P → ℕ) (ψPerp : P → P → K) (hψPerp : IsDualRankedWeight rk ψPerp)
    (j : σ) : posetDownOp rk ψPerp hψPerp j =
      MvPowerSeries.liftSeriesLinear
        (Finsupp.linearCombination K (posetDownOnBasis rk ψPerp hψPerp j)) := by rfl
@[simp, grind =] theorem posetUpOp_posetBasis (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (i : σ) (lam : P) :
    posetUpOp rk ψ hψ i (posetBasis lam) = posetUpOnBasis rk ψ hψ i lam := by
  rw [posetUpOp_def, posetBasis_def, MvPowerSeries.liftSeriesLinear_moduleSingle_zero,
    Finsupp.linearCombination_single, one_smul]
@[simp, grind =] theorem posetDownOp_posetBasis (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) (lam : P) :
    posetDownOp rk ψPerp hψPerp j (posetBasis lam) = posetDownOnBasis rk ψPerp hψPerp j lam := by
  rw [posetDownOp_def, posetBasis_def, MvPowerSeries.liftSeriesLinear_moduleSingle_zero,
    Finsupp.linearCombination_single, one_smul]
@[simp, grind =] theorem posetUpOp_seriesSMul (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (i : σ) (a : MvPowerSeries σ K) (F : MvPowerSeries σ (P →₀ K)) :
    posetUpOp rk ψ hψ i (MvPowerSeries.seriesSMul a F) =
      MvPowerSeries.seriesSMul a (posetUpOp rk ψ hψ i F) :=
  MvPowerSeries.liftSeriesLinear_seriesSMul _ a F
@[simp, grind =] theorem posetDownOp_seriesSMul (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (j : σ) (a : MvPowerSeries σ K)
    (F : MvPowerSeries σ (P →₀ K)) :
    posetDownOp rk ψPerp hψPerp j (MvPowerSeries.seriesSMul a F) =
      MvPowerSeries.seriesSMul a (posetDownOp rk ψPerp hψPerp j F) :=
  MvPowerSeries.liftSeriesLinear_seriesSMul _ a F
theorem coeff_liftLinear_posetUpOp_posetBasis (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (φ : (P →₀ K) →ₗ[K] K) (lam : P) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.liftLinear φ (posetUpOp rk ψ hψ 0 (posetBasis lam))) =
      φ (posetUpStep rk ψ hψ lam (e 0)) := by
  have he : e = Finsupp.single 0 (e 0) := Finsupp.ext fun s ↦ by fin_cases s; simp
  rw [← MvPowerSeries.moduleCoeff_eq_coeff (R := K), MvPowerSeries.moduleCoeff_liftLinear,
    posetUpOp_posetBasis, moduleCoeff_posetUpOnBasis, ite_eq_left_iff.mpr fun h ↦ absurd he h]
theorem coeff_liftLinear_posetDownOp_posetBasis (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (φ : (P →₀ K) →ₗ[K] K) (lam : P) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e
        (MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 (posetBasis lam))) =
      φ (posetDownStep rk ψPerp hψPerp lam (e 0)) := by
  have he : e = Finsupp.single 0 (e 0) := Finsupp.ext fun s ↦ by fin_cases s; simp
  rw [← MvPowerSeries.moduleCoeff_eq_coeff (R := K), MvPowerSeries.moduleCoeff_liftLinear,
    posetDownOp_posetBasis, moduleCoeff_posetDownOnBasis, ite_eq_left_iff.mpr fun h ↦ absurd he h]

omit [PartialOrder P] in
/-- Coefficient extraction for composing two single-coordinate operators in `a ≠ b : Fin 2`. -/
theorem coeff_two_single_step {a b : Fin 2} (hab : a ≠ b)
    (F : MvPowerSeries (Fin 2) (P →₀ K)) (G : P → MvPowerSeries (Fin 2) (P →₀ K))
    (u : ℕ → P →₀ K) (v : P → ℕ → P →₀ K)
    (hF : ∀ d,
      MvPowerSeries.moduleCoeff K d F = if d = Finsupp.single a (d a) then u (d a) else 0)
    (hG : ∀ ν d,
      MvPowerSeries.moduleCoeff K d (G ν) = if d = Finsupp.single b (d b) then v ν (d b) else 0)
    (lam : P) (e : Fin 2 →₀ ℕ) : MvPowerSeries.coeff e
        (posetInner (MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K G) F) lam) =
      (Finsupp.linearCombination K (fun ν ↦ v ν (e b)) (u (e a))) lam := by
  have he : Finsupp.single a (e a) + Finsupp.single b (e b) = e := Finsupp.ext fun s ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases s <;> simp at hab ⊢
  rw [coeff_posetInner, MvPowerSeries.moduleCoeff_liftSeriesLinear,
    Finset.sum_eq_single (Finsupp.single a (e a), Finsupp.single b (e b))]
  · have h1 : MvPowerSeries.moduleCoeff K (Finsupp.single a (e a)) F = u (e a) := by simp [hF]
    have h2 : ∀ ν, MvPowerSeries.moduleCoeff K (Finsupp.single b (e b)) (G ν) = v ν (e b) :=
      fun ν ↦ by simp [hG]
    simp only [h1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h2]
  · rintro ⟨p₁, p₂⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp; change p₁ + p₂ = e at hp; rw [hF p₁]
    split_ifs with hp₁
    · rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_; rw [map_smul, hG ν p₂]
      split_ifs with hp₂
      · exfalso; apply hne
        have ha : p₁ a = e a := by
          have h := congrArg (· a) hp
          rw [Finsupp.add_apply, hp₂] at h; simpa [hab.symm] using h
        have hb : p₂ b = e b := by
          have h := congrArg (· b) hp
          rw [Finsupp.add_apply, hp₁] at h; simpa [hab] using h
        exact Prod.ext (hp₁.trans (congrArg _ ha)) (hp₂.trans (congrArg _ hb))
      · simp
    · simp
  · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr he) hnot

omit [PartialOrder P] in
private lemma renameModuleSeries_single_coord (u : ℕ → P →₀ K)
    (g : τ → σ) [Filter.TendstoCofinite g] (a : τ)
    (Fτ : MvPowerSeries τ (P →₀ K)) (Fσ : MvPowerSeries σ (P →₀ K))
    (hτ : ∀ [DecidableEq τ] (e : τ →₀ ℕ), MvPowerSeries.moduleCoeff K e Fτ =
      if e = Finsupp.single a (e a) then u (e a) else 0)
    (hσ : ∀ [DecidableEq σ] (e : σ →₀ ℕ), MvPowerSeries.moduleCoeff K e Fσ =
      if e = Finsupp.single (g a) (e (g a)) then u (e (g a)) else 0) :
    renameModuleSeries (K := K) g Fτ = Fσ := by
  classical
  refine MvPowerSeries.ext_moduleCoeff K fun d ↦ ?_; rw [moduleCoeff_renameModuleSeries, hσ]
  let S : Finset (τ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain g) d).toFinset
  have hm : ∀ e ∈ S, Finsupp.mapDomain g e = d := fun e he ↦ by
    simpa only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] using he
  split_ifs with hd
  · rw [Finset.sum_eq_single (Finsupp.single a (d (g a))) (fun e he hne ↦ by
      rw [hτ]; split_ifs with he'
      · exfalso; apply hne; have h1 := hm e he; rw [he', Finsupp.mapDomain_single] at h1
        rw [he', show e a = d (g a) from by simpa using congrArg (· (g a)) h1]
      · rfl) fun hnot ↦ absurd (by simp [Finsupp.mapDomain_single, hd.symm]) hnot]; simp [hτ]
  · refine Finset.sum_eq_zero fun e he ↦ ?_; rw [hτ]; split_ifs with he'
    · exfalso; apply hd; have h1 := hm e he; rw [he', Finsupp.mapDomain_single] at h1
      rw [← h1, Finsupp.single_eq_same]
    · rfl

omit [PartialOrder P] in
private lemma renameModuleSeries_single_lift (Bτ : P → MvPowerSeries τ (P →₀ K))
    (Bσ : P → MvPowerSeries σ (P →₀ K)) (step : P → ℕ → P →₀ K)
    (g : τ → σ) [Filter.TendstoCofinite g] (a : τ)
    (hτ : ∀ [DecidableEq τ] lam e, MvPowerSeries.moduleCoeff K e (Bτ lam) =
      if e = Finsupp.single a (e a) then step lam (e a) else 0)
    (hσ : ∀ [DecidableEq σ] lam e, MvPowerSeries.moduleCoeff K e (Bσ lam) =
      if e = Finsupp.single (g a) (e (g a)) then step lam (e (g a)) else 0)
    (F : MvPowerSeries τ (P →₀ K)) : renameModuleSeries (K := K) g
      (MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K Bτ) F) =
      MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K Bσ)
        (renameModuleSeries (K := K) g F) := by
  refine renameModuleSeries_liftSeriesLinear g _ _ (fun v ↦ ?_) F
  refine Finsupp.induction_linear v (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) fun lam c ↦ ?_
  simp only [Finsupp.linearCombination_single, map_smul]; congr 1
  exact renameModuleSeries_single_coord (step lam) g a _ _ (fun _ ↦ hτ lam _) (fun _ ↦ hσ lam _)

/-- `renameModuleSeries g` intertwines `posetUpOp` in variable `a` with variable `g a`. -/
theorem renameModuleSeries_posetUpOp (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (g : τ → σ) [Filter.TendstoCofinite g] (a : τ) (F : MvPowerSeries τ (P →₀ K)) :
    renameModuleSeries (K := K) g (posetUpOp rk ψ hψ a F) =
      posetUpOp rk ψ hψ (g a) (renameModuleSeries (K := K) g F) := by
  rw [posetUpOp_def, posetUpOp_def]
  exact renameModuleSeries_single_lift _ _ (posetUpStep rk ψ hψ) g a
    (fun lam _ ↦ moduleCoeff_posetUpOnBasis rk ψ hψ a lam _)
    (fun lam _ ↦ moduleCoeff_posetUpOnBasis rk ψ hψ (g a) lam _) F

/-- `renameModuleSeries g` intertwines `posetDownOp` in variable `a` with variable `g a`. -/
theorem renameModuleSeries_posetDownOp (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (g : τ → σ) [Filter.TendstoCofinite g] (a : τ)
    (F : MvPowerSeries τ (P →₀ K)) :
    renameModuleSeries (K := K) g (posetDownOp rk ψPerp hψPerp a F) =
      posetDownOp rk ψPerp hψPerp (g a) (renameModuleSeries (K := K) g F) := by
  rw [posetDownOp_def, posetDownOp_def]
  exact renameModuleSeries_single_lift _ _ (posetDownStep rk ψPerp hψPerp) g a
    (fun lam _ ↦ moduleCoeff_posetDownOnBasis rk ψPerp hψPerp a lam _)
    (fun lam _ ↦ moduleCoeff_posetDownOnBasis rk ψPerp hψPerp (g a) lam _) F

/-- Iterated up operator `U_{xs(n-1)} ∘ ⋯ ∘ U_{xs(0)}` along `xs : Fin n → σ`. -/
noncomputable def posetUpChain (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ) :
    (n : ℕ) → (Fin n → σ) → (MvPowerSeries σ (P →₀ K) →ₗ[K] MvPowerSeries σ (P →₀ K))
  | 0, _ => LinearMap.id
  | m + 1, xs =>
      (posetUpOp rk ψ hψ (xs (Fin.last m))).comp (posetUpChain rk ψ hψ m (xs ∘ Fin.castSucc))
@[simp, grind =] theorem posetUpChain_zero (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (xs : Fin 0 → σ) : posetUpChain rk ψ hψ 0 xs = LinearMap.id := by rfl
@[simp, grind =] theorem posetUpChain_succ (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (m : ℕ) (xs : Fin (m + 1) → σ) : posetUpChain rk ψ hψ (m + 1) xs =
      (posetUpOp rk ψ hψ (xs (Fin.last m))).comp
        (posetUpChain rk ψ hψ m (xs ∘ Fin.castSucc)) := by rfl

/-- Iterated down operator `D_{ys(0)} ∘ ⋯ ∘ D_{ys(m-1)}` along `ys : Fin m → σ`. -/
noncomputable def posetDownChain (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) :
    (m : ℕ) → (Fin m → σ) → (MvPowerSeries σ (P →₀ K) →ₗ[K] MvPowerSeries σ (P →₀ K))
  | 0, _ => LinearMap.id
  | k + 1, ys =>
      (posetDownChain rk ψPerp hψPerp k (ys ∘ Fin.castSucc)).comp
        (posetDownOp rk ψPerp hψPerp (ys (Fin.last k)))
@[simp, grind =] theorem posetDownChain_zero (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (ys : Fin 0 → σ) :
    posetDownChain rk ψPerp hψPerp 0 ys = LinearMap.id := by rfl
@[simp, grind =] theorem posetDownChain_succ (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (k : ℕ) (ys : Fin (k + 1) → σ) :
    posetDownChain rk ψPerp hψPerp (k + 1) ys =
      (posetDownChain rk ψPerp hψPerp k (ys ∘ Fin.castSucc)).comp
        (posetDownOp rk ψPerp hψPerp (ys (Fin.last k))) := by rfl
theorem posetDownChain_succ_left (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) : ∀ (k : ℕ) (ys : Fin (k + 1) → σ),
      posetDownChain rk ψPerp hψPerp (k + 1) ys =
        (posetDownOp rk ψPerp hψPerp (ys 0)).comp
          (posetDownChain rk ψPerp hψPerp k (ys ∘ Fin.succ))
  | 0, _ => by simp
  | k + 1, ys => by
      rw [posetDownChain_succ, posetDownChain_succ_left rk ψPerp hψPerp k (ys ∘ Fin.castSucc),
        posetDownChain_succ]; rfl

@[simp, grind =] theorem posetUpChain_seriesSMul (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) :
    ∀ (n : ℕ) (xs : Fin n → σ) (a : MvPowerSeries σ K) (F : MvPowerSeries σ (P →₀ K)),
      posetUpChain rk ψ hψ n xs (MvPowerSeries.seriesSMul a F) =
        MvPowerSeries.seriesSMul a (posetUpChain rk ψ hψ n xs F)
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => by simp [posetUpChain_succ, posetUpChain_seriesSMul rk ψ hψ m]
@[simp, grind =] theorem posetDownChain_seriesSMul (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) :
    ∀ (m : ℕ) (ys : Fin m → σ) (a : MvPowerSeries σ K) (F : MvPowerSeries σ (P →₀ K)),
      posetDownChain rk ψPerp hψPerp m ys (MvPowerSeries.seriesSMul a F) =
        MvPowerSeries.seriesSMul a (posetDownChain rk ψPerp hψPerp m ys F)
  | 0, _, _, _ => rfl
  | k + 1, _, _, _ => by simp [posetDownChain_succ, posetDownChain_seriesSMul rk ψPerp hψPerp k]

/-- `renameModuleSeries g` intertwines `posetUpChain` along `xs` with `g ∘ xs`. -/
theorem renameModuleSeries_posetUpChain (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (g : τ → σ) [Filter.TendstoCofinite g] :
    ∀ (n : ℕ) (xs : Fin n → τ) (F : MvPowerSeries τ (P →₀ K)),
      renameModuleSeries (K := K) g (posetUpChain rk ψ hψ n xs F) =
        posetUpChain rk ψ hψ n (g ∘ xs) (renameModuleSeries (K := K) g F)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
      simp only [posetUpChain_succ, LinearMap.comp_apply, Function.comp_apply,
        renameModuleSeries_posetUpOp, renameModuleSeries_posetUpChain rk ψ hψ g m]; rfl

/-- `renameModuleSeries g` intertwines `posetDownChain` along `ys` with `g ∘ ys`. -/
theorem renameModuleSeries_posetDownChain (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (g : τ → σ) [Filter.TendstoCofinite g] :
    ∀ (m : ℕ) (ys : Fin m → τ) (F : MvPowerSeries τ (P →₀ K)),
      renameModuleSeries (K := K) g (posetDownChain rk ψPerp hψPerp m ys F) =
        posetDownChain rk ψPerp hψPerp m (g ∘ ys) (renameModuleSeries (K := K) g F)
  | 0, _, _ => rfl
  | k + 1, _, _ => by
      simp only [posetDownChain_succ, LinearMap.comp_apply, Function.comp_apply,
        renameModuleSeries_posetDownChain rk ψPerp hψPerp g k, renameModuleSeries_posetDownOp]
      rfl

/-- `posetUpChain` equals the `seriesSMul`-linear extension of its values on `posetBasis`. -/
theorem posetUpChain_eq_liftSeriesLinear (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) : ∀ (n : ℕ) (xs : Fin n → σ), posetUpChain rk ψ hψ n xs =
      MvPowerSeries.liftSeriesLinear
        (Finsupp.linearCombination K fun ν ↦ posetUpChain rk ψ hψ n xs (posetBasis ν))
  | 0, _ => by
      rw [posetUpChain_zero, ← MvPowerSeries.liftSeriesLinear_moduleSingle_zero_eq_id]
      exact liftSeriesLinear_posetBasis_ext fun _ ↦ by
        simp [posetBasis_def, Finsupp.linearCombination_single]
  | m + 1, xs => by
      rw [posetUpChain_succ, posetUpChain_eq_liftSeriesLinear rk ψ hψ m, posetUpOp_def,
        MvPowerSeries.liftSeriesLinear_comp]
      exact liftSeriesLinear_posetBasis_ext fun _ ↦ by
        simp [posetBasis_def, Finsupp.linearCombination_single]

/-- `posetDownChain` equals the `seriesSMul`-linear extension of its values on `posetBasis`. -/
theorem posetDownChain_eq_liftSeriesLinear (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) :
    ∀ (m : ℕ) (ys : Fin m → σ), posetDownChain rk ψPerp hψPerp m ys =
      MvPowerSeries.liftSeriesLinear
        (Finsupp.linearCombination K fun ν ↦ posetDownChain rk ψPerp hψPerp m ys (posetBasis ν))
  | 0, _ => by
      rw [posetDownChain_zero, ← MvPowerSeries.liftSeriesLinear_moduleSingle_zero_eq_id]
      exact liftSeriesLinear_posetBasis_ext fun _ ↦ by
        simp [posetBasis_def, Finsupp.linearCombination_single]
  | k + 1, ys => by
      rw [posetDownChain_succ, posetDownChain_eq_liftSeriesLinear rk ψPerp hψPerp k,
        posetDownOp_def, MvPowerSeries.liftSeriesLinear_comp]
      exact liftSeriesLinear_posetBasis_ext fun _ ↦ by
        simp [posetBasis_def, Finsupp.linearCombination_single]

/-- Generalized skew series `s_{lam/μ}(x) := ⟨U_{x_n} ⋯ U_{x_1} μ, lam⟩`. -/
noncomputable def posetSkewSeries (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (n : ℕ) (lam μ : P) : MvPowerSeries (Fin n) K :=
  posetInner (posetUpChain rk ψ hψ n id (posetBasis μ)) lam
theorem posetSkewSeries_def (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (n : ℕ) (lam μ : P) : posetSkewSeries rk ψ hψ n lam μ =
      posetInner (posetUpChain rk ψ hψ n id (posetBasis μ)) lam := by rfl

/-- Generalized dual skew series `s^⊥_{lam/μ}(y) := ⟨D_{y_1} ⋯ D_{y_m} lam, μ⟩`. -/
noncomputable def posetDualSkewSeries (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) : MvPowerSeries (Fin m) K :=
  posetInner (posetDownChain rk ψPerp hψPerp m id (posetBasis lam)) μ
theorem posetDualSkewSeries_def (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) :
    posetDualSkewSeries rk ψPerp hψPerp m lam μ =
      posetInner (posetDownChain rk ψPerp hψPerp m id (posetBasis lam)) μ := by rfl
@[simp, grind =] theorem posetSkewSeries_zero [DecidableEq P] (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (lam μ : P) : posetSkewSeries rk ψ hψ 0 lam μ =
      MvPowerSeries.C (if μ = lam then (1 : K) else 0) := by simp [posetSkewSeries_def]
@[simp, grind =] theorem posetDualSkewSeries_zero [DecidableEq P] (rk : P → ℕ)
    (ψPerp : P → P → K) (hψPerp : IsDualRankedWeight rk ψPerp) (lam μ : P) :
    posetDualSkewSeries rk ψPerp hψPerp 0 lam μ =
      MvPowerSeries.C (if lam = μ then (1 : K) else 0) := by simp [posetDualSkewSeries_def]

omit [PartialOrder P] in
private lemma step_lift_le_deg (B : P → MvPowerSeries σ (P →₀ K)) (step : P → ℕ → P →₀ K)
    (x : σ) (H : MvPowerSeries σ (P →₀ K)) (target : P) (e : σ →₀ ℕ)
    (hB : ∀ [DecidableEq σ] ν d, MvPowerSeries.moduleCoeff K d (B ν) =
      if d = Finsupp.single x (d x) then step ν (d x) else 0)
    (hne : MvPowerSeries.coeff e (posetInner
      (MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K B) H) target) ≠ 0) :
    ∃ p₁ p₂ : σ →₀ ℕ, ∃ ν : P, p₁ + p₂ = e ∧ MvPowerSeries.coeff p₁ (posetInner H ν) ≠ 0 ∧
      step ν (p₂ x) target ≠ 0 ∧ p₂.degree = p₂ x := by
  classical
  rw [coeff_posetInner, MvPowerSeries.moduleCoeff_liftSeriesLinear, ← posetCoeffLinear_apply,
    map_sum] at hne
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hp
  change posetCoeffLinear target (MvPowerSeries.moduleCoeff K p.2 (Finsupp.linearCombination K B
    (MvPowerSeries.moduleCoeff K p.1 H))) ≠ 0 at hpne
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum] at hpne
  obtain ⟨ν, _, hνne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  rw [map_smul, map_smul, smul_eq_mul, posetCoeffLinear_apply, hB ν p.2] at hνne
  have hp₂ := right_ne_zero_of_mul hνne
  split_ifs at hp₂ with hpe
  · refine ⟨p.1, p.2, ν, hp, ?_, hp₂, ?_⟩
    · exact (coeff_posetInner p.1 H ν).symm ▸ left_ne_zero_of_mul hνne
    · conv_lhs => rw [hpe, Finsupp.degree_single]
  · exact absurd rfl hp₂

/-- Nonzero coefficients of `posetUpChain` satisfy `μ ≤ lam`, `rk μ ≤ rk lam`, and homogeneity
of total degree `rk lam - rk μ`. -/
theorem le_and_degree_of_coeff_posetUpChain_ne_zero (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) : ∀ (n : ℕ) (xs : Fin n → σ) (μ lam : P) (e : σ →₀ ℕ),
      MvPowerSeries.coeff e (posetInner (posetUpChain rk ψ hψ n xs (posetBasis μ)) lam) ≠ 0 →
        μ ≤ lam ∧ rk μ ≤ rk lam ∧ e.degree = rk lam - rk μ
  | 0, _, μ, lam, e, hne => by classical
      rw [posetUpChain_zero, LinearMap.id_apply, posetInner_posetBasis,
        MvPowerSeries.coeff_C] at hne
      split_ifs at hne with he hml <;> [subst he hml; exact absurd rfl hne; exact absurd rfl hne]
      exact ⟨le_rfl, le_rfl, by simp⟩
  | m + 1, xs, μ, lam, e, hne => by
      rw [posetUpChain_succ, LinearMap.comp_apply, posetUpOp_def] at hne
      obtain ⟨p₁, p₂, ν, hp, h1, h2, hdeg⟩ := step_lift_le_deg
        (posetUpOnBasis rk ψ hψ (xs (Fin.last m))) (posetUpStep rk ψ hψ) (xs (Fin.last m))
        _ lam e (fun ν d ↦ moduleCoeff_posetUpOnBasis rk ψ hψ (xs (Fin.last m)) ν d) hne
      rw [posetUpStep_apply] at h2
      split_ifs at h2 with hrk₂
      · have ih := le_and_degree_of_coeff_posetUpChain_ne_zero rk ψ hψ m
          (xs ∘ Fin.castSucc) μ ν p₁ h1
        have hs := (isRankedWeight_iff.mp hψ).1 lam ν h2
        refine ⟨ih.1.trans hs.1, ih.2.1.trans hs.2, ?_⟩
        rw [← hp, map_add, ih.2.2, hdeg, ← hrk₂]; have := ih.2.1; have := hs.2; omega
      · exact absurd rfl h2

/-- Nonzero coefficients of `posetDownChain` satisfy `μ ≤ lam`, `rk μ ≤ rk lam`, and homogeneity
of total degree `rk lam - rk μ`. -/
theorem le_and_degree_of_coeff_posetDownChain_ne_zero (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) :
    ∀ (m : ℕ) (ys : Fin m → σ) (lam μ : P) (e : σ →₀ ℕ),
      MvPowerSeries.coeff e
          (posetInner (posetDownChain rk ψPerp hψPerp m ys (posetBasis lam)) μ) ≠ 0 →
        μ ≤ lam ∧ rk μ ≤ rk lam ∧ e.degree = rk lam - rk μ
  | 0, _, lam, μ, e, hne => by classical
      rw [posetDownChain_zero, LinearMap.id_apply, posetInner_posetBasis,
        MvPowerSeries.coeff_C] at hne
      split_ifs at hne with he hlm <;> [subst he hlm; exact absurd rfl hne; exact absurd rfl hne]
      exact ⟨le_rfl, le_rfl, by simp⟩
  | k + 1, ys, lam, μ, e, hne => by
      rw [posetDownChain_succ_left, LinearMap.comp_apply, posetDownOp_def] at hne
      obtain ⟨p₁, p₂, ν, hp, h1, h2, hdeg⟩ := step_lift_le_deg
        (posetDownOnBasis rk ψPerp hψPerp (ys 0)) (posetDownStep rk ψPerp hψPerp) (ys 0)
        _ μ e (fun ν d ↦ moduleCoeff_posetDownOnBasis rk ψPerp hψPerp (ys 0) ν d) hne
      rw [posetDownStep_apply] at h2
      split_ifs at h2 with hrk₂
      · have ih := le_and_degree_of_coeff_posetDownChain_ne_zero rk ψPerp hψPerp k
          (ys ∘ Fin.succ) lam ν p₁ h1
        have hs := (isDualRankedWeight_iff.mp hψPerp).1 ν μ h2
        refine ⟨hs.1.trans ih.1, hs.2.trans ih.2.1, ?_⟩
        rw [← hp, map_add, ih.2.2, hdeg, ← hrk₂]; have := ih.2.1; have := hs.2; omega
      · exact absurd rfl h2

private lemma finite_finsupp_of_degree_eq (n d : ℕ) : {e : Fin n →₀ ℕ | e.degree = d}.Finite := by
  refine ((Set.Finite.pi fun _ : Fin n ↦ Set.finite_Iic d).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset fun e he i _ ↦ ?_
  rw [Set.mem_ofPred_eq] at he; change e i ≤ d
  by_cases hi : i ∈ e.support
  · rw [← he, Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le d
private lemma coeff_sum_degree_slice {n d : ℕ} (S : MvPowerSeries (Fin n) K)
    (hdeg : ∀ e, MvPowerSeries.coeff e S ≠ 0 → e.degree = d) (e : Fin n →₀ ℕ) :
    (∑ u ∈ (finite_finsupp_of_degree_eq n d).toFinset,
      MvPolynomial.monomial u (MvPowerSeries.coeff u S)).coeff e = MvPowerSeries.coeff e S := by
  rw [MvPolynomial.coeff_sum]
  by_cases he : e.degree = d
  · rw [Finset.sum_eq_single e (fun u _ hne ↦ by simp [MvPolynomial.coeff_monomial, hne])
      (fun hnot ↦ absurd ((finite_finsupp_of_degree_eq n d).mem_toFinset.mpr he) hnot)]; simp
  · rw [Finset.sum_eq_zero]
    · exact (Classical.not_not.mp fun hne ↦ he (hdeg e hne)).symm
    · intro u hu
      have hue : u ≠ e := fun h ↦ he (h ▸ (finite_finsupp_of_degree_eq n d).mem_toFinset.mp hu)
      simp [MvPolynomial.coeff_monomial, hue]

/-- Homogeneous multivariate polynomial `s_{lam/μ}(x) ∈ MvPolynomial (Fin n) K`. -/
noncomputable def posetSkewPoly (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (n : ℕ) (lam μ : P) : MvPolynomial (Fin n) K :=
  ∑ e ∈ (finite_finsupp_of_degree_eq n (rk lam - rk μ)).toFinset,
    MvPolynomial.monomial e (MvPowerSeries.coeff e (posetSkewSeries rk ψ hψ n lam μ))
@[simp, grind =] theorem coeff_posetSkewPoly (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (n : ℕ) (lam μ : P) (e : Fin n →₀ ℕ) :
    (posetSkewPoly rk ψ hψ n lam μ).coeff e =
      MvPowerSeries.coeff e (posetSkewSeries rk ψ hψ n lam μ) :=
  coeff_sum_degree_slice _
    (fun u hu ↦ (le_and_degree_of_coeff_posetUpChain_ne_zero rk ψ hψ n id μ lam u hu).2.2) e
@[simp, grind =] theorem coe_posetSkewPoly (rk : P → ℕ) (ψ : P → P → K)
    (hψ : IsRankedWeight rk ψ) (n : ℕ) (lam μ : P) :
    (posetSkewPoly rk ψ hψ n lam μ : MvPowerSeries (Fin n) K) =
      posetSkewSeries rk ψ hψ n lam μ := by
  ext e; rw [MvPolynomial.coeff_coe, coeff_posetSkewPoly]
theorem posetSkewPoly_isHomogeneous (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (n : ℕ) (lam μ : P) :
    (posetSkewPoly rk ψ hψ n lam μ).IsHomogeneous (rk lam - rk μ) := fun e he ↦ by
  rw [coeff_posetSkewPoly] at he
  simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul] using
    (le_and_degree_of_coeff_posetUpChain_ne_zero rk ψ hψ n id μ lam e he).2.2

/-- Homogeneous multivariate polynomial `s^⊥_{lam/μ}(y) ∈ MvPolynomial (Fin m) K`. -/
noncomputable def posetDualSkewPoly (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) : MvPolynomial (Fin m) K :=
  ∑ e ∈ (finite_finsupp_of_degree_eq m (rk lam - rk μ)).toFinset,
    MvPolynomial.monomial e (MvPowerSeries.coeff e (posetDualSkewSeries rk ψPerp hψPerp m lam μ))
@[simp, grind =] theorem coeff_posetDualSkewPoly (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) (e : Fin m →₀ ℕ) :
    (posetDualSkewPoly rk ψPerp hψPerp m lam μ).coeff e =
      MvPowerSeries.coeff e (posetDualSkewSeries rk ψPerp hψPerp m lam μ) :=
  coeff_sum_degree_slice _
    (fun u hu ↦
      (le_and_degree_of_coeff_posetDownChain_ne_zero rk ψPerp hψPerp m id lam μ u hu).2.2) e
@[simp, grind =] theorem coe_posetDualSkewPoly (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) :
    (posetDualSkewPoly rk ψPerp hψPerp m lam μ : MvPowerSeries (Fin m) K) =
      posetDualSkewSeries rk ψPerp hψPerp m lam μ := by
  ext e; rw [MvPolynomial.coeff_coe, coeff_posetDualSkewPoly]
theorem posetDualSkewPoly_isHomogeneous (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) (m : ℕ) (lam μ : P) :
    (posetDualSkewPoly rk ψPerp hψPerp m lam μ).IsHomogeneous (rk lam - rk μ) := fun e he ↦ by
  rw [coeff_posetDualSkewPoly] at he
  simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul] using
    (le_and_degree_of_coeff_posetDownChain_ne_zero rk ψPerp hψPerp m id lam μ e he).2.2

/-! ### Symmetry of generalized skew polynomials from operator commutativity -/

private noncomputable def listChain {V : Type*} [AddCommMonoid V] [Module K V]
    (L : σ → (V →ₗ[K] V)) : List σ → (V →ₗ[K] V)
  | [] => LinearMap.id
  | x :: l => (L x).comp (listChain L l)
private lemma listChain_append {V : Type*} [AddCommMonoid V] [Module K V] (L : σ → (V →ₗ[K] V)) :
    ∀ l₁ l₂ : List σ, listChain L (l₁ ++ l₂) = (listChain L l₁).comp (listChain L l₂)
  | [], _ => by simp [listChain]
  | x :: l₁, l₂ => by simp [listChain, listChain_append L l₁ l₂, LinearMap.comp_assoc]
private lemma listChain_perm {V : Type*} [AddCommMonoid V] [Module K V]
    (L : σ → (V →ₗ[K] V)) (hL : ∀ i j, (L i).comp (L j) = (L j).comp (L i))
    {l₁ l₂ : List σ} (hp : l₁.Perm l₂) : listChain L l₁ = listChain L l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [listChain, ih]
  | swap x y _ => simp [listChain, ← LinearMap.comp_assoc, hL y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private lemma finRange_map_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((List.finRange n).map π).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).map π.injective) (List.nodup_finRange n)).mpr fun i ↦
    ⟨fun _ ↦ List.mem_finRange i,
     fun _ ↦ List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, by simp⟩⟩
private lemma posetUpChain_eq_listChain (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ) :
    ∀ (n : ℕ) (xs : Fin n → σ), posetUpChain rk ψ hψ n xs =
      listChain (posetUpOp rk ψ hψ) (((List.finRange n).reverse).map xs)
  | 0, _ => rfl
  | m + 1, xs => by
      rw [posetUpChain_succ, List.finRange_succ_last, List.reverse_append, List.map_append]
      simp [listChain, posetUpChain_eq_listChain rk ψ hψ m, Function.comp_def]
private lemma posetDownChain_eq_listChain (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp) :
    ∀ (m : ℕ) (ys : Fin m → σ), posetDownChain rk ψPerp hψPerp m ys =
      listChain (posetDownOp rk ψPerp hψPerp) ((List.finRange m).map ys)
  | 0, _ => rfl
  | k + 1, ys => by
      rw [posetDownChain_succ, List.finRange_succ_last, List.map_append, listChain_append]
      simp [listChain, posetDownChain_eq_listChain rk ψPerp hψPerp k, Function.comp_def]

omit [PartialOrder P] in
private lemma comm_fin2_to_all {n : ℕ}
    (L : ∀ (τ : Type), τ → MvPowerSeries τ (P →₀ K) →ₗ[K] MvPowerSeries τ (P →₀ K))
    (hdef : ∀ (τ : Type) (a : τ), ∃ B : P → MvPowerSeries τ (P →₀ K),
      L τ a = MvPowerSeries.liftSeriesLinear (Finsupp.linearCombination K B))
    (hren : ∀ (τ₁ τ₂ : Type) (g : τ₁ → τ₂) [Filter.TendstoCofinite g] (a : τ₁)
      (F : MvPowerSeries τ₁ (P →₀ K)),
      renameModuleSeries (K := K) g (L τ₁ a F) = L τ₂ (g a) (renameModuleSeries (K := K) g F))
    (hcomm : (L (Fin 2) 0).comp (L (Fin 2) 1) = (L (Fin 2) 1).comp (L (Fin 2) 0)) (i j : Fin n) :
    (L (Fin n) i).comp (L (Fin n) j) = (L (Fin n) j).comp (L (Fin n) i) := by
  obtain ⟨Bi, hBi⟩ := hdef (Fin n) i; obtain ⟨Bj, hBj⟩ := hdef (Fin n) j
  rw [hBi, hBj, MvPowerSeries.liftSeriesLinear_comp, MvPowerSeries.liftSeriesLinear_comp]
  refine liftSeriesLinear_posetBasis_ext fun ν ↦ ?_
  rw [← MvPowerSeries.liftSeriesLinear_comp, ← MvPowerSeries.liftSeriesLinear_comp, ← hBi, ← hBj]
  have h := congrArg (renameModuleSeries (K := K) ![i, j])
    (LinearMap.congr_fun hcomm (posetBasis ν))
  simpa only [LinearMap.comp_apply, hren (Fin 2) (Fin n) ![i, j], Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, renameModuleSeries_posetBasis] using h

/-- If the two-variable up operators commute, `posetSkewSeries` is symmetric in `Fin n`. -/
theorem rename_posetSkewSeries_perm (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (hcomm : ∀ i j : Fin 2,
      (posetUpOp rk ψ hψ i).comp (posetUpOp rk ψ hψ j) =
        (posetUpOp rk ψ hψ j).comp (posetUpOp rk ψ hψ i))
    (n : ℕ) (π : Equiv.Perm (Fin n)) (lam μ : P) :
    MvPowerSeries.rename π (posetSkewSeries rk ψ hψ n lam μ) =
      posetSkewSeries rk ψ hψ n lam μ := by
  have hcomm_all := comm_fin2_to_all (n := n) (fun _ a ↦ posetUpOp rk ψ hψ a)
    (fun _ a ↦ ⟨_, posetUpOp_def rk ψ hψ a⟩)
    (fun _ _ g _ a F ↦ renameModuleSeries_posetUpOp rk ψ hψ g a F) (hcomm 0 1)
  rw [posetSkewSeries_def, ← posetInner_renameModuleSeries, renameModuleSeries_posetUpChain,
    renameModuleSeries_posetBasis, posetUpChain_eq_listChain, posetUpChain_eq_listChain]
  congr 2; refine listChain_perm _ hcomm_all ?_
  rw [List.map_id, show (⇑π ∘ id : Fin n → Fin n) = ⇑π from rfl, List.map_reverse]
  exact (List.reverse_perm _).trans ((finRange_map_perm π).trans (List.reverse_perm _).symm)

/-- If the two-variable up operators commute, `posetSkewPoly` is a symmetric polynomial. -/
theorem posetSkewPoly_isSymmetric (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ)
    (hcomm : ∀ i j : Fin 2,
      (posetUpOp rk ψ hψ i).comp (posetUpOp rk ψ hψ j) =
        (posetUpOp rk ψ hψ j).comp (posetUpOp rk ψ hψ i))
    (n : ℕ) (lam μ : P) : (posetSkewPoly rk ψ hψ n lam μ).IsSymmetric := fun π ↦ by
  apply MvPolynomial.coe_injective (R := K)
  rw [← MvPowerSeries.rename_coe, coe_posetSkewPoly, rename_posetSkewSeries_perm rk ψ hψ hcomm]

/-- If the two-variable down operators commute, `posetDualSkewSeries` is symmetric in `Fin m`. -/
theorem rename_posetDualSkewSeries_perm (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp)
    (hcomm : ∀ i j : Fin 2,
      (posetDownOp rk ψPerp hψPerp i).comp (posetDownOp rk ψPerp hψPerp j) =
        (posetDownOp rk ψPerp hψPerp j).comp (posetDownOp rk ψPerp hψPerp i))
    (m : ℕ) (π : Equiv.Perm (Fin m)) (lam μ : P) :
    MvPowerSeries.rename π (posetDualSkewSeries rk ψPerp hψPerp m lam μ) =
      posetDualSkewSeries rk ψPerp hψPerp m lam μ := by
  have hcomm_all := comm_fin2_to_all (n := m) (fun _ a ↦ posetDownOp rk ψPerp hψPerp a)
    (fun _ a ↦ ⟨_, posetDownOp_def rk ψPerp hψPerp a⟩)
    (fun _ _ g _ a F ↦ renameModuleSeries_posetDownOp rk ψPerp hψPerp g a F) (hcomm 0 1)
  rw [posetDualSkewSeries_def, ← posetInner_renameModuleSeries, renameModuleSeries_posetDownChain,
    renameModuleSeries_posetBasis, posetDownChain_eq_listChain, posetDownChain_eq_listChain]
  congr 2; refine listChain_perm _ hcomm_all ?_
  rw [List.map_id, show (⇑π ∘ id : Fin m → Fin m) = ⇑π from rfl]; exact finRange_map_perm π

/-- If the two-variable down operators commute, `posetDualSkewPoly` is a symmetric polynomial. -/
theorem posetDualSkewPoly_isSymmetric (rk : P → ℕ) (ψPerp : P → P → K)
    (hψPerp : IsDualRankedWeight rk ψPerp)
    (hcomm : ∀ i j : Fin 2,
      (posetDownOp rk ψPerp hψPerp i).comp (posetDownOp rk ψPerp hψPerp j) =
        (posetDownOp rk ψPerp hψPerp j).comp (posetDownOp rk ψPerp hψPerp i))
    (m : ℕ) (lam μ : P) : (posetDualSkewPoly rk ψPerp hψPerp m lam μ).IsSymmetric := fun π ↦ by
  apply MvPolynomial.coe_injective (R := K)
  rw [← MvPowerSeries.rename_coe, coe_posetDualSkewPoly,
    rename_posetDualSkewSeries_perm rk ψPerp hψPerp hcomm]

end OperatorsAndSkewSeries

end Papers.arxiv_2404_04014
