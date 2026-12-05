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

public import Papers.arxiv_2404_04014.YoungOperators
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Young-Lattice Commutation Relations and Operator Commutativity

Theorem 2.4 commutation relations (`D_1 ∘ U_0 = (1 - X_0 X_1)⁻¹ • (U_0 ∘ D_1)` and
`D^*_1 ∘ U_0 = (1 + X_0 X_1) • (U_0 ∘ D^*_1)`), pairwise commutativity of `U`, `D`, and `D^*`,
and symmetry of skew and straight Schur polynomials for Florian Schreier-Aigner, *Growth diagram
proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Sections 2.2 and 2.4). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Commutation relations (Theorem 2.4): `invOneSubXY`, `one_sub_X_mul_invOneSubXY`,
  `invOneSubXY_eq_inv`, `youngDownOp_comp_youngUpOp`, `youngDownOp_comp_youngUpOp_field`,
  `youngDualDownOp_comp_youngUpOp`.
- Pairwise operator commutativity and Schur symmetry: `youngUpOp_comp_youngUpOp`,
  `youngDownOp_comp_youngDownOp`, `youngDualDownOp_comp_youngDualDownOp`, `youngUpOp_comm`,
  `youngDownOp_comm`, `youngDualDownOp_comm`, `skewSchurPoly_isSymmetric`,
  `diagramSchurPoly_isSymmetric`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. Commutation Relations (Theorem 2.4) -/

/-- Formal geometric series `∑_{k ≥ 0} (X 0 * X 1)^k` in `MvPowerSeries (Fin 2) K`. -/
noncomputable def invOneSubXY (K : Type*) [CommRing K] : MvPowerSeries (Fin 2) K :=
  fun e ↦ if e 0 = e 1 then 1 else 0
theorem invOneSubXY_def (K : Type*) [CommRing K] :
    invOneSubXY K = (fun e ↦ if e 0 = e 1 then (1 : K) else 0) := by rfl
@[simp, grind =] theorem coeff_invOneSubXY (K : Type*) [CommRing K] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (invOneSubXY K) = if e 0 = e 1 then (1 : K) else 0 := by rfl
private lemma X0_mul_X1 (K : Type*) [CommRing K] :
    (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) =
      MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
theorem one_sub_X_mul_invOneSubXY (K : Type*) [CommRing K] :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * invOneSubXY K = 1 := by
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have ha_le : ∀ e : Fin 2 →₀ ℕ, a ≤ e ↔ 1 ≤ e 0 ∧ 1 ≤ e 1 := fun e ↦
    ⟨fun h ↦ ⟨by simpa [a] using h 0, by simpa [a] using h 1⟩,
      fun ⟨h0, h1⟩ s ↦ by fin_cases s <;> simp [a, h0, h1]⟩
  ext e; rw [sub_mul, one_mul, map_sub, X0_mul_X1, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_one]
  change _ - (if a ≤ e then 1 * MvPowerSeries.coeff (e - a) (invOneSubXY K) else 0) = _
  by_cases he : e = 0
  · subst he; simp [ha_le]
  · have hnz : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra h; push Not at h; apply he; ext s; fin_cases s <;> simp [h]
    have hsub : ∀ i : Fin 2, (e - a) i = e i - 1 := fun i ↦ by fin_cases i <;> simp [a]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h he, coeff_invOneSubXY, coeff_invOneSubXY,
      hsub 0, hsub 1]; simp only [ha_le]
    by_cases h1 : e 0 = e 1 <;> by_cases h01 : 1 ≤ e 0 ∧ 1 ≤ e 1
    · simp [h1, h01]
    · exfalso; omega
    · simp [h1, h01, show e 0 - 1 ≠ e 1 - 1 by omega]
    · simp [h1, h01]
theorem invOneSubXY_eq_inv (K : Type*) [Field K] :
    invOneSubXY K = (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹ :=
  (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    ((mul_comm _ _).trans (one_sub_X_mul_invOneSubXY K))

private lemma card_add_card_eq_card_sup_add_card_inf (lam ν : YoungDiagram) :
    lam.card + ν.card = (lam ⊔ ν).card + (lam ⊓ ν).card := by
  have hsup : (lam ⊔ ν).cells = lam.cells ∪ ν.cells := by ext c; simp [YoungDiagram.mem_cells]
  have hinf : (lam ⊓ ν).cells = lam.cells ∩ ν.cells := by ext c; simp [YoungDiagram.mem_cells]
  change lam.cells.card + ν.cells.card = (lam ⊔ ν).cells.card + (lam ⊓ ν).cells.card
  rw [hsup, hinf, Finset.card_union_add_card_inter]
private lemma card_mono_op {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)
private lemma sum_ite_one_eq_card {α K : Type*} [CommRing K] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : K) else 0) = ((s.filter p).card : K) := by
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
private lemma coeff_posetInner_two_step {K : Type*} [CommRing K] {a b : Fin 2} (hab : a ≠ b)
    (F : MvPowerSeries (Fin 2) (YoungDiagram →₀ K))
    (G : YoungDiagram → MvPowerSeries (Fin 2) (YoungDiagram →₀ K))
    (u : ℕ → YoungDiagram →₀ K) (v : YoungDiagram → ℕ → YoungDiagram →₀ K)
    (hF : ∀ d, MvPowerSeries.moduleCoeff K d F = if d = Finsupp.single a (d a) then u (d a) else 0)
    (hG : ∀ ν d, MvPowerSeries.moduleCoeff K d (G ν) =
      if d = Finsupp.single b (d b) then v ν (d b) else 0)
    (rho : YoungDiagram) (e : Fin 2 →₀ ℕ) (S : Finset YoungDiagram)
    (hu : u (e a) = ∑ ν ∈ S, Finsupp.single ν (1 : K))
    (P : YoungDiagram → Prop) [DecidablePred P]
    (hv : ∀ ν, v ν (e b) rho = if P ν then (1 : K) else 0) :
    MvPowerSeries.coeff e (posetInner (MvPowerSeries.liftSeriesLinear
        (Finsupp.linearCombination K G) F) rho) =
      ∑ ν ∈ S, if P ν then (1 : K) else 0 := by
  rw [coeff_two_single_step hab F G u v (fun d ↦ hF d) (fun ν d ↦ hG ν d) rho e, hu, map_sum,
    Finset.sum_apply']
  refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [Finsupp.linearCombination_single, one_smul, hv]
private lemma sum_antidiagonal_invOneSubXY {K : Type*} [CommRing K] (e : Fin 2 →₀ ℕ)
    (f : (Fin 2 →₀ ℕ) → K) :
    (∑ p ∈ Finset.antidiagonal e, MvPowerSeries.coeff p.1 (invOneSubXY K) * f p.2) =
      ∑ i ∈ Finset.range (min (e 0) (e 1) + 1),
        f (e - (Finsupp.single 0 i + Finsupp.single 1 i)) := by
  let diagVec : ℕ → Fin 2 →₀ ℕ := fun i ↦ Finsupp.single 0 i + Finsupp.single 1 i
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ p.1 0 = p.1 1)
      (Finset.antidiagonal e)) (fun ⟨p₁, p₂⟩ hp hnot ↦ by
        simp only [Finset.mem_filter, not_and] at hnot
        rw [coeff_invOneSubXY, ite_eq_right_iff.mpr fun h ↦ absurd h (hnot hp), zero_mul])]
  refine Finset.sum_bij' (fun p _ ↦ p.1 0) (fun i _ ↦ (diagVec i, e - diagVec i))
    (fun ⟨p₁, p₂⟩ hp ↦ ?_) (fun i hi ↦ ?_) (fun ⟨p₁, p₂⟩ hp ↦ ?_) (fun i _ ↦ by simp [diagVec])
    (fun ⟨p₁, p₂⟩ hp ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨hp1, heq⟩
    rw [Finset.mem_antidiagonal] at hp1
    have h0 : p₁ 0 + p₂ 0 = e 0 := congrArg (· 0) hp1
    have h1 : p₁ 0 + p₂ 1 = e 1 := by simpa only [Finsupp.add_apply, heq] using congrArg (· 1) hp1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min
      (h0 ▸ Nat.le_add_right _ _) (h1 ▸ Nat.le_add_right _ _)))
  · rw [Finset.mem_range] at hi
    have h0 : i ≤ e 0 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_left _ _)
    have h1 : i ≤ e 1 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_right _ _)
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨add_tsub_cancel_of_le (fun s ↦ by fin_cases s <;> simp [diagVec, h0, h1]),
      by simp [diagVec]⟩
  · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hp1 : p₁ = diagVec (p₁ 0) := by ext s; fin_cases s <;> simp [diagVec, hp.2]
    refine Prod.ext hp1.symm (Finsupp.ext fun s ↦ ?_)
    have hs := congrArg (· s) hp.1; simp only [Finsupp.add_apply, Finsupp.tsub_apply, ← hp1] at hs ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hp1 : p₁ = diagVec (p₁ 0) := by ext s; fin_cases s <;> simp [diagVec, hp.2]
    have hp2 : p₂ = e - diagVec (p₁ 0) := Finsupp.ext fun s ↦ by
      have hs := congrArg (· s) hp.1
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, ← hp1] at hs ⊢
      omega
    rw [coeff_invOneSubXY, ite_eq_left_iff.mpr fun h ↦ absurd hp.2 h, one_mul, hp2]
private lemma down_up_comm_iff {K : Type*} [CommRing K]
    (ψPerp : YoungDiagram → YoungDiagram → K) (hψPerp : IsDualRankedWeight YoungDiagram.card ψPerp)
    (f : MvPowerSeries (Fin 2) K) :
    (posetDownOp YoungDiagram.card ψPerp hψPerp (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((youngUpOp K (0 : Fin 2)).comp (posetDownOp YoungDiagram.card ψPerp hψPerp (1 : Fin 2))) ↔
    ∀ lam rho e,
      MvPowerSeries.coeff e (posetInner (posetDownOp YoungDiagram.card ψPerp hψPerp 1
        (youngUpOp K 0 (posetBasis lam))) rho) =
      MvPowerSeries.coeff e (f * posetInner (youngUpOp K 0
        (posetDownOp YoungDiagram.card ψPerp hψPerp 1 (posetBasis lam))) rho) := by
  refine ⟨fun h lam rho e ↦ by
    simpa [posetInner_seriesSMul] using
      congrArg (fun F ↦ MvPowerSeries.coeff e (posetInner F rho))
        (LinearMap.congr_fun h (posetBasis lam)), fun h ↦ ?_⟩
  rw [youngUpOp_def, posetDownOp_def, posetUpOp_def, MvPowerSeries.liftSeriesLinear_comp,
    MvPowerSeries.liftSeriesLinear_comp, seriesSMul_comp_liftSeriesLinear]
  refine liftSeriesLinear_posetBasis_ext fun lam ↦ ?_
  rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftSeriesLinear_comp,
    ← MvPowerSeries.liftSeriesLinear_comp, ← posetUpOp_def, ← posetDownOp_def, ← youngUpOp_def]
  exact ext_posetInner fun rho ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, posetInner_seriesSMul]
    exact MvPowerSeries.ext fun e ↦ h lam rho e

private lemma coeff_down_up_ite {K : Type*} [CommRing K]
    (ψPerp : YoungDiagram → YoungDiagram → K) (hψPerp : IsDualRankedWeight YoungDiagram.card ψPerp)
    (P : YoungDiagram → Prop) [DecidablePred P] (S : ℕ → Finset YoungDiagram)
    (lam rho : YoungDiagram) (e : Fin 2 →₀ ℕ)
    (hstep : ∀ ν k, posetDownStep YoungDiagram.card ψPerp hψPerp ν k rho =
      if P ν ∧ rho.card + k = ν.card then (1 : K) else 0)
    (hle : ∀ ν, P ν → rho ≤ ν)
    (hS : ∀ k ν, ν ∈ S k ↔ ν.InterlacedBy lam ∧ P ν ∧ ν.card = (lam ⊔ rho).card + k) :
    MvPowerSeries.coeff e (posetInner (posetDownOp YoungDiagram.card ψPerp hψPerp 1
        (youngUpOp K 0 (posetBasis lam))) rho) =
      if lam.card + e 0 = rho.card + e 1 ∧ (lam ⊔ rho).card ≤ lam.card + e 0 then
        ((S (lam.card + e 0 - (lam ⊔ rho).card)).card : K) else 0 := by
  classical
  rw [youngUpOp_def, posetDownOp_def]
  rw [coeff_posetInner_two_step (by decide : (0 : Fin 2) ≠ 1) _ _ _ _
    (fun d ↦ by rw [posetUpOp_posetBasis, moduleCoeff_posetUpOnBasis])
    (fun ν d ↦ moduleCoeff_posetDownOnBasis _ _ _ 1 ν d) rho e _
    (posetUpStep_youngHorizWeight_eq_sum K lam (e 0)) _ (fun ν ↦ hstep ν (e 1))]
  by_cases hbal : lam.card + e 0 = rho.card + e 1 ∧ (lam ⊔ rho).card ≤ lam.card + e 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbal), sum_ite_one_eq_card]
    congr 1; congr 1; ext ν
    simp only [Finset.mem_filter, mem_projUpSet, mem_allPartitions, true_and, hS]
    exact ⟨fun ⟨⟨h1, hc1⟩, h2, hc2⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, hc⟩ ↦ ⟨⟨h1, by omega⟩, h2, by omega⟩⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hbal hp)]
    refine Finset.sum_eq_zero fun ν hν ↦ ite_eq_right_iff.mpr fun hr ↦ False.elim (hbal ?_)
    rw [mem_projUpSet] at hν
    have hsup : (lam ⊔ rho).card ≤ ν.card := card_mono_op (sup_le hν.2.1.le (hle ν hr.1))
    omega

private lemma coeff_up_down_ite {K : Type*} [CommRing K]
    (ψPerp : YoungDiagram → YoungDiagram → K) (hψPerp : IsDualRankedWeight YoungDiagram.card ψPerp)
    (D : ℕ → Finset YoungDiagram) (P : YoungDiagram → Prop) (S : ℕ → Finset YoungDiagram)
    (lam rho : YoungDiagram) (d : Fin 2 →₀ ℕ)
    (hstep : ∀ k, posetDownStep YoungDiagram.card ψPerp hψPerp lam k =
      ∑ μ ∈ D k, Finsupp.single μ (1 : K))
    (hD : ∀ k μ, μ ∈ D k ↔ P μ ∧ μ.card + k = lam.card) (hPle : ∀ μ, P μ → μ ≤ lam)
    (hS : ∀ k μ, μ ∈ S k ↔ P μ ∧ rho.InterlacedBy μ ∧ μ.card + k = (lam ⊓ rho).card) :
    MvPowerSeries.coeff d (posetInner (youngUpOp K 0 (posetDownOp YoungDiagram.card ψPerp
        hψPerp 1 (posetBasis lam))) rho) =
      if lam.card + d 0 = rho.card + d 1 ∧ (lam ⊔ rho).card ≤ lam.card + d 0 then
        ((S (lam.card + d 0 - (lam ⊔ rho).card)).card : K) else 0 := by
  classical
  rw [youngUpOp_def, posetUpOp_def]
  rw [coeff_posetInner_two_step (by decide : (1 : Fin 2) ≠ 0) _ _ _ _
    (fun q ↦ by rw [posetDownOp_posetBasis, moduleCoeff_posetDownOnBasis])
    (fun μ q ↦ moduleCoeff_posetUpOnBasis _ _ _ 0 μ q) rho d _ (hstep (d 1)) _
    fun μ ↦ posetUpStep_youngHorizWeight_apply K μ (d 0) rho]
  have hcard := card_add_card_eq_card_sup_add_card_inf lam rho
  by_cases hbal : lam.card + d 0 = rho.card + d 1 ∧ (lam ⊔ rho).card ≤ lam.card + d 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbal), sum_ite_one_eq_card]
    congr 1; congr 1; ext μ; simp only [Finset.mem_filter, hD, hS]
    exact ⟨fun ⟨⟨h1, hc1⟩, h2, hc2⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, hc⟩ ↦ ⟨⟨h1, by omega⟩, h2, by omega⟩⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hbal hp)]
    refine Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right_iff.mpr fun hr ↦ False.elim (hbal ?_)
    rw [hD] at hμ
    have hinf : μ.card ≤ (lam ⊓ rho).card := card_mono_op (le_inf (hPle μ hμ.1) hr.1.le)
    omega

/-- Theorem 2.4 (first commutation relation): `D_1 ∘ U_0 = (1 - X_0 X_1)⁻¹ • (U_0 ∘ D_1)` over any
commutative ring `K`. -/
theorem youngDownOp_comp_youngUpOp (K : Type*) [CommRing K] :
    (youngDownOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul (invOneSubXY K)).comp
        ((youngUpOp K (0 : Fin 2)).comp (youngDownOp K (1 : Fin 2))) := by
  classical
  rw [youngDownOp_def, down_up_comm_iff]; intro lam rho e
  rw [coeff_down_up_ite _ _ (·.InterlacedBy rho) (upSet lam rho) lam rho e
    (fun ν k ↦ posetDownStep_youngHorizWeight_apply K ν k rho) (fun _ h ↦ h.le)
    (fun k ν ↦ by simp [mem_upSet])]
  rw [MvPowerSeries.coeff_mul, sum_antidiagonal_invOneSubXY e (fun d ↦ MvPowerSeries.coeff d _)]
  simp_rw [coeff_up_down_ite _ _ (projDownSet allPartitions lam) (lam.InterlacedBy ·)
    (downSet lam rho) lam rho _ (posetDownStep_youngHorizWeight_eq_sum K lam)
    (fun k μ ↦ by simp) (fun _ h ↦ h.le) (fun k μ ↦ by simp), Finsupp.tsub_apply,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
  have hc0 : lam.card ≤ (lam ⊔ rho).card := card_mono_op le_sup_left
  have hc1 : rho.card ≤ (lam ⊔ rho).card := card_mono_op le_sup_right
  by_cases hbal : lam.card + e 0 = rho.card + e 1 ∧ (lam ⊔ rho).card ≤ lam.card + e 0
  · let k := lam.card + e 0 - (lam ⊔ rho).card
    have hk_le : k ≤ min (e 0) (e 1) := by
      dsimp only [k]; rw [le_min_iff]; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbal)]
    have hterm : ∀ i ∈ Finset.range (min (e 0) (e 1) + 1),
        (if lam.card + (e 0 - i) = rho.card + (e 1 - i) ∧
            (lam ⊔ rho).card ≤ lam.card + (e 0 - i) then
          ((downSet lam rho (lam.card + (e 0 - i) - (lam ⊔ rho).card)).card : K) else 0) =
        if i ≤ k then ((downSet lam rho (k - i)).card : K) else 0 := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hi0 : i ≤ e 0 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_left _ _)
      have hi1 : i ≤ e 1 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_right _ _)
      split_ifs with h1 h2 h2
      · congr 3; dsimp only [k] at h2 ⊢; omega
      · exfalso; dsimp only [k] at h2; omega
      · exfalso; dsimp only [k] at h2; omega
      · rfl
    have hfilt : (Finset.range (min (e 0) (e 1) + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, ← Nat.cast_sum]
    have href : (∑ j ∈ Finset.range (k + 1), (downSet lam rho (k - j)).card) =
        ∑ j ∈ Finset.range (k + 1), (downSet lam rho j).card := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun j ↦ (downSet lam rho j).card) (k + 1)
    rw [href, ← card_upSet_eq_sum_card_downSet]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hbal hp), Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi
    have hi0 : i ≤ e 0 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_left _ _)
    have hi1 : i ≤ e 1 := le_trans (Nat.lt_succ_iff.mp hi) (min_le_right _ _)
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbal ⟨by omega, by omega⟩)

/-- Theorem 2.4 (first commutation relation over a field):
`D_1 ∘ U_0 = (1 - X_0 X_1)⁻¹ • (U_0 ∘ D_1)`. -/
theorem youngDownOp_comp_youngUpOp_field (K : Type*) [Field K] :
    (youngDownOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹).comp
        ((youngUpOp K (0 : Fin 2)).comp (youngDownOp K (1 : Fin 2))) := by
  rw [← invOneSubXY_eq_inv]; exact youngDownOp_comp_youngUpOp K

/-- Theorem 2.4 (second commutation relation): `D^*_1 ∘ U_0 = (1 + X_0 X_1) • (U_0 ∘ D^*_1)`. -/
theorem youngDualDownOp_comp_youngUpOp (K : Type*) [CommRing K] :
    (youngDualDownOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)).comp
        ((youngUpOp K (0 : Fin 2)).comp (youngDualDownOp K (1 : Fin 2))) := by
  classical
  rw [youngDualDownOp_def, down_up_comm_iff]; intro lam rho e
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have ha_le : a ≤ e ↔ 1 ≤ e 0 ∧ 1 ≤ e 1 :=
    ⟨fun h ↦ ⟨by simpa [a] using h 0, by simpa [a] using h 1⟩,
      fun ⟨h0, h1⟩ s ↦ by fin_cases s <;> simp [a, h0, h1]⟩
  have ha01 : a 0 = 1 ∧ a 1 = 1 := by simp [a]
  rw [coeff_down_up_ite _ _ (·.IsVerticalStrip rho) (upDualSet rho lam) lam rho e
    (fun ν k ↦ posetDownStep_youngVertWeight_apply K ν k rho) (fun _ h ↦ h.le)
    (fun k ν ↦ by simp only [mem_upDualSet, sup_comm]; tauto)]
  rw [add_mul, one_mul, map_add, X0_mul_X1, MvPowerSeries.coeff_monomial_mul,
    show (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) = a from rfl]
  simp only [ha_le]
  simp_rw [coeff_up_down_ite _ _ (projDualDownSet allPartitions lam) (lam.IsVerticalStrip ·)
    (downDualSet rho lam) lam rho _ (posetDownStep_youngVertWeight_eq_sum K lam)
    (fun k μ ↦ by simp [mem_projDualDownSet]) (fun _ h ↦ h.le)
    (fun k μ ↦ by simp only [mem_downDualSet, inf_comm]; tauto)]
  have hc0 : lam.card ≤ (lam ⊔ rho).card := card_mono_op le_sup_left
  have hc1 : rho.card ≤ (lam ⊔ rho).card := card_mono_op le_sup_right
  by_cases hbal : lam.card + e 0 = rho.card + e 1 ∧ (lam ⊔ rho).card ≤ lam.card + e 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbal),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbal)]
    cases hk : lam.card + e 0 - (lam ⊔ rho).card with
    | zero =>
        have hzero : (if 1 ≤ e 0 ∧ 1 ≤ e 1 then 1 * if lam.card + (e - a) 0 = rho.card + (e - a) 1 ∧
            (lam ⊔ rho).card ≤ lam.card + (e - a) 0 then
            ((downDualSet rho lam (lam.card + (e - a) 0 - (lam ⊔ rho).card)).card : K)
          else 0 else 0) = 0 := by
          split_ifs with h11 h2
          · simp only [Finsupp.tsub_apply, ha01.1] at h2; omega
          · exact mul_zero _
          · rfl
        rw [hzero, add_zero, ← card_upDualSet_zero]
    | succ k' =>
        have h11 : 1 ≤ e 0 ∧ 1 ≤ e 1 := by omega
        have h2 : lam.card + (e - a) 0 = rho.card + (e - a) 1 ∧
            (lam ⊔ rho).card ≤ lam.card + (e - a) 0 := by
          simp only [Finsupp.tsub_apply, ha01.1, ha01.2]; omega
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h11), one_mul,
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)]
        have hksub : lam.card + (e - a) 0 - (lam ⊔ rho).card = k' := by
          simp only [Finsupp.tsub_apply, ha01.1]; omega
        rw [hksub, ← Nat.cast_add, ← card_upDualSet_succ]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hbal hp),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hbal hp), zero_add]
    split_ifs with h11 h2
    · exfalso; apply hbal; simp only [Finsupp.tsub_apply, ha01.1, ha01.2] at h2; omega
    · exact (mul_zero 1).symm
    · rfl

/-! ### 2. Pairwise Operator Commutativity and Skew-Schur Symmetry -/

private def reflectL (μ ν : YoungDiagram) (i : ℕ) : ℕ := max (μ.rowLen i) (ν.rowLen (i + 1))
private def reflectR (μ ν : YoungDiagram) : ℕ → ℕ
  | 0 => ν.rowLen 0
  | i + 1 => min (ν.rowLen (i + 1)) (μ.rowLen i)
private def reflectRow (μ ν κ : YoungDiagram) (i : ℕ) : ℕ :=
  reflectL μ ν i + reflectR μ ν i - κ.rowLen i
private lemma reflect_bounds {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) (i : ℕ) :
    reflectL μ ν i ≤ κ.rowLen i ∧ κ.rowLen i ≤ reflectR μ ν i := by
  refine ⟨max_le (hμ.rowLen_le i) (hν.rowLen_succ_le i), ?_⟩
  cases i with
  | zero => exact hν.rowLen_le 0
  | succ j => exact le_min (hν.rowLen_le (j + 1)) (hμ.rowLen_succ_le j)
private lemma reflect_ineqs {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ) (hν : ν.InterlacedBy κ)
    (i : ℕ) : μ.rowLen i ≤ reflectRow μ ν κ i ∧ reflectRow μ ν κ i ≤ ν.rowLen i ∧
      reflectRow μ ν κ (i + 1) ≤ μ.rowLen i ∧ ν.rowLen (i + 1) ≤ reflectRow μ ν κ i := by
  obtain ⟨hL, hR⟩ := reflect_bounds hμ hν i; obtain ⟨hL1, hR1⟩ := reflect_bounds hμ hν (i + 1)
  have hLμ : μ.rowLen i ≤ reflectL μ ν i := le_max_left _ _
  have hLν : ν.rowLen (i + 1) ≤ reflectL μ ν i := le_max_right _ _
  have hRν : reflectR μ ν i ≤ ν.rowLen i := by
    cases i with | zero => exact le_rfl | succ j => exact min_le_left _ _
  have hRμ : reflectR μ ν (i + 1) ≤ μ.rowLen i := min_le_right _ _
  dsimp only [reflectRow]; exact ⟨by omega, by omega, by omega, by omega⟩
private def reflectDiag (μ ν κ : YoungDiagram) (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) : YoungDiagram :=
  ofRowLensNat (ν.colLen 0) (reflectRow μ ν κ)
    (fun i hi ↦ Nat.eq_zero_of_le_zero
      ((YoungDiagram.rowLen_eq_zero_of_colLen_le hi) ▸ (reflect_ineqs hμ hν i).2.1))
    (antitone_nat_of_succ_le fun i ↦ (reflect_ineqs hμ hν i).2.2.1.trans (reflect_ineqs hμ hν i).1)
private lemma rowLen_reflectDiag {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) (i : ℕ) : (reflectDiag μ ν κ hμ hν).rowLen i = reflectRow μ ν κ i :=
  rowLen_ofRowLensNat _ _ _ _ i
private lemma reflectDiag_interlaced {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) :
    (reflectDiag μ ν κ hμ hν).InterlacedBy μ ∧ ν.InterlacedBy (reflectDiag μ ν κ hμ hν) :=
  ⟨YoungDiagram.interlacedBy_iff.mpr fun i ↦ by
      simp only [rowLen_reflectDiag]
      exact ⟨(reflect_ineqs hμ hν i).2.2.1, (reflect_ineqs hμ hν i).1⟩,
    YoungDiagram.interlacedBy_iff.mpr fun i ↦ by
      simp only [rowLen_reflectDiag]
      exact ⟨(reflect_ineqs hμ hν i).2.2.2, (reflect_ineqs hμ hν i).2.1⟩⟩
private lemma reflectDiag_invol {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) :
    reflectDiag μ ν (reflectDiag μ ν κ hμ hν) (reflectDiag_interlaced hμ hν).1
      (reflectDiag_interlaced hμ hν).2 = κ := by
  apply YoungDiagram.rowLen_injective; ext i; rw [rowLen_reflectDiag]
  dsimp only [reflectRow]; rw [rowLen_reflectDiag]
  obtain ⟨hL, hR⟩ := reflect_bounds hμ hν i; dsimp only [reflectRow]; omega
private lemma colLen_zero_le_of_le {d ν : YoungDiagram} (hd : d ≤ ν) : d.colLen 0 ≤ ν.colLen 0 :=
  not_lt.mp fun hlt ↦ (not_lt.mpr le_rfl)
    (YoungDiagram.mem_iff_lt_colLen.mp (hd (YoungDiagram.mem_iff_lt_colLen.mpr hlt)))
private lemma card_add_card_reflectDiag {μ ν κ : YoungDiagram} (hμ : κ.InterlacedBy μ)
    (hν : ν.InterlacedBy κ) : κ.card + (reflectDiag μ ν κ hμ hν).card = μ.card + ν.card := by
  let N := ν.colLen 0; have hκ' := reflectDiag_interlaced hμ hν
  rw [YoungDiagram.card_eq_sum_range_rowLen κ (colLen_zero_le_of_le hν.le),
    YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_le_of_le hκ'.2.le),
    YoungDiagram.card_eq_sum_range_rowLen μ (colLen_zero_le_of_le (hμ.le.trans hν.le)),
    YoungDiagram.card_eq_sum_range_rowLen ν (Nat.le_succ N), ← Finset.sum_add_distrib]
  have hsum : ∑ i ∈ Finset.range N, (κ.rowLen i + (reflectDiag μ ν κ hμ hν).rowLen i) =
      ∑ i ∈ Finset.range N, reflectL μ ν i + ∑ i ∈ Finset.range N, reflectR μ ν i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowLen_reflectDiag]; obtain ⟨hL, hR⟩ := reflect_bounds hμ hν i
    dsimp only [reflectRow]; omega
  have hN0 : ν.rowLen N = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
  have hRN : reflectR μ ν N = 0 := by
    cases hN : N with | zero => simp [reflectR, ← hN, hN0] | succ M => simp [reflectR, ← hN, hN0]
  have hR0 : reflectR μ ν 0 = ν.rowLen 0 := rfl
  have hRsum : ∑ i ∈ Finset.range N, reflectR μ ν i =
      ∑ i ∈ Finset.range N, reflectR μ ν (i + 1) + ν.rowLen 0 := by
    conv_lhs => rw [← add_zero (∑ i ∈ Finset.range N, reflectR μ ν i), ← hRN,
      ← Finset.sum_range_succ, Finset.sum_range_succ', hR0]
  have hLR : ∑ i ∈ Finset.range N, (reflectL μ ν i + reflectR μ ν (i + 1)) =
      ∑ i ∈ Finset.range N, (μ.rowLen i + ν.rowLen (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [reflectL, reflectR]; omega
  rw [hsum, hRsum, ← add_assoc, ← Finset.sum_add_distrib, hLR, Finset.sum_add_distrib,
    add_assoc, ← Finset.sum_range_succ']
private lemma reflectDiag_mem_swap (μ ν : YoungDiagram) (a b : ℕ) {κ : YoungDiagram}
    (hκ : κ ∈ (diagramsOfCard (μ.card + a)).filter fun κ ↦
      κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + b = ν.card)
    (h1 : κ.InterlacedBy μ) (h2 : ν.InterlacedBy κ) :
    reflectDiag μ ν κ h1 h2 ∈ (diagramsOfCard (μ.card + b)).filter fun κ ↦
      κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + a = ν.card := by
  have hm := (Finset.mem_filter.mp hκ).2
  have hc1 := mem_diagramsOfCard.mp (Finset.mem_filter.mp hκ).1
  have hκ' := reflectDiag_interlaced h1 h2; have hc := card_add_card_reflectDiag h1 h2
  simp only [Finset.mem_filter, mem_diagramsOfCard]; exact ⟨by omega, hκ'.1, hκ'.2, by omega⟩
private lemma card_mid_interlaced_swap (μ ν : YoungDiagram) (a b : ℕ) :
    ((diagramsOfCard (μ.card + a)).filter fun κ ↦
        κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + b = ν.card).card =
      ((diagramsOfCard (μ.card + b)).filter fun κ ↦
        κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + a = ν.card).card :=
  Finset.card_bij'
    (fun κ hκ ↦ reflectDiag μ ν κ (Finset.mem_filter.mp hκ).2.1 (Finset.mem_filter.mp hκ).2.2.1)
    (fun κ hκ ↦ reflectDiag μ ν κ (Finset.mem_filter.mp hκ).2.1 (Finset.mem_filter.mp hκ).2.2.1)
    (fun _ hκ ↦ reflectDiag_mem_swap μ ν a b hκ _ _)
    (fun _ hκ' ↦ reflectDiag_mem_swap μ ν b a hκ' _ _)
    (fun _ _ ↦ reflectDiag_invol _ _) (fun _ _ ↦ reflectDiag_invol _ _)

/-- Pairwise commutativity `U_0 ∘ U_1 = U_1 ∘ U_0`. -/
theorem youngUpOp_comp_youngUpOp (K : Type*) [CommRing K] :
    (youngUpOp K (0 : Fin 2)).comp (youngUpOp K (1 : Fin 2)) =
      (youngUpOp K (1 : Fin 2)).comp (youngUpOp K (0 : Fin 2)) := by
  classical
  rw [youngUpOp_def, youngUpOp_def, posetUpOp_def, posetUpOp_def,
    MvPowerSeries.liftSeriesLinear_comp, MvPowerSeries.liftSeriesLinear_comp]
  refine liftSeriesLinear_posetBasis_ext fun μ ↦ ?_
  rw [← MvPowerSeries.liftSeriesLinear_comp, ← MvPowerSeries.liftSeriesLinear_comp,
    ← posetUpOp_def, ← posetUpOp_def]
  refine ext_posetInner fun ν ↦ MvPowerSeries.ext fun e ↦ ?_
  have hstep : ∀ a b : Fin 2, a ≠ b → MvPowerSeries.coeff e (posetInner (posetUpOp YoungDiagram.card
      (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) a (posetUpOp YoungDiagram.card
      (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) b (posetBasis μ))) ν) =
      (((diagramsOfCard (μ.card + e b)).filter fun κ ↦
        κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + e a = ν.card).card : K) := fun a b hab ↦ by
    rw [posetUpOp_def, coeff_posetInner_two_step hab.symm _ _ _ _
      (fun d ↦ by rw [posetUpOp_posetBasis, moduleCoeff_posetUpOnBasis])
      (fun κ d ↦ moduleCoeff_posetUpOnBasis _ _ _ a κ d) ν e _
      (posetUpStep_youngHorizWeight_eq_sum K μ (e b)) _
      fun κ ↦ posetUpStep_youngHorizWeight_apply K κ (e a) ν]
    rw [sum_ite_one_eq_card]; congr 1; congr 1; ext κ
    simp only [Finset.mem_filter, mem_projUpSet, mem_allPartitions, true_and, mem_diagramsOfCard]
    exact ⟨fun ⟨⟨h1, hc1⟩, h2, hc2⟩ ↦ ⟨hc1, h1, h2, by omega⟩,
      fun ⟨hc1, h1, h2, hc2⟩ ↦ ⟨⟨h1, hc1⟩, h2, by omega⟩⟩
  simp only [LinearMap.comp_apply]; rw [hstep 0 1 (by decide), hstep 1 0 (by decide),
    card_mid_interlaced_swap]

/-- Pairwise commutativity `D_0 ∘ D_1 = D_1 ∘ D_0`. -/
theorem youngDownOp_comp_youngDownOp (K : Type*) [CommRing K] :
    (youngDownOp K (0 : Fin 2)).comp (youngDownOp K (1 : Fin 2)) =
      (youngDownOp K (1 : Fin 2)).comp (youngDownOp K (0 : Fin 2)) := by
  classical
  rw [youngDownOp_def, youngDownOp_def, posetDownOp_def, posetDownOp_def,
    MvPowerSeries.liftSeriesLinear_comp, MvPowerSeries.liftSeriesLinear_comp]
  refine liftSeriesLinear_posetBasis_ext fun ν ↦ ?_
  rw [← MvPowerSeries.liftSeriesLinear_comp, ← MvPowerSeries.liftSeriesLinear_comp,
    ← posetDownOp_def, ← posetDownOp_def]
  refine ext_posetInner fun μ ↦ MvPowerSeries.ext fun e ↦ ?_
  have hstep : ∀ a b : Fin 2, a ≠ b →
      MvPowerSeries.coeff e (posetInner (posetDownOp YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) a (posetDownOp YoungDiagram.card
        (youngHorizWeight K) (isDualRankedWeight_youngHorizWeight K) b
        (posetBasis ν))) μ) =
      (((diagramsOfCard (μ.card + e a)).filter fun κ ↦
        κ.InterlacedBy μ ∧ ν.InterlacedBy κ ∧ κ.card + e b = ν.card).card : K) := fun a b hab ↦ by
    rw [posetDownOp_def, coeff_posetInner_two_step hab.symm _ _ _ _
      (fun d ↦ by rw [posetDownOp_posetBasis, moduleCoeff_posetDownOnBasis])
      (fun κ d ↦ moduleCoeff_posetDownOnBasis _ _ _ a κ d) μ e _
      (posetDownStep_youngHorizWeight_eq_sum K ν (e b)) _
      fun κ ↦ posetDownStep_youngHorizWeight_apply K κ (e a) μ]
    rw [sum_ite_one_eq_card]; congr 1; congr 1; ext κ
    simp only [Finset.mem_filter, mem_projDownSet, mem_allPartitions, true_and, mem_diagramsOfCard]
    exact ⟨fun ⟨⟨h1, hc1⟩, h2, hc2⟩ ↦ ⟨by omega, h2, h1, hc1⟩,
      fun ⟨hc1, h2, h1, hc2⟩ ↦ ⟨⟨h1, hc2⟩, h2, hc1.symm⟩⟩
  simp only [LinearMap.comp_apply]; rw [hstep 0 1 (by decide), hstep 1 0 (by decide),
    card_mid_interlaced_swap]

/-- Pairwise commutativity `D^*_0 ∘ D^*_1 = D^*_1 ∘ D^*_0`. -/
theorem youngDualDownOp_comp_youngDualDownOp (K : Type*) [CommRing K] :
    (youngDualDownOp K (0 : Fin 2)).comp (youngDualDownOp K (1 : Fin 2)) =
      (youngDualDownOp K (1 : Fin 2)).comp (youngDualDownOp K (0 : Fin 2)) := by
  refine LinearMap.ext fun F ↦ (MvPowerSeries.liftLinearEquiv (youngTransposeLinear K)).injective ?_
  have h0 := LinearMap.congr_fun (liftTranspose_comp_youngDualDownOp (K := K) (σ := Fin 2) 0)
  have h1 := LinearMap.congr_fun (liftTranspose_comp_youngDualDownOp (K := K) (σ := Fin 2) 1)
  simpa only [LinearMap.comp_apply, MvPowerSeries.liftLinearEquiv_apply] using
    (h0 _).trans ((congrArg (youngDownOp K 0) (h1 F)).trans
      ((LinearMap.congr_fun (youngDownOp_comp_youngDownOp K) _).trans
        ((congrArg (youngDownOp K 1) (h0 F).symm).trans (h1 _).symm)))

theorem youngUpOp_comm (K : Type*) [CommRing K] (i j : Fin 2) :
    (youngUpOp K i).comp (youngUpOp K j) = (youngUpOp K j).comp (youngUpOp K i) := by
  fin_cases i <;> fin_cases j <;>
    [rfl; exact youngUpOp_comp_youngUpOp K; exact (youngUpOp_comp_youngUpOp K).symm; rfl]
theorem youngDownOp_comm (K : Type*) [CommRing K] (i j : Fin 2) :
    (youngDownOp K i).comp (youngDownOp K j) = (youngDownOp K j).comp (youngDownOp K i) := by
  fin_cases i <;> fin_cases j <;>
    [rfl; exact youngDownOp_comp_youngDownOp K; exact (youngDownOp_comp_youngDownOp K).symm; rfl]
theorem youngDualDownOp_comm (K : Type*) [CommRing K] (i j : Fin 2) :
    (youngDualDownOp K i).comp (youngDualDownOp K j) =
      (youngDualDownOp K j).comp (youngDualDownOp K i) := by
  fin_cases i <;> fin_cases j <;> [rfl; exact youngDualDownOp_comp_youngDualDownOp K;
    exact (youngDualDownOp_comp_youngDualDownOp K).symm; rfl]

/-- Skew-Schur polynomials `TauCeti.skewSchurPoly n K μ lam` are symmetric polynomials. -/
theorem skewSchurPoly_isSymmetric (n : ℕ) (K : Type*) [CommRing K] (μ lam : YoungDiagram) :
    (TauCeti.skewSchurPoly n K μ lam).IsSymmetric := by
  rw [skewSchurPoly_eq_posetSkewPoly]
  exact posetSkewPoly_isSymmetric YoungDiagram.card (youngHorizWeight K)
    (isRankedWeight_youngHorizWeight K)
    (fun i j ↦ by simpa only [youngUpOp_def] using youngUpOp_comm K i j) n lam μ

/-- Straight Schur polynomials `TauCeti.diagramSchurPoly n K lam` are symmetric polynomials. -/
theorem diagramSchurPoly_isSymmetric (n : ℕ) (K : Type*) [CommRing K] (lam : YoungDiagram) :
    (TauCeti.diagramSchurPoly n K lam).IsSymmetric := by
  rw [← TauCeti.skewSchurPoly_bot]; exact skewSchurPoly_isSymmetric n K ⊥ lam

end Papers.arxiv_2404_04014
