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
public import Papers.arxiv_2404_04014.RibbonIdentities
public import PaperLib.Combinatorics.Young.DualTableau

/-!
# Young-Lattice Operators, Projections, and Schur / Skew-Schur Formulas

Young's-lattice transition weights (`youngHorizWeight`, `youngVertWeight`), up/down/dual-down
operators (`youngUpOp`, `youngDownOp`, `youngDualDownOp`), projection `youngProj`, and Schur and
skew-Schur operator inner-product formulas `(2)–(4)` and `(12)–(14)` for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Sections 2.2, 2.4, and 3.1). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Young-lattice weights and ranked-weight proofs: `youngHorizWeight`, `youngVertWeight`,
  `isRankedWeight_youngHorizWeight`, `isDualRankedWeight_youngHorizWeight`,
  `isDualRankedWeight_youngVertWeight`.
- Young operators and projections: `youngUpOp`, `youngDownOp`, `youngDualDownOp`, `youngUpChain`,
  `youngDownChain`, `youngDualDownChain`, `youngProj`.
- Schur and skew-Schur operator formulas `(12)–(14)` and `(2)–(4)`:
  `skewSchurPoly_eq_posetSkewSeries`, `skewSchurPoly_eq_posetSkewPoly`,
  `skewSchurPoly_eq_posetDualSkewSeries`, `skewSchurPoly_eq_posetDualSkewPoly`,
  `skewSchurPoly_transpose_eq_posetDualSkewSeries`, `skewSchurPoly_transpose_eq_posetDualSkewPoly`,
  `diagramSchurPoly_eq_posetSkewSeries`, `diagramSchurPoly_eq_posetSkewPoly`,
  `diagramSchurPoly_eq_posetDualSkewSeries`, `diagramSchurPoly_eq_posetDualSkewPoly`,
  `diagramSchurPoly_transpose_eq_posetDualSkewSeries`,
  `diagramSchurPoly_transpose_eq_posetDualSkewPoly`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. Young-Lattice Weights and Ranked-Weight Proofs -/

/-- Horizontal-strip indicator weight `1_{lam ≺ ν}` on Young's lattice. -/
noncomputable def youngHorizWeight (K : Type*) [CommRing K] (ν lam : YoungDiagram) : K :=
  if ν.InterlacedBy lam then 1 else 0
theorem youngHorizWeight_def (K : Type*) [CommRing K] (ν lam : YoungDiagram)
    [Decidable (ν.InterlacedBy lam)] :
    youngHorizWeight K ν lam = if ν.InterlacedBy lam then (1 : K) else 0 :=
  congrArg (fun d ↦ @ite K (ν.InterlacedBy lam) d 1 0) (Subsingleton.elim _ _)
@[grind =] theorem youngHorizWeight_of_interlacedBy (K : Type*) [CommRing K]
    {ν lam : YoungDiagram} (h : ν.InterlacedBy lam) : youngHorizWeight K ν lam = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
@[grind =] theorem youngHorizWeight_of_not_interlacedBy (K : Type*) [CommRing K]
    {ν lam : YoungDiagram} (h : ¬ ν.InterlacedBy lam) : youngHorizWeight K ν lam = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h
theorem interlacedBy_of_youngHorizWeight_ne_zero {K : Type*} [CommRing K] {ν lam : YoungDiagram}
    (h : youngHorizWeight K ν lam ≠ 0) : ν.InterlacedBy lam :=
  by_contra fun hn ↦ h (youngHorizWeight_of_not_interlacedBy K hn)

/-- Vertical-strip indicator weight `1_{lam ≺' ν}` on Young's lattice. -/
noncomputable def youngVertWeight (K : Type*) [CommRing K] (ν lam : YoungDiagram) : K :=
  if ν.IsVerticalStrip lam then 1 else 0
theorem youngVertWeight_def (K : Type*) [CommRing K] (ν lam : YoungDiagram)
    [Decidable (ν.IsVerticalStrip lam)] :
    youngVertWeight K ν lam = if ν.IsVerticalStrip lam then (1 : K) else 0 :=
  congrArg (fun d ↦ @ite K (ν.IsVerticalStrip lam) d 1 0) (Subsingleton.elim _ _)
@[grind =] theorem youngVertWeight_of_isVerticalStrip (K : Type*) [CommRing K]
    {ν lam : YoungDiagram} (h : ν.IsVerticalStrip lam) : youngVertWeight K ν lam = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
@[grind =] theorem youngVertWeight_of_not_isVerticalStrip (K : Type*) [CommRing K]
    {ν lam : YoungDiagram} (h : ¬ ν.IsVerticalStrip lam) : youngVertWeight K ν lam = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h
theorem isVerticalStrip_of_youngVertWeight_ne_zero {K : Type*} [CommRing K] {ν lam : YoungDiagram}
    (h : youngVertWeight K ν lam ≠ 0) : ν.IsVerticalStrip lam :=
  by_contra fun hn ↦ h (youngVertWeight_of_not_isVerticalStrip K hn)
theorem youngVertWeight_eq_youngHorizWeight_transpose (K : Type*) [CommRing K]
    (ν lam : YoungDiagram) :
    youngVertWeight K ν lam = youngHorizWeight K ν.transpose lam.transpose := by
  by_cases h : ν.IsVerticalStrip lam
  · rw [youngVertWeight_of_isVerticalStrip K h, youngHorizWeight_of_interlacedBy K
      (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp h)]
  · rw [youngVertWeight_of_not_isVerticalStrip K h, youngHorizWeight_of_not_interlacedBy K
      (mt YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr h)]

private lemma isRankedWeight_of_le {K : Type*} [CommRing K] (ψ : YoungDiagram → YoungDiagram → K)
    (hle : ∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν) : IsRankedWeight YoungDiagram.card ψ := by
  rw [isRankedWeight_iff]
  refine ⟨fun ν lam h ↦ ⟨hle _ _ h, Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
    (hle _ _ h))⟩, fun lam k ↦ (diagramsOfCard (lam.card + k)).finite_toSet.subset fun ν h ↦ ?_⟩
  have hc : lam.card ≤ ν.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (hle _ _ h.1))
  rw [Finset.mem_coe, mem_diagramsOfCard]; have hk := h.2; omega
private lemma isDualRankedWeight_of_le {K : Type*} [CommRing K]
    (ψ : YoungDiagram → YoungDiagram → K) (hle : ∀ lam μ, ψ lam μ ≠ 0 → μ ≤ lam) :
    IsDualRankedWeight YoungDiagram.card ψ := by
  rw [isDualRankedWeight_iff]
  refine ⟨fun lam μ h ↦ ⟨hle _ _ h, Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
    (hle _ _ h))⟩, fun lam k ↦ (diagramsOfCard (lam.card - k)).finite_toSet.subset fun μ h ↦ ?_⟩
  have hc : μ.card ≤ lam.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (hle _ _ h.1))
  rw [Finset.mem_coe, mem_diagramsOfCard]; have hk := h.2; omega
/-- `youngHorizWeight K` is a ranked weight with respect to `YoungDiagram.card`. -/
theorem isRankedWeight_youngHorizWeight (K : Type*) [CommRing K] :
    IsRankedWeight YoungDiagram.card (youngHorizWeight K) :=
  isRankedWeight_of_le _ fun _ _ h ↦ (interlacedBy_of_youngHorizWeight_ne_zero h).le
/-- `youngHorizWeight K` is a dual ranked weight with respect to `YoungDiagram.card`. -/
theorem isDualRankedWeight_youngHorizWeight (K : Type*) [CommRing K] :
    IsDualRankedWeight YoungDiagram.card (youngHorizWeight K) :=
  isDualRankedWeight_of_le _ fun _ _ h ↦ (interlacedBy_of_youngHorizWeight_ne_zero h).le
/-- `youngVertWeight K` is a dual ranked weight with respect to `YoungDiagram.card`. -/
theorem isDualRankedWeight_youngVertWeight (K : Type*) [CommRing K] :
    IsDualRankedWeight YoungDiagram.card (youngVertWeight K) :=
  isDualRankedWeight_of_le _ fun _ _ h ↦ (isVerticalStrip_of_youngVertWeight_ne_zero h).le

/-! ### 2. Young Operators, Step Formulas, and Projection Functional -/

/-- The Young-lattice up operator `U_{x_i}` adding horizontal strips weighted by `x_i^{|ν/lam|}`. -/
noncomputable def youngUpOp (K : Type*) {σ : Type*} [CommRing K] (i : σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetUpOp YoungDiagram.card (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) i
theorem youngUpOp_def (K : Type*) {σ : Type*} [CommRing K] (i : σ) : youngUpOp K i =
    posetUpOp YoungDiagram.card (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) i := by
  rfl
/-- The Young-lattice down operator `D_{y_j}` removing horizontal strips weighted by
`y_j^{|lam/μ|}`. -/
noncomputable def youngDownOp (K : Type*) {σ : Type*} [CommRing K] (j : σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetDownOp YoungDiagram.card (youngHorizWeight K) (isDualRankedWeight_youngHorizWeight K) j
theorem youngDownOp_def (K : Type*) {σ : Type*} [CommRing K] (j : σ) : youngDownOp K j =
    posetDownOp YoungDiagram.card (youngHorizWeight K)
      (isDualRankedWeight_youngHorizWeight K) j := by rfl
/-- The Young-lattice dual down operator `D^*_{y_j}` removing vertical strips weighted by
`y_j^{|lam/μ|}`. -/
noncomputable def youngDualDownOp (K : Type*) {σ : Type*} [CommRing K] (j : σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetDownOp YoungDiagram.card (youngVertWeight K) (isDualRankedWeight_youngVertWeight K) j
theorem youngDualDownOp_def (K : Type*) {σ : Type*} [CommRing K] (j : σ) : youngDualDownOp K j =
    posetDownOp YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) j := by rfl
/-- Iterated Young-lattice up operator `U_{xs(n-1)} ∘ ⋯ ∘ U_{xs(0)}`. -/
noncomputable def youngUpChain (K : Type*) {σ : Type*} [CommRing K] (n : ℕ) (xs : Fin n → σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetUpChain YoungDiagram.card (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) n xs
theorem youngUpChain_def (K : Type*) {σ : Type*} [CommRing K] (n : ℕ) (xs : Fin n → σ) :
    youngUpChain K n xs = posetUpChain YoungDiagram.card (youngHorizWeight K)
      (isRankedWeight_youngHorizWeight K) n xs := by rfl
/-- Iterated Young-lattice down operator `D_{ys(0)} ∘ ⋯ ∘ D_{ys(m-1)}`. -/
noncomputable def youngDownChain (K : Type*) {σ : Type*} [CommRing K] (m : ℕ) (ys : Fin m → σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetDownChain YoungDiagram.card (youngHorizWeight K)
    (isDualRankedWeight_youngHorizWeight K) m ys
theorem youngDownChain_def (K : Type*) {σ : Type*} [CommRing K] (m : ℕ) (ys : Fin m → σ) :
    youngDownChain K m ys = posetDownChain YoungDiagram.card (youngHorizWeight K)
      (isDualRankedWeight_youngHorizWeight K) m ys := by rfl
/-- Iterated Young-lattice dual down operator `D^*_{ys(0)} ∘ ⋯ ∘ D^*_{ys(m-1)}`. -/
noncomputable def youngDualDownChain (K : Type*) {σ : Type*} [CommRing K] (m : ℕ)
    (ys : Fin m → σ) :
    MvPowerSeries σ (YoungDiagram →₀ K) →ₗ[K] MvPowerSeries σ (YoungDiagram →₀ K) :=
  posetDownChain YoungDiagram.card (youngVertWeight K) (isDualRankedWeight_youngVertWeight K) m ys
theorem youngDualDownChain_def (K : Type*) {σ : Type*} [CommRing K] (m : ℕ) (ys : Fin m → σ) :
    youngDualDownChain K m ys = posetDownChain YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) m ys := by rfl

@[simp, grind =] theorem youngUpOp_seriesSMul (K : Type*) {σ : Type*} [CommRing K] (i : σ)
    (a : MvPowerSeries σ K) (F : MvPowerSeries σ (YoungDiagram →₀ K)) :
    youngUpOp K i (MvPowerSeries.seriesSMul a F) = MvPowerSeries.seriesSMul a (youngUpOp K i F) :=
  posetUpOp_seriesSMul _ _ _ i a F
@[simp, grind =] theorem youngDownOp_seriesSMul (K : Type*) {σ : Type*} [CommRing K] (j : σ)
    (a : MvPowerSeries σ K) (F : MvPowerSeries σ (YoungDiagram →₀ K)) :
    youngDownOp K j (MvPowerSeries.seriesSMul a F) =
      MvPowerSeries.seriesSMul a (youngDownOp K j F) := posetDownOp_seriesSMul _ _ _ j a F
@[simp, grind =] theorem youngDualDownOp_seriesSMul (K : Type*) {σ : Type*} [CommRing K] (j : σ)
    (a : MvPowerSeries σ K) (F : MvPowerSeries σ (YoungDiagram →₀ K)) :
    youngDualDownOp K j (MvPowerSeries.seriesSMul a F) =
      MvPowerSeries.seriesSMul a (youngDualDownOp K j F) := posetDownOp_seriesSMul _ _ _ j a F
@[simp, grind =] theorem youngUpChain_zero (K : Type*) {σ : Type*} [CommRing K] (xs : Fin 0 → σ) :
    youngUpChain K 0 xs = LinearMap.id := posetUpChain_zero _ _ _ xs
@[simp, grind =] theorem youngUpChain_succ (K : Type*) {σ : Type*} [CommRing K] (m : ℕ)
    (xs : Fin (m + 1) → σ) : youngUpChain K (m + 1) xs =
      (youngUpOp K (xs (Fin.last m))).comp (youngUpChain K m (xs ∘ Fin.castSucc)) := by
  rw [youngUpChain_def, youngUpOp_def, youngUpChain_def]; exact posetUpChain_succ _ _ _ m xs
@[simp, grind =] theorem youngDownChain_zero (K : Type*) {σ : Type*} [CommRing K]
    (ys : Fin 0 → σ) : youngDownChain K 0 ys = LinearMap.id := posetDownChain_zero _ _ _ ys
@[simp, grind =] theorem youngDownChain_succ (K : Type*) {σ : Type*} [CommRing K] (k : ℕ)
    (ys : Fin (k + 1) → σ) : youngDownChain K (k + 1) ys =
      (youngDownChain K k (ys ∘ Fin.castSucc)).comp (youngDownOp K (ys (Fin.last k))) := by
  rw [youngDownChain_def, youngDownOp_def, youngDownChain_def]; exact posetDownChain_succ _ _ _ k ys
@[simp, grind =] theorem youngDualDownChain_zero (K : Type*) {σ : Type*} [CommRing K]
    (ys : Fin 0 → σ) : youngDualDownChain K 0 ys = LinearMap.id := posetDownChain_zero _ _ _ ys
@[simp, grind =] theorem youngDualDownChain_succ (K : Type*) {σ : Type*} [CommRing K] (k : ℕ)
    (ys : Fin (k + 1) → σ) : youngDualDownChain K (k + 1) ys =
      (youngDualDownChain K k (ys ∘ Fin.castSucc)).comp
        (youngDualDownOp K (ys (Fin.last k))) := by
  rw [youngDualDownChain_def, youngDualDownOp_def, youngDualDownChain_def]
  exact posetDownChain_succ _ _ _ k ys

private lemma posetDownStep_indicator {K : Type*} [CommRing K]
    (ψPerp : YoungDiagram → YoungDiagram → K) (hψPerp : IsDualRankedWeight YoungDiagram.card ψPerp)
    (P : YoungDiagram → YoungDiagram → Prop) [∀ a b, Decidable (P a b)]
    (hP : ∀ a b, ψPerp a b = if P a b then 1 else 0) (hle : ∀ a b, P a b → b ≤ a)
    (lam : YoungDiagram) (k : ℕ) (μ : YoungDiagram)
    [Decidable (P lam μ ∧ μ.card + k = lam.card)] :
    posetDownStep YoungDiagram.card ψPerp hψPerp lam k μ =
      if P lam μ ∧ μ.card + k = lam.card then (1 : K) else 0 := by
  rw [posetDownStep_apply, hP]; by_cases hp : P lam μ
  · have : μ.card ≤ lam.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (hle _ _ hp))
    simp only [hp, ↓reduceIte, true_and]; split_ifs <;> first | rfl | omega
  · simp only [hp, ↓reduceIte, false_and, ite_self]
private lemma eq_sum_single_of_indicator {K : Type*} [CommRing K] (v : YoungDiagram →₀ K)
    (S : Finset YoungDiagram) (Q : YoungDiagram → Prop) [DecidablePred Q]
    (hv : ∀ μ, v μ = if Q μ then 1 else 0) (hS : ∀ μ, μ ∈ S ↔ Q μ) :
    v = ∑ μ ∈ S, Finsupp.single μ (1 : K) := by
  classical
  ext μ; rw [hv, Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', hS]

theorem posetUpStep_youngHorizWeight_apply (K : Type*) [CommRing K] (lam : YoungDiagram) (k : ℕ)
    (ν : YoungDiagram) [Decidable (ν.InterlacedBy lam ∧ ν.card = lam.card + k)] :
    posetUpStep YoungDiagram.card (youngHorizWeight K) (isRankedWeight_youngHorizWeight K)
      lam k ν = if ν.InterlacedBy lam ∧ ν.card = lam.card + k then (1 : K) else 0 := by
  rw [posetUpStep_apply, youngHorizWeight_def]; by_cases hi : ν.InterlacedBy lam
  · have : lam.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hi.le)
    simp only [hi, ↓reduceIte, true_and]; split_ifs <;> first | rfl | omega
  · simp only [hi, ↓reduceIte, false_and, ite_self]
theorem posetUpStep_youngHorizWeight_eq_sum (K : Type*) [CommRing K] (lam : YoungDiagram) (k : ℕ) :
    posetUpStep YoungDiagram.card (youngHorizWeight K) (isRankedWeight_youngHorizWeight K) lam k =
      ∑ ν ∈ projUpSet allPartitions lam k, Finsupp.single ν (1 : K) :=
  eq_sum_single_of_indicator _ _ _ (fun ν ↦ posetUpStep_youngHorizWeight_apply K lam k ν)
    fun _ ↦ by simp
theorem posetDownStep_youngHorizWeight_apply (K : Type*) [CommRing K] (lam : YoungDiagram) (k : ℕ)
    (μ : YoungDiagram) [Decidable (lam.InterlacedBy μ ∧ μ.card + k = lam.card)] :
    posetDownStep YoungDiagram.card (youngHorizWeight K)
      (isDualRankedWeight_youngHorizWeight K) lam k μ =
      if lam.InterlacedBy μ ∧ μ.card + k = lam.card then (1 : K) else 0 :=
  posetDownStep_indicator _ _ _ (fun a b ↦ youngHorizWeight_def K a b) (fun _ _ h ↦ h.le) lam k μ
theorem posetDownStep_youngHorizWeight_eq_sum (K : Type*) [CommRing K] (lam : YoungDiagram)
    (k : ℕ) : posetDownStep YoungDiagram.card (youngHorizWeight K)
      (isDualRankedWeight_youngHorizWeight K) lam k =
      ∑ μ ∈ projDownSet allPartitions lam k, Finsupp.single μ (1 : K) :=
  eq_sum_single_of_indicator _ _ _ (fun μ ↦ posetDownStep_youngHorizWeight_apply K lam k μ)
    fun _ ↦ by simp
theorem posetDownStep_youngVertWeight_apply (K : Type*) [CommRing K] (lam : YoungDiagram) (k : ℕ)
    (μ : YoungDiagram) [Decidable (lam.IsVerticalStrip μ ∧ μ.card + k = lam.card)] :
    posetDownStep YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) lam k μ =
      if lam.IsVerticalStrip μ ∧ μ.card + k = lam.card then (1 : K) else 0 :=
  posetDownStep_indicator _ _ _ (fun a b ↦ youngVertWeight_def K a b) (fun _ _ h ↦ h.le) lam k μ
theorem posetDownStep_youngVertWeight_eq_sum (K : Type*) [CommRing K] (lam : YoungDiagram)
    (k : ℕ) : posetDownStep YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) lam k =
      ∑ μ ∈ projDualDownSet allPartitions lam k, Finsupp.single μ (1 : K) :=
  eq_sum_single_of_indicator _ _ _ (fun μ ↦ posetDownStep_youngVertWeight_apply K lam k μ)
    fun _ ↦ by simp [mem_projDualDownSet]

private lemma coeff_posetInner_single_step {K σ : Type*} [CommRing K]
    (F : MvPowerSeries σ (YoungDiagram →₀ K)) (i : σ) (step : ℕ → YoungDiagram →₀ K)
    (ρ : YoungDiagram) (e : σ →₀ ℕ) (P : Prop) [Decidable (e = Finsupp.single i (e i) ∧ P)]
    (hF : ∀ [DecidableEq σ] d, MvPowerSeries.moduleCoeff K d F =
      if d = Finsupp.single i (d i) then step (d i) else 0)
    (hstep : ∀ d : Decidable P, step (e i) ρ = @ite K P d (1 : K) 0) :
    MvPowerSeries.coeff e (posetInner F ρ) = if e = Finsupp.single i (e i) ∧ P then 1 else 0 := by
  classical
  rw [coeff_posetInner, hF]
  split_ifs with h1 h2 h2
  · rw [hstep (Classical.propDecidable P), ite_eq_left_iff.mpr fun hn ↦ absurd h2.2 hn]
  · rw [hstep (Classical.propDecidable P), ite_eq_right_iff.mpr fun hp ↦ absurd ⟨h1, hp⟩ h2]
  · exact absurd h2.1 h1
  · rfl
theorem coeff_posetInner_youngUpOp_posetBasis (K : Type*) {σ : Type*} [CommRing K]
    (i : σ) (lam ν : YoungDiagram) (e : σ →₀ ℕ)
    [Decidable (e = Finsupp.single i (e i) ∧ ν.InterlacedBy lam ∧ ν.card = lam.card + e i)] :
    MvPowerSeries.coeff e (posetInner (youngUpOp K i (posetBasis lam)) ν) =
      if e = Finsupp.single i (e i) ∧ ν.InterlacedBy lam ∧ ν.card = lam.card + e i
      then (1 : K) else 0 := by
  rw [youngUpOp_def, posetUpOp_posetBasis]
  exact coeff_posetInner_single_step _ i _ ν e _ (fun d ↦ moduleCoeff_posetUpOnBasis _ _ _ i lam d)
    fun _ ↦ posetUpStep_youngHorizWeight_apply K lam (e i) ν
theorem coeff_posetInner_youngDownOp_posetBasis (K : Type*) {σ : Type*} [CommRing K]
    (j : σ) (lam μ : YoungDiagram) (e : σ →₀ ℕ)
    [Decidable (e = Finsupp.single j (e j) ∧ lam.InterlacedBy μ ∧ μ.card + e j = lam.card)] :
    MvPowerSeries.coeff e (posetInner (youngDownOp K j (posetBasis lam)) μ) =
      if e = Finsupp.single j (e j) ∧ lam.InterlacedBy μ ∧ μ.card + e j = lam.card
      then (1 : K) else 0 := by
  rw [youngDownOp_def, posetDownOp_posetBasis]
  exact coeff_posetInner_single_step _ j _ μ e _
    (fun d ↦ moduleCoeff_posetDownOnBasis _ _ _ j lam d)
    fun _ ↦ posetDownStep_youngHorizWeight_apply K lam (e j) μ
theorem coeff_posetInner_youngDualDownOp_posetBasis (K : Type*) {σ : Type*} [CommRing K]
    (j : σ) (lam μ : YoungDiagram) (e : σ →₀ ℕ)
    [Decidable (e = Finsupp.single j (e j) ∧ lam.IsVerticalStrip μ ∧ μ.card + e j = lam.card)] :
    MvPowerSeries.coeff e (posetInner (youngDualDownOp K j (posetBasis lam)) μ) =
      if e = Finsupp.single j (e j) ∧ lam.IsVerticalStrip μ ∧ μ.card + e j = lam.card
      then (1 : K) else 0 := by
  rw [youngDualDownOp_def, posetDownOp_posetBasis]
  exact coeff_posetInner_single_step _ j _ μ e _
    (fun d ↦ moduleCoeff_posetDownOnBasis _ _ _ j lam d)
    fun _ ↦ posetDownStep_youngVertWeight_apply K lam (e j) μ

/-- The projection linear functional `π_X(μ) = ∑_{lam ∈ X} ⟨μ, lam⟩` on `YoungDiagram →₀ K`. -/
noncomputable def youngProj (K : Type*) [CommRing K] (X : Set YoungDiagram) :
    (YoungDiagram →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun lam ↦ @ite _ (lam ∈ X) (Classical.propDecidable _) (1 : K) 0)
theorem youngProj_def (K : Type*) [CommRing K] (X : Set YoungDiagram) : youngProj K X =
    Finsupp.linearCombination K
      (fun lam ↦ @ite _ (lam ∈ X) (Classical.propDecidable _) (1 : K) 0) := by rfl
@[simp, grind =] theorem youngProj_single (K : Type*) [CommRing K] (X : Set YoungDiagram)
    (lam : YoungDiagram) [Decidable (lam ∈ X)] :
    youngProj K X (Finsupp.single lam 1) = if lam ∈ X then (1 : K) else 0 := by
  rw [youngProj_def, Finsupp.linearCombination_single, one_smul]
  exact congrArg (fun d ↦ @ite K (lam ∈ X) d 1 0) (Subsingleton.elim _ _)
theorem youngProj_apply (K : Type*) [CommRing K] (X : Set YoungDiagram)
    [DecidablePred (· ∈ X)] (v : YoungDiagram →₀ K) :
    youngProj K X v = ∑ lam ∈ v.support, if lam ∈ X then v lam else 0 := by
  rw [youngProj_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [smul_eq_mul]; split_ifs <;> simp

/-! ### 3. Schur & Skew-Schur Operator Formulas `(12)–(14)` and `(2)–(4)` -/

private noncomputable def dropLast {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective (n := n)).injOn
private lemma dropLast_apply {n : ℕ} (e : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    dropLast e i = e i.castSucc := Finsupp.comapDomain_apply _ _ _ _
private lemma mapDomain_castSucc_last {n : ℕ} (q : Fin n →₀ ℕ) :
    Finsupp.mapDomain Fin.castSucc q (Fin.last n) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi
private lemma dropLast_mapDomain {n : ℕ} (q : Fin n →₀ ℕ) :
    dropLast (Finsupp.mapDomain Fin.castSucc q) = q :=
  Finsupp.ext fun i ↦ (dropLast_apply _ i).trans
    (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective (n := n)) _ _)
private lemma mapDomain_castSucc_add_single_last {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    Finsupp.mapDomain Fin.castSucc (dropLast e) + Finsupp.single (Fin.last n) (e (Fin.last n)) =
      e :=
  Finsupp.ext (Fin.lastCases
    (by rw [Finsupp.add_apply, mapDomain_castSucc_last, zero_add, Finsupp.single_eq_same])
    fun i ↦ by rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective
      (Fin.castSucc_injective (n := n)), dropLast_apply,
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero])
private lemma add_castSucc_single_last_eq {n : ℕ} {e p q : Fin (n + 1) →₀ ℕ}
    (hpq : p + q = e) (hp : p (Fin.last n) = 0)
    (hq : q = Finsupp.single (Fin.last n) (q (Fin.last n))) :
    p = Finsupp.mapDomain Fin.castSucc (dropLast e) ∧
      q = Finsupp.single (Fin.last n) (e (Fin.last n)) := by
  have hql : q (Fin.last n) = e (Fin.last n) := by
    have h := congrArg (· (Fin.last n)) hpq; rwa [Finsupp.add_apply, hp, zero_add] at h
  refine ⟨Finsupp.ext (Fin.lastCases (hp.trans (mapDomain_castSucc_last _).symm) fun i ↦ ?_),
    hql ▸ hq⟩
  have h := congrArg (· i.castSucc) hpq
  rw [Finsupp.add_apply, hq, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero] at h
  rw [h, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective (n := n)), dropLast_apply]
private lemma moduleCoeff_renameModuleSeries_castSucc {P K : Type*} [CommRing K] {n : ℕ}
    (H : MvPowerSeries (Fin n) (P →₀ K)) (d : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.moduleCoeff K d (renameModuleSeries (K := K) Fin.castSucc H) =
      if d (Fin.last n) = 0 then MvPowerSeries.moduleCoeff K (dropLast d) H else 0 := by
  classical
  rw [moduleCoeff_renameModuleSeries]; split_ifs with hd
  · have hmap : Finsupp.mapDomain Fin.castSucc (dropLast d) = d := by
      have h := mapDomain_castSucc_add_single_last d; rwa [hd, Finsupp.single_zero, add_zero] at h
    exact Finset.sum_eq_single (dropLast d) (fun q hq hne ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hq
      exact absurd (Finsupp.mapDomain_injective (Fin.castSucc_injective (n := n))
        (hq.trans hmap.symm)) hne) fun hn ↦ by simp [hmap] at hn
  · refine Finset.sum_eq_zero fun q hq ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hq
    exact absurd (hq ▸ mapDomain_castSucc_last q) hd
private lemma sum_antidiagonal_castSucc_single_last {K : Type*} [CommRing K] {n : ℕ}
    (e : Fin (n + 1) →₀ ℕ) (f : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) → K)
    (h1 : ∀ p₁ p₂, p₁ (Fin.last n) ≠ 0 → f (p₁, p₂) = 0)
    (h2 : ∀ p₁ p₂, p₂ ≠ Finsupp.single (Fin.last n) (p₂ (Fin.last n)) → f (p₁, p₂) = 0) :
    (∑ p ∈ Finset.antidiagonal e, f p) =
      f (Finsupp.mapDomain Fin.castSucc (dropLast e),
        Finsupp.single (Fin.last n) (e (Fin.last n))) := by
  refine Finset.sum_eq_single (Finsupp.mapDomain Fin.castSucc (dropLast e),
    Finsupp.single (Fin.last n) (e (Fin.last n))) (fun ⟨p₁, p₂⟩ hp hne ↦ ?_) fun hn ↦
    absurd (Finset.mem_antidiagonal.mpr (mapDomain_castSucc_add_single_last e)) hn
  by_cases hp1 : p₁ (Fin.last n) = 0
  · by_cases hp2 : p₂ = Finsupp.single (Fin.last n) (p₂ (Fin.last n))
    · obtain ⟨rfl, rfl⟩ := add_castSucc_single_last_eq (Finset.mem_antidiagonal.mp hp) hp1 hp2
      exact absurd rfl hne
    · exact h2 p₁ p₂ hp2
  · exact h1 p₁ p₂ hp1
private lemma sum_antidiagonal_single_last_castSucc {K : Type*} [CommRing K] {n : ℕ}
    (e : Fin (n + 1) →₀ ℕ) (f : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) → K)
    (h1 : ∀ p₁ p₂, p₁ ≠ Finsupp.single (Fin.last n) (p₁ (Fin.last n)) → f (p₁, p₂) = 0)
    (h2 : ∀ p₁ p₂, p₂ (Fin.last n) ≠ 0 → f (p₁, p₂) = 0) :
    (∑ p ∈ Finset.antidiagonal e, f p) =
      f (Finsupp.single (Fin.last n) (e (Fin.last n)),
        Finsupp.mapDomain Fin.castSucc (dropLast e)) := by
  refine Finset.sum_eq_single (Finsupp.single (Fin.last n) (e (Fin.last n)),
    Finsupp.mapDomain Fin.castSucc (dropLast e)) (fun ⟨p₁, p₂⟩ hp hne ↦ ?_) fun hn ↦
    absurd (Finset.mem_antidiagonal.mpr
      ((add_comm _ _).trans (mapDomain_castSucc_add_single_last e))) hn
  by_cases hp1 : p₁ = Finsupp.single (Fin.last n) (p₁ (Fin.last n))
  · by_cases hp2 : p₂ (Fin.last n) = 0
    · obtain ⟨rfl, rfl⟩ := add_castSucc_single_last_eq
        ((add_comm p₂ p₁).trans (Finset.mem_antidiagonal.mp hp)) hp2 hp1
      exact absurd rfl hne
    · exact h2 p₁ p₂ hp2
  · exact h1 p₁ p₂ hp1

private lemma coeff_posetSkewSeries_succ {P K : Type*} [PartialOrder P] [CommRing K]
    (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ) (n : ℕ)
    (lam μ : P) (e : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (posetSkewSeries rk ψ hψ (n + 1) lam μ) =
      (Finsupp.linearCombination K (fun ν ↦ posetUpStep rk ψ hψ ν (e (Fin.last n)))
        (MvPowerSeries.moduleCoeff K (dropLast e)
          (posetUpChain rk ψ hψ n id (posetBasis μ)))) lam := by
  classical
  rw [posetSkewSeries_def, posetUpChain_succ, LinearMap.comp_apply, posetUpOp_def,
    coeff_posetInner, MvPowerSeries.moduleCoeff_liftSeriesLinear]
  have hcast : posetUpChain rk ψ hψ n (id ∘ Fin.castSucc) (posetBasis μ) =
      renameModuleSeries (K := K) Fin.castSucc (posetUpChain rk ψ hψ n id (posetBasis μ)) := by
    rw [renameModuleSeries_posetUpChain, renameModuleSeries_posetBasis]; rfl
  rw [hcast, Finset.sum_apply']
  refine (sum_antidiagonal_castSucc_single_last (K := K) e _ ?_ ?_).trans ?_
  · intro p₁ p₂ hp₁; simp [moduleCoeff_renameModuleSeries_castSucc, hp₁]
  · intro p₁ p₂ hp₂
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [map_smul, moduleCoeff_posetUpOnBasis]; simp [hp₂]
  · simp [moduleCoeff_renameModuleSeries_castSucc, mapDomain_castSucc_last, dropLast_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply', map_smul,
      moduleCoeff_posetUpOnBasis]

private lemma coeff_posetDualSkewSeries_succ {P K : Type*} [PartialOrder P] [CommRing K]
    (rk : P → ℕ) (ψPerp : P → P → K) (hψPerp : IsDualRankedWeight rk ψPerp) (n : ℕ)
    (lam μ : P) (e : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (posetDualSkewSeries rk ψPerp hψPerp (n + 1) lam μ) =
      (Finsupp.linearCombination K (fun ν ↦ MvPowerSeries.moduleCoeff K (dropLast e)
          (posetDownChain rk ψPerp hψPerp n id (posetBasis ν)))
        (posetDownStep rk ψPerp hψPerp lam (e (Fin.last n)))) μ := by
  classical
  rw [posetDualSkewSeries_def, posetDownChain_succ, LinearMap.comp_apply, posetDownOp_posetBasis,
    posetDownChain_eq_liftSeriesLinear, coeff_posetInner,
    MvPowerSeries.moduleCoeff_liftSeriesLinear]
  have hcast : ∀ ν, posetDownChain rk ψPerp hψPerp n Fin.castSucc (posetBasis ν) =
      renameModuleSeries (K := K) Fin.castSucc
        (posetDownChain rk ψPerp hψPerp n id (posetBasis ν)) := fun ν ↦ by
    change posetDownChain rk ψPerp hψPerp n (id ∘ Fin.castSucc) (posetBasis ν) = _
    rw [renameModuleSeries_posetDownChain, renameModuleSeries_posetBasis]; rfl
  simp_rw [show id ∘ Fin.castSucc = (Fin.castSucc : Fin n → Fin (n + 1)) from rfl, hcast]
  rw [Finset.sum_apply']
  refine (sum_antidiagonal_single_last_castSucc (K := K) e _ ?_ ?_).trans ?_
  · intro p₁ p₂ hp₁
    simp [moduleCoeff_posetDownOnBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hp₁]
  · intro p₁ p₂ hp₂
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [map_smul, moduleCoeff_renameModuleSeries_castSucc]; simp [hp₂]
  · simp [moduleCoeff_posetDownOnBasis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_apply', apply_ite, map_zero, map_smul, moduleCoeff_renameModuleSeries_castSucc,
      mapDomain_castSucc_last, dropLast_mapDomain]

private lemma posetDualSkewSeries_eq_posetSkewSeries {P K : Type*} [PartialOrder P] [CommRing K]
    (rk : P → ℕ) (ψ : P → P → K) (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψ) :
    ∀ (m : ℕ) (lam μ : P),
      posetDualSkewSeries rk ψ hψPerp m lam μ = posetSkewSeries rk ψ hψ m lam μ
  | 0, lam, μ => by classical rw [posetDualSkewSeries_zero, posetSkewSeries_zero]; simp [eq_comm]
  | m + 1, lam, μ => by
      classical
      ext e; rw [coeff_posetDualSkewSeries_succ, coeff_posetSkewSeries_succ]
      set v := MvPowerSeries.moduleCoeff K (dropLast e) (posetUpChain rk ψ hψ m id (posetBasis μ))
      set g := posetDownStep rk ψ hψPerp lam (e (Fin.last m))
      have hih : ∀ ν, MvPowerSeries.moduleCoeff K (dropLast e)
          (posetDownChain rk ψ hψPerp m id (posetBasis ν)) μ = v ν := fun ν ↦ by
        simpa [posetDualSkewSeries_def, posetSkewSeries_def, coeff_posetInner] using
          congrArg (MvPowerSeries.coeff (dropLast e))
            (posetDualSkewSeries_eq_posetSkewSeries rk ψ hψ hψPerp m ν μ)
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
        Finsupp.smul_apply, smul_eq_mul, hih]
      simp_rw [show ∀ ν, posetUpStep rk ψ hψ ν (e (Fin.last m)) lam = g ν from fun ν ↦ by
        rw [posetUpStep_apply, posetDownStep_apply]]
      refine (Finset.sum_subset (Finset.subset_union_left (s₁ := g.support) (s₂ := v.support))
        fun ν _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]).trans ?_
      exact (Finset.sum_subset (Finset.subset_union_right (s₁ := g.support) (s₂ := v.support))
        fun ν _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]).symm.trans
        (Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _)

private lemma boundedSkewSSYT_subtype_heq {n : ℕ} {e : Fin n →₀ ℕ} {μ a₁ a₂ : YoungDiagram}
    (ha : a₁ = a₂) {S₁ : TauCeti.BoundedSkewSSYT n μ a₁} {S₂ : TauCeti.BoundedSkewSSYT n μ a₂}
    (hS : S₁ ≍ S₂) {p₁ : S₁.weight = e} {p₂ : S₂.weight = e} :
    (⟨S₁, p₁⟩ : {S : TauCeti.BoundedSkewSSYT n μ a₁ // S.weight = e}) ≍
      (⟨S₂, p₂⟩ : {S : TauCeti.BoundedSkewSSYT n μ a₂ // S.weight = e}) := by
  subst ha; cases eq_of_heq hS; rfl

/-- Skew-Schur polynomial formula `(12)` in `MvPowerSeries (Fin n) K`. -/
theorem skewSchurPoly_eq_posetSkewSeries (n : ℕ) (K : Type*) [CommRing K] (μ lam : YoungDiagram) :
    (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) =
      posetSkewSeries YoungDiagram.card (youngHorizWeight K)
        (isRankedWeight_youngHorizWeight K) n lam μ := by
  induction n generalizing lam with
  | zero =>
      classical
      rw [posetSkewSeries_zero]; by_cases hml : μ = lam
      · subst hml; simp
      · have hzero : TauCeti.skewSchurPoly 0 K μ lam = 0 := by
          by_cases hle : μ ≤ lam
          · obtain ⟨_, hc⟩ := Finset.nonempty_iff_ne_empty.mpr fun he ↦ hml (le_antisymm hle
              (YoungDiagram.cells_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp he)))
            rw [TauCeti.skewSchurPoly_eq_sum]
            exact Finset.sum_eq_zero fun T _ ↦ absurd (T.entry_lt hc) (Nat.not_lt_zero _)
          · exact TauCeti.skewSchurPoly_eq_zero_of_not_le hle
        rw [hzero, ite_eq_right_iff.mpr fun h ↦ absurd h hml, map_zero, MvPolynomial.coe_zero]
  | succ n ih =>
      classical
      ext e; rw [MvPolynomial.coeff_coe, TauCeti.coeff_skewSchurPoly, coeff_posetSkewSeries_succ]
      let eStep := YoungDiagram.boundedSkewSSYTStepEquiv n μ lam
      have heq : {T : TauCeti.BoundedSkewSSYT (n + 1) μ lam // T.weight = e} ≃
          Σ ν : {ν : YoungDiagram // ν ∈ downSet lam lam (e (Fin.last n))},
            {S : TauCeti.BoundedSkewSSYT n μ ν.1 // S.weight = dropLast e} :=
        { toFun := fun ⟨T, hT⟩ ↦ ⟨⟨(eStep T).1.1, by
            have hle : (eStep T).1.1.card ≤ lam.card :=
              Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (eStep T).1.2.2.le)
            have hl : lam.card - (eStep T).1.1.card = e (Fin.last n) := by
              rw [← hT, YoungDiagram.weight_last_boundedSkewSSYTStepEquiv,
                ← YoungDiagram.fst_boundedSkewSSYTStepEquiv_val]
            rw [mem_downSet, inf_idem]; exact ⟨(eStep T).1.2.2, (eStep T).1.2.2, by omega⟩⟩,
            ⟨(eStep T).2, Finsupp.ext fun i ↦ by
              rw [dropLast_apply, ← congrArg (· i.castSucc) hT,
                YoungDiagram.weight_castSucc_boundedSkewSSYTStepEquiv]⟩⟩
          invFun := fun ⟨ν, S, hS⟩ ↦
            ⟨eStep.symm ⟨⟨ν.1, S.1.le, (mem_downSet.mp ν.2).1⟩, S⟩, Finsupp.ext (Fin.lastCases (by
              have hm := mem_downSet.mp ν.2; rw [inf_idem] at hm
              have hle : ν.1.card ≤ lam.card :=
                Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hm.1.le)
              rw [YoungDiagram.weight_last_boundedSkewSSYTStepEquiv,
                ← YoungDiagram.fst_boundedSkewSSYTStepEquiv_val, Equiv.apply_symm_apply]
              dsimp only; omega) fun i ↦ by
              rw [YoungDiagram.weight_castSucc_boundedSkewSSYTStepEquiv, Equiv.apply_symm_apply,
                hS, dropLast_apply])⟩
          left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (eStep.symm_apply_apply T)
          right_inv := fun ⟨ν, S, _⟩ ↦ by
            have hs := eStep.apply_symm_apply ⟨⟨ν.1, S.1.le, (mem_downSet.mp ν.2).1⟩, S⟩
            exact Sigma.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hs))
              (boundedSkewSSYT_subtype_heq (congrArg (fun p ↦ p.1.1) hs)
                (Sigma.ext_iff.mp hs).2) }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma,
        Finset.sum_coe_sort (downSet lam lam (e (Fin.last n))) (fun ν ↦
          Fintype.card {S : TauCeti.BoundedSkewSSYT n μ ν // S.weight = dropLast e}), Nat.cast_sum]
      simp only [← Nat.card_eq_fintype_card, ← TauCeti.coeff_skewSchurPoly,
        ← MvPolynomial.coeff_coe, ih, posetSkewSeries_def, coeff_posetInner,
        Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply', Finsupp.smul_apply,
        smul_eq_mul]
      have hstep : ∀ ν, posetUpStep YoungDiagram.card (youngHorizWeight K)
          (isRankedWeight_youngHorizWeight K) ν (e (Fin.last n)) lam =
          if ν ∈ downSet lam lam (e (Fin.last n)) then (1 : K) else 0 := fun ν ↦ by
        rw [posetUpStep_youngHorizWeight_apply]
        by_cases hmem : ν ∈ downSet lam lam (e (Fin.last n))
        · have hm := mem_downSet.mp hmem; rw [inf_idem] at hm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm.1, by omega⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (mem_downSet.mpr (by
            rw [inf_idem]; exact ⟨h.1, h.1, by
              have hc : ν.card ≤ lam.card :=
                Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h.1.le)
              omega⟩)) hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      simp_rw [hstep, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      exact (Finset.sum_subset Finset.inter_subset_right fun ν hν hn ↦
        Finsupp.notMem_support_iff.mp fun hs ↦ hn (Finset.mem_inter.mpr ⟨hs, hν⟩)).symm

/-- Skew-Schur polynomial formula `(12)` in `MvPolynomial (Fin n) K`. -/
theorem skewSchurPoly_eq_posetSkewPoly (n : ℕ) (K : Type*) [CommRing K] (μ lam : YoungDiagram) :
    TauCeti.skewSchurPoly n K μ lam =
      posetSkewPoly YoungDiagram.card (youngHorizWeight K)
        (isRankedWeight_youngHorizWeight K) n lam μ := by
  apply MvPolynomial.coe_injective (R := K)
  rw [coe_posetSkewPoly, skewSchurPoly_eq_posetSkewSeries]

/-- Skew-Schur polynomial formula `(13)` in `MvPowerSeries (Fin m) K`. -/
theorem skewSchurPoly_eq_posetDualSkewSeries (m : ℕ) (K : Type*) [CommRing K]
    (μ lam : YoungDiagram) :
    (TauCeti.skewSchurPoly m K μ lam : MvPowerSeries (Fin m) K) =
      posetDualSkewSeries YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) m lam μ :=
  (skewSchurPoly_eq_posetSkewSeries m K μ lam).trans
    (posetDualSkewSeries_eq_posetSkewSeries YoungDiagram.card (youngHorizWeight K)
      (isRankedWeight_youngHorizWeight K) (isDualRankedWeight_youngHorizWeight K) m lam μ).symm

/-- Skew-Schur polynomial formula `(13)` in `MvPolynomial (Fin m) K`. -/
theorem skewSchurPoly_eq_posetDualSkewPoly (m : ℕ) (K : Type*) [CommRing K]
    (μ lam : YoungDiagram) :
    TauCeti.skewSchurPoly m K μ lam =
      posetDualSkewPoly YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) m lam μ := by
  apply MvPolynomial.coe_injective (R := K)
  rw [coe_posetDualSkewPoly, skewSchurPoly_eq_posetDualSkewSeries]

/-- Involution lifting partition conjugation to `YoungDiagram →₀ K`. -/
noncomputable def youngTransposeLinear (K : Type*) [CommRing K] :
    (YoungDiagram →₀ K) ≃ₗ[K] (YoungDiagram →₀ K) :=
  let invol (v : YoungDiagram →₀ K) :
      Finsupp.lmapDomain K K YoungDiagram.transpose
        (Finsupp.lmapDomain K K YoungDiagram.transpose v) = v := by
    ext lam; change (Finsupp.mapDomain YoungDiagram.transpose
      (Finsupp.mapDomain YoungDiagram.transpose v)) lam = v lam
    rw [← Finsupp.mapDomain_comp, show YoungDiagram.transpose ∘ YoungDiagram.transpose = id from
      funext YoungDiagram.transpose_transpose, Finsupp.mapDomain_id]
  { toLinearMap := Finsupp.lmapDomain K K YoungDiagram.transpose
    invFun := Finsupp.lmapDomain K K YoungDiagram.transpose
    left_inv := invol, right_inv := invol }
theorem youngTransposeLinear_single {K : Type*} [CommRing K] (lam : YoungDiagram) (c : K) :
    youngTransposeLinear K (Finsupp.single lam c) = Finsupp.single lam.transpose c := by
  change Finsupp.lmapDomain K K YoungDiagram.transpose (Finsupp.single lam c) = _
  simp [Finsupp.lmapDomain_apply]
theorem youngTransposeLinear_apply {K : Type*} [CommRing K] (v : YoungDiagram →₀ K)
    (lam : YoungDiagram) : youngTransposeLinear K v lam = v lam.transpose := by
  change Finsupp.mapDomain YoungDiagram.transpose v lam = _
  conv_lhs => rw [← YoungDiagram.transpose_transpose lam]
  exact Finsupp.mapDomain_apply_of_injective (fun a b h ↦ by
    rw [← YoungDiagram.transpose_transpose a, h, YoungDiagram.transpose_transpose]) v lam.transpose
theorem liftTranspose_comp_youngDualDownOp {K σ : Type*} [CommRing K] (j : σ) :
    (MvPowerSeries.liftLinear (youngTransposeLinear K).toLinearMap).comp (youngDualDownOp K j) =
      (youngDownOp K j).comp (MvPowerSeries.liftLinear (youngTransposeLinear K).toLinearMap) := by
  classical
  rw [youngDualDownOp_def, youngDownOp_def, posetDownOp_def, posetDownOp_def,
    MvPowerSeries.liftLinear_comp_liftSeriesLinear, MvPowerSeries.liftSeriesLinear_comp_liftLinear]
  refine liftSeriesLinear_posetBasis_ext fun lam ↦ ?_
  simp only [posetBasis_def, MvPowerSeries.liftSeriesLinear_moduleSingle_zero,
    LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearEquiv.coe_toLinearMap, youngTransposeLinear_single]
  refine MvPowerSeries.ext_moduleCoeff K fun e ↦ ?_
  rw [MvPowerSeries.moduleCoeff_liftLinear, moduleCoeff_posetDownOnBasis,
    moduleCoeff_posetDownOnBasis]
  split_ifs with he
  · ext μ; rw [LinearEquiv.coe_coe, youngTransposeLinear_apply, posetDownStep_apply,
      posetDownStep_apply]
    simp only [YoungDiagram.card_transpose, youngVertWeight_eq_youngHorizWeight_transpose,
      YoungDiagram.transpose_transpose]
  · exact map_zero _
private lemma liftTranspose_youngDualDownChain {K σ : Type*} [CommRing K] :
    ∀ (m : ℕ) (ys : Fin m → σ) (F : MvPowerSeries σ (YoungDiagram →₀ K)),
      MvPowerSeries.liftLinear (youngTransposeLinear K).toLinearMap (youngDualDownChain K m ys F) =
        youngDownChain K m ys (MvPowerSeries.liftLinear (youngTransposeLinear K).toLinearMap F)
  | 0, _, _ => by simp only [youngDualDownChain_zero, youngDownChain_zero, LinearMap.id_apply]
  | k + 1, ys, F => by
      simp only [youngDualDownChain_succ, youngDownChain_succ, LinearMap.comp_apply,
        liftTranspose_youngDualDownChain k]
      exact congrArg (youngDownChain K k (ys ∘ Fin.castSucc)) (LinearMap.congr_fun
        (liftTranspose_comp_youngDualDownOp (K := K) (σ := σ) (ys (Fin.last k))) F)
private lemma posetDualSkewSeries_youngVertWeight_eq_transpose (m : ℕ) (K : Type*) [CommRing K]
    (lam μ : YoungDiagram) :
    posetDualSkewSeries YoungDiagram.card (youngVertWeight K)
      (isDualRankedWeight_youngVertWeight K) m lam μ =
      posetDualSkewSeries YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) m lam.transpose μ.transpose := by
  ext e
  rw [posetDualSkewSeries_def, posetDualSkewSeries_def, coeff_posetInner, coeff_posetInner,
    ← youngDualDownChain_def, ← youngDownChain_def]
  have h := congrArg (fun F ↦ (MvPowerSeries.moduleCoeff K e F) μ.transpose)
    (liftTranspose_youngDualDownChain m id (posetBasis (K := K) (σ := Fin m) lam))
  simpa [posetBasis_def, youngTransposeLinear_single, MvPowerSeries.moduleCoeff_liftLinear,
    youngTransposeLinear_apply] using h

/-- Conjugate skew-Schur polynomial formula `(14)` in `MvPowerSeries (Fin m) K`. -/
theorem skewSchurPoly_transpose_eq_posetDualSkewSeries (m : ℕ) (K : Type*) [CommRing K]
    (μ lam : YoungDiagram) :
    (TauCeti.skewSchurPoly m K μ.transpose lam.transpose : MvPowerSeries (Fin m) K) =
      posetDualSkewSeries YoungDiagram.card (youngVertWeight K)
        (isDualRankedWeight_youngVertWeight K) m lam μ :=
  (skewSchurPoly_eq_posetDualSkewSeries m K μ.transpose lam.transpose).trans
    (posetDualSkewSeries_youngVertWeight_eq_transpose m K lam μ).symm
/-- Conjugate skew-Schur polynomial formula `(14)` in `MvPolynomial (Fin m) K`. -/
theorem skewSchurPoly_transpose_eq_posetDualSkewPoly (m : ℕ) (K : Type*) [CommRing K]
    (μ lam : YoungDiagram) :
    TauCeti.skewSchurPoly m K μ.transpose lam.transpose =
      posetDualSkewPoly YoungDiagram.card (youngVertWeight K)
        (isDualRankedWeight_youngVertWeight K) m lam μ := by
  apply MvPolynomial.coe_injective (R := K)
  rw [coe_posetDualSkewPoly, skewSchurPoly_transpose_eq_posetDualSkewSeries]
/-- Straight Schur polynomial formula `(2)` in `MvPowerSeries (Fin n) K`. -/
theorem diagramSchurPoly_eq_posetSkewSeries (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) :
    (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      posetSkewSeries YoungDiagram.card (youngHorizWeight K)
        (isRankedWeight_youngHorizWeight K) n lam ⊥ := by
  rw [← TauCeti.skewSchurPoly_bot]; exact skewSchurPoly_eq_posetSkewSeries n K ⊥ lam
/-- Straight Schur polynomial formula `(2)` in `MvPolynomial (Fin n) K`. -/
theorem diagramSchurPoly_eq_posetSkewPoly (n : ℕ) (K : Type*) [CommRing K] (lam : YoungDiagram) :
    TauCeti.diagramSchurPoly n K lam =
      posetSkewPoly YoungDiagram.card (youngHorizWeight K)
        (isRankedWeight_youngHorizWeight K) n lam ⊥ := by
  rw [← TauCeti.skewSchurPoly_bot]; exact skewSchurPoly_eq_posetSkewPoly n K ⊥ lam
/-- Straight Schur polynomial formula `(3)` in `MvPowerSeries (Fin m) K`. -/
theorem diagramSchurPoly_eq_posetDualSkewSeries (m : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) :
    (TauCeti.diagramSchurPoly m K lam : MvPowerSeries (Fin m) K) =
      posetDualSkewSeries YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) m lam ⊥ := by
  rw [← TauCeti.skewSchurPoly_bot]; exact skewSchurPoly_eq_posetDualSkewSeries m K ⊥ lam
/-- Straight Schur polynomial formula `(3)` in `MvPolynomial (Fin m) K`. -/
theorem diagramSchurPoly_eq_posetDualSkewPoly (m : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) :
    TauCeti.diagramSchurPoly m K lam =
      posetDualSkewPoly YoungDiagram.card (youngHorizWeight K)
        (isDualRankedWeight_youngHorizWeight K) m lam ⊥ := by
  rw [← TauCeti.skewSchurPoly_bot]; exact skewSchurPoly_eq_posetDualSkewPoly m K ⊥ lam
/-- Conjugate straight Schur polynomial formula `(4)` in `MvPowerSeries (Fin m) K`. -/
theorem diagramSchurPoly_transpose_eq_posetDualSkewSeries (m : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) :
    (TauCeti.diagramSchurPoly m K lam.transpose : MvPowerSeries (Fin m) K) =
      posetDualSkewSeries YoungDiagram.card (youngVertWeight K)
        (isDualRankedWeight_youngVertWeight K) m lam ⊥ := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  rw [← TauCeti.skewSchurPoly_bot, ← hbot]
  exact skewSchurPoly_transpose_eq_posetDualSkewSeries m K ⊥ lam
/-- Conjugate straight Schur polynomial formula `(4)` in `MvPolynomial (Fin m) K`. -/
theorem diagramSchurPoly_transpose_eq_posetDualSkewPoly (m : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) :
    TauCeti.diagramSchurPoly m K lam.transpose =
      posetDualSkewPoly YoungDiagram.card (youngVertWeight K)
        (isDualRankedWeight_youngVertWeight K) m lam ⊥ := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  rw [← TauCeti.skewSchurPoly_bot, ← hbot]
  exact skewSchurPoly_transpose_eq_posetDualSkewPoly m K ⊥ lam

end Papers.arxiv_2404_04014
