module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Ş. İlker Birbil, Dick den
   Hertog, "Counterfactual Explanations for Linear Optimization", arXiv:2405.15431 (v1),
   https://arxiv.org/abs/2405.15431. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15431.Defs
public import Papers.arxiv_2405_15431.RelativeCE
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Convex.Function

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Tractable Relative Counterfactual Explanations, Feasibility Tests, and the Reduced Diet Model

Formalization of the convex and linearly representable special cases of `RCEP`, the LP-based
feasibility tests, the reduced diet problem example, and the `WCEP ≤ SCEP` optimal-value
inequality from `arXiv:2405.15431v1`, under standard Lean axioms.

## Main declarations

- `convex_rcepFeasible_of_fixedCols`, `convexOn_rcep_of_fixedCols`: fixed-column convexity in
  original `(c, A, b, x)` coordinates.
- `convexOn_realPerspective_closedCone`,
  `exists_rcepFeasible_with_homog_of_rcepTransformedFeasible`: closed-cone perspective convexity
  and exact homogenization lifting.
- `singleColEpiHCol`, `singleColEpiH`, `convex_singleColEpi_rcepTransformedFeasible`,
  `convexOn_singleColEpi_obj`, `rcep_singleCol_le_iff_exists_epi`,
  `rcep_singleCol_sInf_eq_epi_sInf`: fixed-epigraph convex reformulation for one mutable column.
- `maxColEpiHCol`, `maxColEpiH`, `convex_maxColEpi_rcepTransformedFeasible`,
  `convexOn_maxColEpi_obj`, `rcep_maxCol_le_iff_exists_epi`, `rcep_maxCol_sInf_eq_epi_sInf`:
  fixed-epigraph convex reformulation for the column-maximum objective.
- `rcepWeightedObj`, `rcepTransformedPerspectiveObj`, `rcep_weighted_image_eq_transformed`,
  `rcep_weighted_sInf_eq_transformed`, `convexOn_rcepTransformedPerspectiveObj`, `l1ColDist`,
  `linfColDist`, `realPerspective_l1ColDist_le_iff`, `realPerspective_linfColDist_le_iff`:
  weighted perspective convexity and `ℓ₁`/`ℓ∞` linear representability.
- `rcepProdObj`, `rcepTransformedProdObj`, `rcep_prodObj_image_eq_transformed`,
  `rcep_prodObj_sInf_eq_transformed`, `convexOn_rcepTransformedProdObj`: transformed-parameter
  separable objective convexity.
- `isRelativeCE_iff_of_restricted_isLeast`, `isRelativeCE_iff_of_restricted_optimal`,
  `isWeakCE_iff_sInf_eq`: LP-based feasibility tests.
- `reducedDietA`, `reducedDietB`, `reducedDietCHat`, `reducedDietXHat`, `reducedDietD`,
  `reducedDietPriceH`, `reducedDiet_present_optimal`, `reducedDiet_price_weakCE_witness`,
  `reducedDiet_price_relativeCE_witness`, `sInf_wcep_le_sInf_isNonemptyStrongCE`,
  `sInf_wcep_le_sInf_scep`: reduced diet model and `WCEP ≤ SCEP`.

## Source correspondence

Compiled source `paper_main.tex` (`arXiv:2405.15431v1`):
- Fixed-column direct convex case (Section 3.3, line 630).
- Four convex/tractable `RCEP` objective cases (Section 3.3, lines 768–795,
  `\eqref{eq:xdelta_obj}`).
- Feasibility tests (`\label{sec:tests}`, lines 962–975).
- Reduced diet problem (`\label{sec:reduced_diet_problem}`, `\eqref{eq:toy_dietproblem}`,
  `\label{tbl:CEs_prices_ToyDiet}`, lines 1020–1055) and `WCEP ≤ SCEP` (line 1075).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_15431

/-! ### Private algebraic and order helpers -/

section PrivateHelpers

private lemma convexCombo_mul_eq {t₁ t₂ a₁ a₂ u₁ u₂ : ℝ} (hsum : t₁ + t₂ = 1)
    (h : a₁ = a₂ ∨ u₁ = u₂) :
    (t₁ * a₁ + t₂ * a₂) * (t₁ * u₁ + t₂ * u₂) = t₁ * (a₁ * u₁) + t₂ * (a₂ * u₂) := by
  rcases h with rfl | rfl
  · calc (t₁ * a₁ + t₂ * a₁) * (t₁ * u₁ + t₂ * u₂)
        = (t₁ + t₂) * a₁ * (t₁ * u₁ + t₂ * u₂) := by ring
      _ = t₁ * (a₁ * u₁) + t₂ * (a₁ * u₂) := by rw [hsum]; ring
  · calc (t₁ * a₁ + t₂ * a₂) * (t₁ * u₁ + t₂ * u₁)
        = (t₁ * a₁ + t₂ * a₂) * ((t₁ + t₂) * u₁) := by ring
      _ = t₁ * (a₁ * u₁) + t₂ * (a₂ * u₁) := by rw [hsum]; ring

private lemma sInf_eq_of_subset_of_forall_exists_le {S T : Set ℝ}
    (hsub : S ⊆ T) (hdom : ∀ y ∈ T, ∃ x ∈ S, x ≤ y) : sInf S = sInf T := by
  rcases Set.eq_empty_or_nonempty S with rfl | hneS
  · have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      let ⟨_, hx, _⟩ := hdom y hy; hx
    rw [hT]
  · have hneT : T.Nonempty := hneS.mono hsub
    by_cases hbddS : BddBelow S
    · have hbddT : BddBelow T := by
        rcases hbddS with ⟨m, hm⟩
        exact ⟨m, fun y hy ↦ let ⟨x, hx, hxy⟩ := hdom y hy; (hm hx).trans hxy⟩
      refine le_antisymm ?_ (csInf_le_csInf hbddT hneS hsub)
      exact le_csInf hneT fun y hy ↦ let ⟨x, hx, hxy⟩ := hdom y hy; (csInf_le hbddS hx).trans hxy
    · rw [Real.sInf_of_not_bddBelow hbddS, Real.sInf_of_not_bddBelow fun h ↦ hbddS (h.mono hsub)]

private lemma abs_sub_convex_le {c0 r₁ r₂ t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₁ + t₂ = 1) :
    |t₁ * r₁ + t₂ * r₂ - c0| ≤ t₁ * |r₁ - c0| + t₂ * |r₂ - c0| := by
  have hlin : t₁ * r₁ + t₂ * r₂ - c0 = t₁ * (r₁ - c0) + t₂ * (r₂ - c0) := by
    calc t₁ * r₁ + t₂ * r₂ - c0 = t₁ * r₁ + t₂ * r₂ - (t₁ + t₂) * c0 := by rw [hsum, one_mul]
      _ = t₁ * (r₁ - c0) + t₂ * (r₂ - c0) := by ring
  rw [hlin]
  calc |t₁ * (r₁ - c0) + t₂ * (r₂ - c0)|
      ≤ |t₁ * (r₁ - c0)| + |t₂ * (r₂ - c0)| := abs_add_le _ _
    _ = t₁ * |r₁ - c0| + t₂ * |r₂ - c0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]

private lemma mul_abs_inv_mul_sub {t x y : ℝ} (ht : 0 < t) :
    t * |t⁻¹ * x - y| = |x - t * y| := by
  calc t * |t⁻¹ * x - y| = |t| * |t⁻¹ * x - y| := by rw [abs_of_pos ht]
    _ = |t * (t⁻¹ * x - y)| := (abs_mul _ _).symm
    _ = |x - t * y| := by rw [mul_sub, mul_inv_cancel_left₀ ht.ne']

private lemma mul_finset_sup'_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {t : ℝ} (ht : 0 < t) :
    t * s.sup' hs f = s.sup' hs (fun i ↦ t * f i) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) ht.le)
  have hdiv : s.sup' hs f ≤ t⁻¹ * s.sup' hs (fun i ↦ t * f i) :=
    Finset.sup'_le hs _ fun i hi ↦ by
      calc f i = t⁻¹ * (t * f i) := (inv_mul_cancel_left₀ ht.ne' _).symm
        _ ≤ t⁻¹ * s.sup' hs (fun j ↦ t * f j) :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ t * f j) hi) (inv_pos.mpr ht).le
  exact (mul_le_mul_of_nonneg_left hdiv ht.le).trans_eq (mul_inv_cancel_left₀ ht.ne' _)

end PrivateHelpers

/-! ### Fixed-column convex special case -/

section FixedColumnConvex

variable {m n : Type*} [Fintype n]
  {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
  {I : Set n} {ρ cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {α : ℝ}

/-- If `D` fixes the variables in `I` to `ρ` and every `(c, A, b) ∈ H` keeps all columns outside
`I` equal to `(cHat, AHat)`, then no bilinear products survive in `RCEP` and the joint feasible
region in `(c, A, b, x)` is convex whenever `H` is convex. -/
theorem convex_rcepFeasible_of_fixedCols
    (hD : D = {x : n → ℝ | ∀ j ∈ I, x j = ρ j}) (hH : Convex ℝ H)
    (hfixed : ∀ p ∈ H, ∀ j ∉ I, p.1 j = cHat j ∧ ∀ i : m, p.2.1 i j = AHat i j) :
    Convex ℝ {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
      rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} := by
  classical
  rintro ⟨⟨c₁, A₁, b₁⟩, x₁⟩ hz₁ ⟨⟨c₂, A₂, b₂⟩, x₂⟩ hz₂ t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, rcepFeasible_iff] at hz₁ hz₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hp₁, hx₁D, hx₁Feas, hobj₁⟩
  rcases hz₂ with ⟨hp₂, hx₂D, hx₂Feas, hobj₂⟩
  have hcol_c : ∀ j : n, c₁ j = c₂ j ∨ x₁ j = x₂ j := fun j ↦ by
    by_cases hj : j ∈ I
    · rw [hD] at hx₁D hx₂D; exact Or.inr ((hx₁D j hj).trans (hx₂D j hj).symm)
    · exact Or.inl ((hfixed _ hp₁ j hj).1.trans (hfixed _ hp₂ j hj).1.symm)
  have hcol_A : ∀ (i : m) (j : n), A₁ i j = A₂ i j ∨ x₁ j = x₂ j := fun i j ↦ by
    by_cases hj : j ∈ I
    · rw [hD] at hx₁D hx₂D; exact Or.inr ((hx₁D j hj).trans (hx₂D j hj).symm)
    · exact Or.inl (((hfixed _ hp₁ j hj).2 i).trans ((hfixed _ hp₂ j hj).2 i).symm)
  refine ⟨hH hp₁ hp₂ ht₁ ht₂ hsum, ?_, ?_, ?_⟩
  · rw [hD] at hx₁D hx₂D ⊢
    intro j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₁D j hj, hx₂D j hj]
    calc t₁ * ρ j + t₂ * ρ j = (t₁ + t₂) * ρ j := by ring
      _ = ρ j := by rw [hsum, one_mul]
  · rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ add_nonneg (mul_nonneg ht₁ (hx₁Feas.nonneg j))
      (mul_nonneg ht₂ (hx₂Feas.nonneg j))⟩
    have hAx : ((t₁ • A₁ + t₂ • A₂) *ᵥ (t₁ • x₁ + t₂ • x₂)) i =
        t₁ * (A₁ *ᵥ x₁) i + t₂ * (A₂ *ᵥ x₂) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ convexCombo_mul_eq hsum (hcol_A i j)
    rw [hAx]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₁Feas.le_mulVec i) ht₁)
      (mul_le_mul_of_nonneg_left (hx₂Feas.le_mulVec i) ht₂)
  · have hcx : (t₁ • c₁ + t₂ • c₂) ⬝ᵥ (t₁ • x₁ + t₂ • x₂) =
        t₁ * (c₁ ⬝ᵥ x₁) + t₂ * (c₂ ⬝ᵥ x₂) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ convexCombo_mul_eq hsum (hcol_c j)
    rw [hcx]
    calc t₁ * (c₁ ⬝ᵥ x₁) + t₂ * (c₂ ⬝ᵥ x₂)
        ≤ t₁ * (α * (cHat ⬝ᵥ xHat)) + t₂ * (α * (cHat ⬝ᵥ xHat)) :=
          add_le_add (mul_le_mul_of_nonneg_left hobj₁ ht₁) (mul_le_mul_of_nonneg_left hobj₂ ht₂)
      _ = (t₁ + t₂) * (α * (cHat ⬝ᵥ xHat)) := by ring
      _ = α * (cHat ⬝ᵥ xHat) := by rw [hsum, one_mul]

/-- Under the fixed-column hypotheses and convexity of `p ↦ δ p pHat` on `H`, the `RCEP` objective
is convex on the joint feasible set. -/
theorem convexOn_rcep_of_fixedCols
    {δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ}
    {pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)}
    (hD : D = {x : n → ℝ | ∀ j ∈ I, x j = ρ j}) (hH : Convex ℝ H)
    (hfixed : ∀ p ∈ H, ∀ j ∉ I, p.1 j = cHat j ∧ ∀ i : m, p.2.1 i j = AHat i j)
    (hδ : ConvexOn ℝ H (fun p ↦ δ p pHat)) :
    ConvexOn ℝ {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
        rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2}
      (fun z ↦ δ z.1 pHat) :=
  ⟨convex_rcepFeasible_of_fixedCols hD hH hfixed, fun _ hz₁ _ hz₂ _ _ ht₁ ht₂ hsum ↦
    hδ.2 (rcepFeasible_iff.mp hz₁).1 (rcepFeasible_iff.mp hz₂).1 ht₁ ht₂ hsum⟩

end FixedColumnConvex

/-! ### Closed perspective-cone convexity and homogenization lifting -/

section PerspectiveAndLifting

/-- Joint convexity of `TauCeti.realPerspective f` on the closed perspective cone
`{(u, t) ∈ E × ℝ | 0 ≤ t ∧ ∃ h ∈ S, u = t • h}` whenever `f` is convex on `S`. -/
theorem convexOn_realPerspective_closedCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ {p : E × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ S, p.1 = p.2 • h} (TauCeti.realPerspective f) := by
  refine ⟨convex_closedPerspectiveCone hf.1, ?_⟩
  rintro ⟨u₁, t₁⟩ ⟨ht₁, h₁, hh₁, hu₁⟩ ⟨u₂, t₂⟩ ⟨ht₂, h₂, hh₂, hu₂⟩ a b ha hb hab
  dsimp only at ht₁ hu₁ ht₂ hu₂
  have h00 : TauCeti.realPerspective f ((0 : E), (0 : ℝ)) = 0 :=
    TauCeti.realPerspective_of_nonpos f le_rfl
  rcases ht₁.eq_or_lt with rfl | ht₁pos
  · have hu₁0 : u₁ = 0 := by simpa using hu₁
    subst hu₁0
    have hcombo : a • ((0 : E), (0 : ℝ)) + b • (u₂, t₂) = b • (u₂, t₂) := by ext <;> simp
    rw [hcombo, h00]; simp only [smul_eq_mul, mul_zero, zero_add]
    rcases ht₂.eq_or_lt with rfl | ht₂pos
    · rw [TauCeti.realPerspective_of_nonpos f (by simp),
        TauCeti.realPerspective_of_nonpos f le_rfl, mul_zero]
    · rcases hb.eq_or_lt with rfl | hbpos
      · rw [TauCeti.realPerspective_of_nonpos f (by simp), zero_mul]
      · exact (TauCeti.realPerspective_smul_of_pos f hbpos ht₂pos).le
  · rcases ht₂.eq_or_lt with rfl | ht₂pos
    · have hu₂0 : u₂ = 0 := by simpa using hu₂
      subst hu₂0
      have hcombo : a • (u₁, t₁) + b • ((0 : E), (0 : ℝ)) = a • (u₁, t₁) := by ext <;> simp
      rw [hcombo, h00]; simp only [smul_eq_mul, mul_zero, add_zero]
      rcases ha.eq_or_lt with rfl | hapos
      · rw [TauCeti.realPerspective_of_nonpos f (by simp), zero_mul]
      · exact (TauCeti.realPerspective_smul_of_pos f hapos ht₁pos).le
    · exact (TauCeti.convexOn_realPerspective hf).2
        (show (u₁, t₁) ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} from
          ⟨ht₁pos, by dsimp only; rw [hu₁, inv_smul_smul₀ ht₁pos.ne']; exact hh₁⟩)
        (show (u₂, t₂) ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} from
          ⟨ht₂pos, by dsimp only; rw [hu₂, inv_smul_smul₀ ht₂pos.ne']; exact hh₂⟩) ha hb hab

/-- Exact homogenization lifting from `rcepTransformedFeasible` to `rcepFeasible`: under a
columnwise parameter space `H`, every feasible point `(x, w, U, b)` lifts to `(c, A)` satisfying
`rcepFeasible H D cHat xHat α c A b x`, `c j * x j = w j`, and `A i j * x j = U i j`, without
assuming `(cHat, AHat, bHat) ∈ H`. -/
theorem exists_rcepFeasible_with_homog_of_rcepTransformedFeasible {m n : Type*} [Fintype n]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ} {x w : n → ℝ} {U : Matrix m n ℝ} {b : m → ℝ}
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (ht : rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b) :
    ∃ (c : n → ℝ) (A : Matrix m n ℝ), rcepFeasible H D cHat xHat α c A b x ∧
      (∀ j : n, c j * x j = w j) ∧ (∀ (i : m) (j : n), A i j * x j = U i j) := by
  rcases rcepTransformedFeasible_iff.mp ht with ⟨hwObj, hUineq, hxD, hcone, hbRhs, hxNonneg⟩
  let hChoice : n → ℝ × (m → ℝ) := fun j ↦ (hcone j).choose
  let c : n → ℝ := fun j ↦ (hChoice j).1
  let A : Matrix m n ℝ := Matrix.of fun i j ↦ (hChoice j).2 i
  have hcx : ∀ j : n, c j * x j = w j := fun j ↦ by
    have hf := congrArg Prod.fst (hcone j).choose_spec.2
    simp only [Prod.smul_fst, smul_eq_mul] at hf
    linarith [mul_comm (c j) (x j)]
  have hAx : ∀ (i : m) (j : n), A i j * x j = U i j := fun i j ↦ by
    have hs := congrFun (congrArg Prod.snd (hcone j).choose_spec.2) i
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hs
    simpa [A, mul_comm] using hs.symm
  refine ⟨c, A, rcepFeasible_iff.mpr ⟨((columnwiseParamSpace_iff.mp hH) c A b).mpr
    ⟨fun j ↦ (hcone j).choose_spec.1, hbRhs⟩, hxD,
    LinearProgramming.isIneqPrimalFeasible_iff.mpr
      ⟨fun i ↦ by simpa [Matrix.mulVec, dotProduct, hAx] using hUineq i, hxNonneg⟩,
    by simpa [dotProduct, hcx] using hwObj⟩, hcx, hAx⟩

end PerspectiveAndLifting

/-! ### Four convex and tractable RCEP objective cases -/

section TractableCases

/-! #### Case 1: Single mutable column `j₀` and `b` -/

section Case1SingleCol

variable {m n : Type*}

/-- Columnwise parameter sets with an epigraph bound `δ_col j₀ h (cHat_j₀, AHat_j₀) ≤ z` added to
the single mutable column `j₀`. -/
def singleColEpiHCol (H_col : n → Set (ℝ × (m → ℝ)))
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (j₀ : n) (z : ℝ) : n → Set (ℝ × (m → ℝ)) :=
  fun j ↦ {h ∈ H_col j | j = j₀ → δ_col j₀ h (cHat j₀, fun i ↦ AHat i j₀) ≤ z}

/-- Mutable parameter space `H` intersected with the single-column epigraph constraint
`δ_col j₀ (c_j₀, A_j₀) (cHat_j₀, AHat_j₀) ≤ z`. -/
def singleColEpiH (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)))
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (j₀ : n) (z : ℝ) :
    Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) :=
  {p ∈ H | δ_col j₀ (p.1 j₀, fun i ↦ p.2.1 i j₀) (cHat j₀, fun i ↦ AHat i j₀) ≤ z}

variable {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
  {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
  {δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ}
  {δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ} {δ_rhs : (m → ℝ) → (m → ℝ) → ℝ}
  {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}

/-- Definitional unfolding of `singleColEpiHCol`. -/
theorem singleColEpiHCol_def (j₀ : n) (z : ℝ) :
    singleColEpiHCol H_col δ_col cHat AHat j₀ z =
      fun j ↦ {h ∈ H_col j | j = j₀ → δ_col j₀ h (cHat j₀, fun i ↦ AHat i j₀) ≤ z} :=
  (rfl)

@[simp, grind =]
theorem singleColEpiHCol_apply_self (j₀ : n) (z : ℝ) :
    singleColEpiHCol H_col δ_col cHat AHat j₀ z j₀ =
      {h ∈ H_col j₀ | δ_col j₀ h (cHat j₀, fun i ↦ AHat i j₀) ≤ z} := by
  ext h; simp [singleColEpiHCol_def]

@[simp, grind =]
theorem singleColEpiHCol_apply_of_ne {j₀ j : n} (hj : j ≠ j₀) (z : ℝ) :
    singleColEpiHCol H_col δ_col cHat AHat j₀ z j = H_col j := by
  ext h; simp [singleColEpiHCol_def, hj]

/-- Definitional unfolding of `singleColEpiH`. -/
theorem singleColEpiH_def (j₀ : n) (z : ℝ) :
    singleColEpiH H δ_col cHat AHat j₀ z =
      {p ∈ H | δ_col j₀ (p.1 j₀, fun i ↦ p.2.1 i j₀) (cHat j₀, fun i ↦ AHat i j₀) ≤ z} :=
  (rfl)

@[simp, grind =]
theorem mem_singleColEpiH_iff {j₀ : n} {z : ℝ} {p : (n → ℝ) × Matrix m n ℝ × (m → ℝ)} :
    p ∈ singleColEpiH H δ_col cHat AHat j₀ z ↔
      p ∈ H ∧ δ_col j₀ (p.1 j₀, fun i ↦ p.2.1 i j₀) (cHat j₀, fun i ↦ AHat i j₀) ≤ z :=
  (Iff.rfl)

/-- Adding a single-column epigraph bound preserves the columnwise decomposition of `H`. -/
theorem columnwiseParamSpace_singleColEpiH (j₀ : n) (z : ℝ)
    (hH : ColumnwiseParamSpace H H_col H_rhs) :
    ColumnwiseParamSpace (singleColEpiH H δ_col cHat AHat j₀ z)
      (singleColEpiHCol H_col δ_col cHat AHat j₀ z) H_rhs := by
  classical
  rw [columnwiseParamSpace_iff] at hH ⊢
  intro c A b; rw [mem_singleColEpiH_iff, hH c A b]
  constructor
  · rintro ⟨⟨hcol, hb⟩, hle⟩
    refine ⟨fun j ↦ ?_, hb⟩
    by_cases hj : j = j₀
    · subst hj; simpa using And.intro (hcol j) hle
    · simpa [hj] using hcol j
  · rintro ⟨hcol, hb⟩
    have hj₀ := hcol j₀; rw [singleColEpiHCol_apply_self] at hj₀
    refine ⟨⟨fun j ↦ ?_, hb⟩, hj₀.2⟩
    by_cases hj : j = j₀
    · subst hj; exact hj₀.1
    · simpa [hj] using hcol j

variable [Fintype n]

/-- For fixed `z`, the transformed `RCEP` feasible region with the single-column epigraph
constraint is convex. -/
theorem convex_singleColEpi_rcepTransformedFeasible (j₀ : n) (z : ℝ)
    (hH_col : ∀ j : n, Convex ℝ (H_col j)) (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ₀ : ConvexOn ℝ (H_col j₀) (fun h ↦ δ_col j₀ h (cHat j₀, fun i ↦ AHat i j₀))) :
    Convex ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
      rcepTransformedFeasible (singleColEpiHCol H_col δ_col cHat AHat j₀ z)
        H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  classical
  refine convex_rcepTransformedFeasible (fun j ↦ ?_) hH_rhs hD
  by_cases hj : j = j₀
  · subst hj; rw [singleColEpiHCol_apply_self]; exact hδ₀.convex_le z
  · rw [singleColEpiHCol_apply_of_ne hj]; exact hH_col j

/-- For fixed `z`, the objective `q ↦ z + δ_rhs b bHat` is convex on the single-column epigraph
transformed feasible region. -/
theorem convexOn_singleColEpi_obj (j₀ : n) (z : ℝ)
    (hH_col : ∀ j : n, Convex ℝ (H_col j)) (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ₀ : ConvexOn ℝ (H_col j₀) (fun h ↦ δ_col j₀ h (cHat j₀, fun i ↦ AHat i j₀)))
    (hδ_rhs : ConvexOn ℝ H_rhs (fun b ↦ δ_rhs b bHat)) :
    ConvexOn ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
        rcepTransformedFeasible (singleColEpiHCol H_col δ_col cHat AHat j₀ z)
          H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2}
      (fun q ↦ z + δ_rhs q.2.2.2 bHat) := by
  refine ⟨convex_singleColEpi_rcepTransformedFeasible j₀ z hH_col hH_rhs hD hδ₀, ?_⟩
  intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ hsum
  have hle := hδ_rhs.2 (rcepTransformedFeasible_iff.mp hq₁).2.2.2.2.1
    (rcepTransformedFeasible_iff.mp hq₂).2.2.2.2.1 ht₁ ht₂ hsum
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hle ⊢
  calc z + δ_rhs (t₁ • q₁.2.2.2 + t₂ • q₂.2.2.2) bHat
      ≤ (t₁ + t₂) * z + (t₁ * δ_rhs q₁.2.2.2 bHat + t₂ * δ_rhs q₂.2.2.2 bHat) := by
        rw [hsum, one_mul]; exact add_le_add le_rfl hle
    _ = t₁ * (z + δ_rhs q₁.2.2.2 bHat) + t₂ * (z + δ_rhs q₂.2.2.2 bHat) := by ring

private lemma singleCol_dist_eq (j₀ : n)
    (hδ : IsSeparableDist δ δ_col δ_rhs (cHat, AHat, bHat))
    (hfixed : ∀ p ∈ H, ∀ j : n, j ≠ j₀ →
      (p.1 j, fun i ↦ p.2.1 i j) = (cHat j, fun i ↦ AHat i j))
    (hzero : ∀ j : n, j ≠ j₀ →
      δ_col j (cHat j, fun i ↦ AHat i j) (cHat j, fun i ↦ AHat i j) = 0)
    {p : (n → ℝ) × Matrix m n ℝ × (m → ℝ)} (hp : p ∈ H) :
    δ p (cHat, AHat, bHat) =
      δ_col j₀ (p.1 j₀, fun i ↦ p.2.1 i j₀) (cHat j₀, fun i ↦ AHat i j₀) + δ_rhs p.2.2 bHat := by
  rw [(isSeparableDist_iff.mp hδ) p]; congr 1
  exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hfixed p hp j hj, hzero j hj])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)

/-- Exact sublevel equivalence between `RCEP` with a single mutable column `j₀` (plus `b`) and its
epigraph-transformed formulation. -/
theorem rcep_singleCol_le_iff_exists_epi (j₀ : n) (t : ℝ)
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hδ : IsSeparableDist δ δ_col δ_rhs (cHat, AHat, bHat))
    (hfixed : ∀ p ∈ H, ∀ j : n, j ≠ j₀ →
      (p.1 j, fun i ↦ p.2.1 i j) = (cHat j, fun i ↦ AHat i j))
    (hzero : ∀ j : n, j ≠ j₀ →
      δ_col j (cHat j, fun i ↦ AHat i j) (cHat j, fun i ↦ AHat i j) = 0) :
    (∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        δ (c, A, b) (cHat, AHat, bHat) ≤ t) ↔
      (∃ z x w U b,
        rcepTransformedFeasible (singleColEpiHCol H_col δ_col cHat AHat j₀ z)
          H_rhs D cHat xHat α x w U b ∧ z + δ_rhs b bHat ≤ t) := by
  constructor
  · rintro ⟨c, A, b, x, hf, hle⟩
    have hpH := (rcepFeasible_iff.mp hf).1
    let z := δ_col j₀ (c j₀, fun i ↦ A i j₀) (cHat j₀, fun i ↦ AHat i j₀)
    refine ⟨z, x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible (columnwiseParamSpace_singleColEpiH j₀ z hH)
        (rcepFeasible_iff.mpr ⟨⟨hpH, le_rfl⟩, (rcepFeasible_iff.mp hf).2⟩), ?_⟩
    rwa [← singleCol_dist_eq j₀ hδ hfixed hzero hpH]
  · rintro ⟨z, x, w, U, b, ht, hle⟩
    obtain ⟨c, A, hfEpi, -, -⟩ := exists_rcepFeasible_with_homog_of_rcepTransformedFeasible
      (columnwiseParamSpace_singleColEpiH j₀ z hH) ht
    rcases rcepFeasible_iff.mp hfEpi with ⟨⟨hpH, hδz⟩, hxD, hxFeas, hobj⟩
    refine ⟨c, A, b, x, rcepFeasible_iff.mpr ⟨hpH, hxD, hxFeas, hobj⟩, ?_⟩
    rw [singleCol_dist_eq j₀ hδ hfixed hzero hpH]
    exact (add_le_add_left hδz _).trans hle

/-- Optimal-value equivalence (`sInf` equality) between single-mutable-column `RCEP` and its
epigraph-transformed formulation. -/
theorem rcep_singleCol_sInf_eq_epi_sInf (j₀ : n)
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hδ : IsSeparableDist δ δ_col δ_rhs (cHat, AHat, bHat))
    (hfixed : ∀ p ∈ H, ∀ j : n, j ≠ j₀ →
      (p.1 j, fun i ↦ p.2.1 i j) = (cHat j, fun i ↦ AHat i j))
    (hzero : ∀ j : n, j ≠ j₀ →
      δ_col j (cHat j, fun i ↦ AHat i j) (cHat j, fun i ↦ AHat i j) = 0) :
    sInf {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = δ (c, A, b) (cHat, AHat, bHat)} =
      sInf {v : ℝ | ∃ z x w U b,
        rcepTransformedFeasible (singleColEpiHCol H_col δ_col cHat AHat j₀ z)
          H_rhs D cHat xHat α x w U b ∧ v = z + δ_rhs b bHat} := by
  refine sInf_eq_of_subset_of_forall_exists_le ?_ ?_
  · rintro v ⟨c, A, b, x, hf, rfl⟩
    have hpH := (rcepFeasible_iff.mp hf).1
    let z := δ_col j₀ (c j₀, fun i ↦ A i j₀) (cHat j₀, fun i ↦ AHat i j₀)
    exact ⟨z, x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible (columnwiseParamSpace_singleColEpiH j₀ z hH)
        (rcepFeasible_iff.mpr ⟨⟨hpH, le_rfl⟩, (rcepFeasible_iff.mp hf).2⟩),
      singleCol_dist_eq j₀ hδ hfixed hzero hpH⟩
  · rintro v ⟨z, x, w, U, b, ht, rfl⟩
    obtain ⟨c, A, b', x', hf, hle⟩ :=
      (rcep_singleCol_le_iff_exists_epi j₀ (z + δ_rhs b bHat) hH hδ hfixed hzero).mpr
        ⟨z, x, w, U, b, ht, le_rfl⟩
    exact ⟨_, ⟨c, A, b', x', hf, rfl⟩, hle⟩

end Case1SingleCol

/-! #### Case 2: Column-maximum objective plus `δ_rhs` -/

section Case2MaxCol

variable {m n : Type*}

/-- Columnwise parameter sets with the uniform epigraph bound
`δ_col j h (cHat_j, AHat_j) ≤ z` added to every column `j`. -/
def maxColEpiHCol (H_col : n → Set (ℝ × (m → ℝ)))
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (z : ℝ) : n → Set (ℝ × (m → ℝ)) :=
  fun j ↦ {h ∈ H_col j | δ_col j h (cHat j, fun i ↦ AHat i j) ≤ z}

/-- Mutable parameter space `H` intersected with the uniform columnwise epigraph constraint
`∀ j, δ_col j (c_j, A_j) (cHat_j, AHat_j) ≤ z`. -/
def maxColEpiH (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)))
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (z : ℝ) :
    Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) :=
  {p ∈ H | ∀ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (cHat j, fun i ↦ AHat i j) ≤ z}

variable {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
  {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
  {δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ} {δ_rhs : (m → ℝ) → (m → ℝ) → ℝ}
  {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}

/-- Definitional unfolding of `maxColEpiHCol`. -/
theorem maxColEpiHCol_def (z : ℝ) :
    maxColEpiHCol H_col δ_col cHat AHat z =
      fun j ↦ {h ∈ H_col j | δ_col j h (cHat j, fun i ↦ AHat i j) ≤ z} :=
  (rfl)

@[simp, grind =]
theorem mem_maxColEpiHCol_iff {z : ℝ} {j : n} {h : ℝ × (m → ℝ)} :
    h ∈ maxColEpiHCol H_col δ_col cHat AHat z j ↔
      h ∈ H_col j ∧ δ_col j h (cHat j, fun i ↦ AHat i j) ≤ z :=
  (Iff.rfl)

/-- Definitional unfolding of `maxColEpiH`. -/
theorem maxColEpiH_def (z : ℝ) :
    maxColEpiH H δ_col cHat AHat z =
      {p ∈ H | ∀ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (cHat j, fun i ↦ AHat i j) ≤ z} :=
  (rfl)

@[simp, grind =]
theorem mem_maxColEpiH_iff {z : ℝ} {p : (n → ℝ) × Matrix m n ℝ × (m → ℝ)} :
    p ∈ maxColEpiH H δ_col cHat AHat z ↔
      p ∈ H ∧ ∀ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (cHat j, fun i ↦ AHat i j) ≤ z :=
  (Iff.rfl)

/-- Adding uniform columnwise epigraph bounds preserves the columnwise decomposition of `H`. -/
theorem columnwiseParamSpace_maxColEpiH (z : ℝ) (hH : ColumnwiseParamSpace H H_col H_rhs) :
    ColumnwiseParamSpace (maxColEpiH H δ_col cHat AHat z)
      (maxColEpiHCol H_col δ_col cHat AHat z) H_rhs := by
  rw [columnwiseParamSpace_iff] at hH ⊢
  intro c A b; rw [mem_maxColEpiH_iff, hH c A b]
  simp only [mem_maxColEpiHCol_iff, forall_and]; tauto

variable [Fintype n]

/-- For fixed `z`, the transformed `RCEP` feasible region with uniform columnwise epigraph
constraints is convex. -/
theorem convex_maxColEpi_rcepTransformedFeasible (z : ℝ)
    (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ_col : ∀ j : n, ConvexOn ℝ (H_col j) (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))) :
    Convex ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
      rcepTransformedFeasible (maxColEpiHCol H_col δ_col cHat AHat z)
        H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2} :=
  convex_rcepTransformedFeasible (fun j ↦ (hδ_col j).convex_le z) hH_rhs hD

/-- For fixed `z`, the objective `q ↦ z + δ_rhs b bHat` is convex on the column-maximum epigraph
transformed feasible region. -/
theorem convexOn_maxColEpi_obj (z : ℝ)
    (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ_col : ∀ j : n, ConvexOn ℝ (H_col j) (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j)))
    (hδ_rhs : ConvexOn ℝ H_rhs (fun b ↦ δ_rhs b bHat)) :
    ConvexOn ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
        rcepTransformedFeasible (maxColEpiHCol H_col δ_col cHat AHat z)
          H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2}
      (fun q ↦ z + δ_rhs q.2.2.2 bHat) := by
  refine ⟨convex_maxColEpi_rcepTransformedFeasible z hH_rhs hD hδ_col, ?_⟩
  intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ hsum
  have hle := hδ_rhs.2 (rcepTransformedFeasible_iff.mp hq₁).2.2.2.2.1
    (rcepTransformedFeasible_iff.mp hq₂).2.2.2.2.1 ht₁ ht₂ hsum
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hle ⊢
  calc z + δ_rhs (t₁ • q₁.2.2.2 + t₂ • q₂.2.2.2) bHat
      ≤ (t₁ + t₂) * z + (t₁ * δ_rhs q₁.2.2.2 bHat + t₂ * δ_rhs q₂.2.2.2 bHat) := by
        rw [hsum, one_mul]; exact add_le_add le_rfl hle
    _ = t₁ * (z + δ_rhs q₁.2.2.2 bHat) + t₂ * (z + δ_rhs q₂.2.2.2 bHat) := by ring

/-- Exact sublevel equivalence between `RCEP` with the column-maximum objective
`max_j δ_j((c_j, A_j), (cHat_j, AHat_j)) + δ_rhs(b, bHat)` and its epigraph formulation. -/
theorem rcep_maxCol_le_iff_exists_epi [Nonempty n] (t : ℝ)
    (hH : ColumnwiseParamSpace H H_col H_rhs) :
    (∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : n ↦ δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j)) +
          δ_rhs b bHat ≤ t) ↔
      (∃ z x w U b,
        rcepTransformedFeasible (maxColEpiHCol H_col δ_col cHat AHat z)
          H_rhs D cHat xHat α x w U b ∧ z + δ_rhs b bHat ≤ t) := by
  constructor
  · rintro ⟨c, A, b, x, hf, hle⟩
    let z := Finset.univ.sup' Finset.univ_nonempty
      (fun j : n ↦ δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j))
    exact ⟨z, x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible (columnwiseParamSpace_maxColEpiH z hH)
        (rcepFeasible_iff.mpr ⟨⟨(rcepFeasible_iff.mp hf).1, fun j ↦ Finset.le_sup'
          (fun k : n ↦ δ_col k (c k, fun i ↦ A i k) (cHat k, fun i ↦ AHat i k))
          (Finset.mem_univ j)⟩, (rcepFeasible_iff.mp hf).2⟩), hle⟩
  · rintro ⟨z, x, w, U, b, ht, hle⟩
    obtain ⟨c, A, hfEpi, -, -⟩ := exists_rcepFeasible_with_homog_of_rcepTransformedFeasible
      (columnwiseParamSpace_maxColEpiH z hH) ht
    rcases rcepFeasible_iff.mp hfEpi with ⟨⟨hpH, hδz⟩, hxD, hxFeas, hobj⟩
    exact ⟨c, A, b, x, rcepFeasible_iff.mpr ⟨hpH, hxD, hxFeas, hobj⟩,
      (add_le_add_left (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hδz j) _).trans hle⟩

/-- Optimal-value equivalence (`sInf` equality) between column-maximum `RCEP` and its
epigraph-transformed formulation. -/
theorem rcep_maxCol_sInf_eq_epi_sInf [Nonempty n] (hH : ColumnwiseParamSpace H H_col H_rhs) :
    sInf {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = Finset.univ.sup' Finset.univ_nonempty
          (fun j : n ↦ δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j)) +
          δ_rhs b bHat} =
      sInf {v : ℝ | ∃ z x w U b,
        rcepTransformedFeasible (maxColEpiHCol H_col δ_col cHat AHat z)
          H_rhs D cHat xHat α x w U b ∧ v = z + δ_rhs b bHat} := by
  refine sInf_eq_of_subset_of_forall_exists_le ?_ ?_
  · rintro v ⟨c, A, b, x, hf, rfl⟩
    let z := Finset.univ.sup' Finset.univ_nonempty
      (fun j : n ↦ δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j))
    exact ⟨z, x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible (columnwiseParamSpace_maxColEpiH z hH)
        (rcepFeasible_iff.mpr ⟨⟨(rcepFeasible_iff.mp hf).1, fun j ↦ Finset.le_sup'
          (fun k : n ↦ δ_col k (c k, fun i ↦ A i k) (cHat k, fun i ↦ AHat i k))
          (Finset.mem_univ j)⟩, (rcepFeasible_iff.mp hf).2⟩), rfl⟩
  · rintro v ⟨z, x, w, U, b, ht, rfl⟩
    obtain ⟨c, A, b', x', hf, hle⟩ :=
      (rcep_maxCol_le_iff_exists_epi (z + δ_rhs b bHat) hH).mpr ⟨z, x, w, U, b, ht, le_rfl⟩
    exact ⟨_, ⟨c, A, b', x', hf, rfl⟩, hle⟩

end Case2MaxCol

/-! #### Case 3: Weighted perspective objective and `ℓ₁`/`ℓ∞` linear representability -/

section Case3WeightedPerspective

variable {m n : Type*} [Fintype n]

/-- Weighted objective `∑ j, x_j * δ_col j (c_j, A_j) (cHat_j, AHat_j) + δ_rhs b bHat` in the
original `(c, A, b, x)` coordinates. -/
def rcepWeightedObj
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ) (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (bHat : m → ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  (∑ j : n, x j * δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j)) + δ_rhs b bHat

/-- Homogenized perspective objective `∑ j, realPerspective (δ_col j · pHat_j) ((w_j, U_j), x_j)
+ δ_rhs b bHat` in the transformed `(x, w, U, b)` coordinates. -/
noncomputable def rcepTransformedPerspectiveObj
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ) (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (cHat : n → ℝ) (AHat : Matrix m n ℝ) (bHat : m → ℝ)
    (x w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) : ℝ :=
  (∑ j : n, TauCeti.realPerspective
    (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j)) ((w j, fun i ↦ U i j), x j)) + δ_rhs b bHat

private lemma mul_delta_eq_realPerspective {f : (ℝ × (m → ℝ)) → ℝ} {c t w : ℝ} {a u : m → ℝ}
    (ht : 0 ≤ t) (hw : c * t = w) (hu : ∀ i : m, a i * t = u i) :
    t * f (c, a) = TauCeti.realPerspective f ((w, u), t) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [zero_mul, TauCeti.realPerspective_of_nonpos f le_rfl]
  · rw [TauCeti.realPerspective_of_pos f htpos]
    congr 2; ext i
    · simp only [Prod.smul_fst, smul_eq_mul, ← hw]; field_simp [htpos.ne']
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← hu i]; field_simp [htpos.ne']

variable {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
  {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
  {δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ} {δ_rhs : (m → ℝ) → (m → ℝ) → ℝ}
  {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}

/-- Definitional unfolding of `rcepWeightedObj`. -/
theorem rcepWeightedObj_def (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    rcepWeightedObj δ_col δ_rhs cHat AHat bHat c A b x =
      (∑ j : n, x j * δ_col j (c j, fun i ↦ A i j) (cHat j, fun i ↦ AHat i j)) + δ_rhs b bHat :=
  (rfl)

/-- Definitional unfolding of `rcepTransformedPerspectiveObj`. -/
theorem rcepTransformedPerspectiveObj_def (x w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) :
    rcepTransformedPerspectiveObj δ_col δ_rhs cHat AHat bHat x w U b =
      (∑ j : n, TauCeti.realPerspective
        (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j)) ((w j, fun i ↦ U i j), x j)) +
        δ_rhs b bHat :=
  (rfl)

/-- Exact equality of achievable objective-value sets between the weighted `RCEP` objective and
its homogenized perspective reformulation. -/
theorem rcep_weighted_image_eq_transformed (hH : ColumnwiseParamSpace H H_col H_rhs) :
    {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = rcepWeightedObj δ_col δ_rhs cHat AHat bHat c A b x} =
      {v : ℝ | ∃ x w U b, rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b ∧
        v = rcepTransformedPerspectiveObj δ_col δ_rhs cHat AHat bHat x w U b} := by
  ext v; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨c, A, b, x, hf, rfl⟩
    refine ⟨x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible hH hf, ?_⟩
    rw [rcepWeightedObj_def, rcepTransformedPerspectiveObj_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.of_apply]
      exact mul_delta_eq_realPerspective (f := fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))
        ((rcepFeasible_iff.mp hf).2.2.1.nonneg j) rfl fun _ ↦ rfl
  · rintro ⟨x, w, U, b, ht, rfl⟩
    obtain ⟨c, A, hf, hcx, hAx⟩ := exists_rcepFeasible_with_homog_of_rcepTransformedFeasible hH ht
    refine ⟨c, A, b, x, hf, ?_⟩
    rw [rcepWeightedObj_def, rcepTransformedPerspectiveObj_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (mul_delta_eq_realPerspective
      (f := fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))
      ((rcepTransformedFeasible_iff.mp ht).2.2.2.2.2 j) (hcx j) fun i ↦ hAx i j).symm

/-- Infimal objective equality between the weighted `RCEP` objective and its homogenized
perspective reformulation. -/
theorem rcep_weighted_sInf_eq_transformed (hH : ColumnwiseParamSpace H H_col H_rhs) :
    sInf {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = rcepWeightedObj δ_col δ_rhs cHat AHat bHat c A b x} =
      sInf {v : ℝ | ∃ x w U b, rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b ∧
        v = rcepTransformedPerspectiveObj δ_col δ_rhs cHat AHat bHat x w U b} :=
  congrArg sInf (rcep_weighted_image_eq_transformed hH)

/-- Joint convexity of the homogenized perspective objective on the transformed feasible set. -/
theorem convexOn_rcepTransformedPerspectiveObj
    (hH_col : ∀ j : n, Convex ℝ (H_col j)) (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ_col : ∀ j : n, ConvexOn ℝ (H_col j) (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j)))
    (hδ_rhs : ConvexOn ℝ H_rhs (fun b ↦ δ_rhs b bHat)) :
    ConvexOn ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
        rcepTransformedFeasible H_col H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2}
      (fun q ↦ rcepTransformedPerspectiveObj δ_col δ_rhs cHat AHat bHat
        q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine ⟨convex_rcepTransformedFeasible hH_col hH_rhs hD, ?_⟩
  rintro ⟨x₁, w₁, U₁, b₁⟩ hq₁ ⟨x₂, w₂, U₂, b₂⟩ hq₂ t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, rcepTransformedFeasible_iff] at hq₁ hq₂
  dsimp only at hq₁ hq₂
  have hcol_le : ∀ j : n,
      TauCeti.realPerspective (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))
        (((t₁ • w₁ + t₂ • w₂) j, fun i ↦ (t₁ • U₁ + t₂ • U₂) i j), (t₁ • x₁ + t₂ • x₂) j) ≤
        t₁ * TauCeti.realPerspective (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))
          ((w₁ j, fun i ↦ U₁ i j), x₁ j) +
        t₂ * TauCeti.realPerspective (fun h ↦ δ_col j h (cHat j, fun i ↦ AHat i j))
          ((w₂ j, fun i ↦ U₂ i j), x₂ j) := fun j ↦ by
    have hstep := (convexOn_realPerspective_closedCone (hδ_col j)).2
      (show ((w₁ j, fun i ↦ U₁ i j), x₁ j) ∈
        {p : (ℝ × (m → ℝ)) × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ H_col j, p.1 = p.2 • h} from
        ⟨hq₁.2.2.2.2.2 j, hq₁.2.2.2.1 j⟩)
      (show ((w₂ j, fun i ↦ U₂ i j), x₂ j) ∈
        {p : (ℝ × (m → ℝ)) × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ H_col j, p.1 = p.2 • h} from
        ⟨hq₂.2.2.2.2.2 j, hq₂.2.2.2.1 j⟩) ht₁ ht₂ hsum
    have hpt : (((t₁ • w₁ + t₂ • w₂) j, fun i ↦ (t₁ • U₁ + t₂ • U₂) i j), (t₁ • x₁ + t₂ • x₂) j) =
        t₁ • ((w₁ j, fun i ↦ U₁ i j), x₁ j) + t₂ • ((w₂ j, fun i ↦ U₂ i j), x₂ j) := by
      ext i <;> simp
    rw [hpt]; simpa [smul_eq_mul] using hstep
  have hsum_le := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol_le j).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hrhs_le := hδ_rhs.2 hq₁.2.2.2.2.1 hq₂.2.2.2.2.1 ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hrhs_le
  simp only [Prod.smul_mk, Prod.mk_add_mk, rcepTransformedPerspectiveObj_def, smul_eq_mul]
  linarith

end Case3WeightedPerspective

section LinearRepresentability

variable {m : Type*} [Fintype m]

/-- Columnwise `ℓ₁` distance `|h.1 - c0| + ∑ i, |h.2 i - a0 i|` on `ℝ × (m → ℝ)`. -/
def l1ColDist (c0 : ℝ) (a0 : m → ℝ) (h : ℝ × (m → ℝ)) : ℝ :=
  |h.1 - c0| + ∑ i : m, |h.2 i - a0 i|

/-- Definitional unfolding of `l1ColDist`. -/
theorem l1ColDist_def (c0 : ℝ) (a0 : m → ℝ) (h : ℝ × (m → ℝ)) :
    l1ColDist c0 a0 h = |h.1 - c0| + ∑ i : m, |h.2 i - a0 i| :=
  (rfl)

/-- Columnwise `ℓ∞` distance `max(|h.1 - c0|, max_i |h.2 i - a0 i|)` on `ℝ × (m → ℝ)`. -/
def linfColDist (c0 : ℝ) (a0 : m → ℝ) (h : ℝ × (m → ℝ)) : ℝ :=
  (Finset.univ : Finset (Option m)).sup' Finset.univ_nonempty
    (fun k ↦ Option.elim k |h.1 - c0| fun i ↦ |h.2 i - a0 i|)

/-- Definitional unfolding of `linfColDist`. -/
theorem linfColDist_def (c0 : ℝ) (a0 : m → ℝ) (h : ℝ × (m → ℝ)) :
    linfColDist c0 a0 h =
      (Finset.univ : Finset (Option m)).sup' Finset.univ_nonempty
        (fun k ↦ Option.elim k |h.1 - c0| fun i ↦ |h.2 i - a0 i|) :=
  (rfl)

/-- The columnwise `ℓ₁` distance `l1ColDist c0 a0` is convex on `Set.univ`. -/
theorem convexOn_l1ColDist (c0 : ℝ) (a0 : m → ℝ) :
    ConvexOn ℝ Set.univ (l1ColDist c0 a0) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [l1ColDist_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := abs_sub_convex_le (c0 := c0) (r₁ := h₁.1) (r₂ := h₂.1) ht₁ ht₂ hsum
  have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    abs_sub_convex_le (c0 := a0 i) (r₁ := h₁.2 i) (r₂ := h₂.2 i) ht₁ ht₂ hsum).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  linarith

/-- The columnwise `ℓ∞` distance `linfColDist c0 a0` is convex on `Set.univ`. -/
theorem convexOn_linfColDist (c0 : ℝ) (a0 : m → ℝ) :
    ConvexOn ℝ Set.univ (linfColDist c0 a0) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  rw [linfColDist_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hb : ∀ (h : ℝ × (m → ℝ)),
      Option.elim k |h.1 - c0| (fun i ↦ |h.2 i - a0 i|) ≤ linfColDist c0 a0 h := fun h ↦
    Finset.le_sup' (f := fun j : Option m ↦ Option.elim j |h.1 - c0| fun i ↦ |h.2 i - a0 i|)
      (Finset.mem_univ k)
  cases k with
  | none =>
    simp only [Option.elim_none, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact (abs_sub_convex_le ht₁ ht₂ hsum).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hb h₁) ht₁) (mul_le_mul_of_nonneg_left (hb h₂) ht₂))
  | some i =>
    simp only [Option.elim_some, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact (abs_sub_convex_le ht₁ ht₂ hsum).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hb h₁) ht₁) (mul_le_mul_of_nonneg_left (hb h₂) ht₂))

/-- Explicit closed-form perspective formula for `l1ColDist` on the closed cone (`t ≥ 0` with
`t = 0 → u = 0`). -/
theorem realPerspective_l1ColDist_eq (c0 : ℝ) (a0 : m → ℝ) {u : ℝ × (m → ℝ)} {t : ℝ}
    (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    TauCeti.realPerspective (l1ColDist c0 a0) (u, t) =
      |u.1 - t * c0| + ∑ i : m, |u.2 i - t * a0 i| := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hu0 rfl, TauCeti.realPerspective_of_nonpos _ le_rfl]; simp
  · rw [TauCeti.realPerspective_of_pos _ htpos, l1ColDist_def]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, mul_abs_inv_mul_sub htpos, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_abs_inv_mul_sub htpos

/-- Explicit closed-form perspective formula for `linfColDist` on the closed cone (`t ≥ 0` with
`t = 0 → u = 0`). -/
theorem realPerspective_linfColDist_eq (c0 : ℝ) (a0 : m → ℝ) {u : ℝ × (m → ℝ)} {t : ℝ}
    (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    TauCeti.realPerspective (linfColDist c0 a0) (u, t) =
      (Finset.univ : Finset (Option m)).sup' Finset.univ_nonempty
        (fun k ↦ Option.elim k |u.1 - t * c0| fun i ↦ |u.2 i - t * a0 i|) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hu0 rfl, TauCeti.realPerspective_of_nonpos _ le_rfl]
    refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by cases k <;> simp)
    exact le_trans (by simp) (Finset.le_sup'
      (f := fun k : Option m ↦ Option.elim k |(0 : ℝ) - 0 * c0|
        fun i ↦ |(0 : m → ℝ) i - 0 * a0 i|) (Finset.mem_univ none))
  · rw [TauCeti.realPerspective_of_pos _ htpos, linfColDist_def]
    dsimp only; rw [mul_finset_sup'_of_pos _ htpos]
    congr 1; funext k
    cases k with
    | none =>
      simp only [Option.elim_none, Prod.smul_fst, smul_eq_mul]
      exact mul_abs_inv_mul_sub htpos
    | some i =>
      simp only [Option.elim_some, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      exact mul_abs_inv_mul_sub htpos

/-- Linear representability of the `ℓ₁` perspective epigraph inequality
`realPerspective (l1ColDist c0 a0) (u, t) ≤ r` via auxiliary variables `(s₀, s)`. -/
theorem realPerspective_l1ColDist_le_iff (c0 : ℝ) (a0 : m → ℝ) {u : ℝ × (m → ℝ)} {t r : ℝ}
    (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    TauCeti.realPerspective (l1ColDist c0 a0) (u, t) ≤ r ↔
      ∃ (s₀ : ℝ) (s : m → ℝ),
        u.1 - t * c0 ≤ s₀ ∧ -(u.1 - t * c0) ≤ s₀ ∧
        (∀ i : m, u.2 i - t * a0 i ≤ s i ∧ -(u.2 i - t * a0 i) ≤ s i) ∧
        s₀ + ∑ i : m, s i ≤ r := by
  rw [realPerspective_l1ColDist_eq c0 a0 ht hu0]
  constructor
  · exact fun hle ↦ ⟨|u.1 - t * c0|, fun i ↦ |u.2 i - t * a0 i|, le_abs_self _, neg_le_abs _,
      fun i ↦ ⟨le_abs_self _, neg_le_abs _⟩, hle⟩
  · rintro ⟨s₀, s, h0pos, h0neg, hi, hsum⟩
    have ha0 : |u.1 - t * c0| ≤ s₀ := abs_le.mpr ⟨by linarith, h0pos⟩
    have hai : ∑ i : m, |u.2 i - t * a0 i| ≤ ∑ i : m, s i :=
      Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨by linarith [(hi i).2], (hi i).1⟩
    linarith

/-- Linear representability of the `ℓ∞` perspective epigraph inequality
`realPerspective (linfColDist c0 a0) (u, t) ≤ r` via linear inequalities without auxiliary
variables. -/
theorem realPerspective_linfColDist_le_iff (c0 : ℝ) (a0 : m → ℝ) {u : ℝ × (m → ℝ)} {t r : ℝ}
    (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    TauCeti.realPerspective (linfColDist c0 a0) (u, t) ≤ r ↔
      (u.1 - t * c0 ≤ r ∧ -(u.1 - t * c0) ≤ r) ∧
        ∀ i : m, u.2 i - t * a0 i ≤ r ∧ -(u.2 i - t * a0 i) ≤ r := by
  rw [realPerspective_linfColDist_eq c0 a0 ht hu0, Finset.sup'_le_iff]
  constructor
  · intro h
    have h0 : |u.1 - t * c0| ≤ r := h none (Finset.mem_univ none)
    refine ⟨⟨(abs_le.mp h0).2, by linarith [(abs_le.mp h0).1]⟩, fun i ↦ ?_⟩
    have hi : |u.2 i - t * a0 i| ≤ r := h (some i) (Finset.mem_univ (some i))
    exact ⟨(abs_le.mp hi).2, by linarith [(abs_le.mp hi).1]⟩
  · rintro ⟨⟨h0pos, h0neg⟩, hi⟩ k _
    cases k with
    | none => exact abs_le.mpr ⟨by linarith, h0pos⟩
    | some i => exact abs_le.mpr ⟨by linarith [(hi i).2], (hi i).1⟩

end LinearRepresentability

/-! #### Case 4: Separable objective on transformed parameters `(c_j x_j, A_j x_j)` -/

section Case4ProdObj

variable {m n : Type*} [Fintype n]

/-- Transformed-parameter separable objective
`∑ j, δ_col j (c_j x_j, A_j x_j) (cHat_j xHat_j, AHat_j xHat_j) + δ_rhs b bHat` in the original
`(c, A, b, x)` coordinates. -/
def rcepProdObj
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ) (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (cHat xHat : n → ℝ) (AHat : Matrix m n ℝ) (bHat : m → ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  (∑ j : n, δ_col j (c j * x j, fun i ↦ A i j * x j)
    (cHat j * xHat j, fun i ↦ AHat i j * xHat j)) + δ_rhs b bHat

/-- Separable objective `∑ j, δ_col j (w_j, U_j) (cHat_j xHat_j, AHat_j xHat_j) + δ_rhs b bHat`
in the homogenized `(w, U, b)` coordinates. -/
def rcepTransformedProdObj
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ) (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (cHat xHat : n → ℝ) (AHat : Matrix m n ℝ) (bHat : m → ℝ)
    (w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) : ℝ :=
  (∑ j : n, δ_col j (w j, fun i ↦ U i j)
    (cHat j * xHat j, fun i ↦ AHat i j * xHat j)) + δ_rhs b bHat

variable {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
  {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
  {δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ} {δ_rhs : (m → ℝ) → (m → ℝ) → ℝ}
  {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}

/-- Definitional unfolding of `rcepProdObj`. -/
theorem rcepProdObj_def (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    rcepProdObj δ_col δ_rhs cHat xHat AHat bHat c A b x =
      (∑ j : n, δ_col j (c j * x j, fun i ↦ A i j * x j)
        (cHat j * xHat j, fun i ↦ AHat i j * xHat j)) + δ_rhs b bHat :=
  (rfl)

/-- Definitional unfolding of `rcepTransformedProdObj`. -/
theorem rcepTransformedProdObj_def (w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) :
    rcepTransformedProdObj δ_col δ_rhs cHat xHat AHat bHat w U b =
      (∑ j : n, δ_col j (w j, fun i ↦ U i j)
        (cHat j * xHat j, fun i ↦ AHat i j * xHat j)) + δ_rhs b bHat :=
  (rfl)

/-- Exact equality of achievable objective-value sets between the product-parameter `RCEP`
objective and its homogenized reformulation. -/
theorem rcep_prodObj_image_eq_transformed (hH : ColumnwiseParamSpace H H_col H_rhs) :
    {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = rcepProdObj δ_col δ_rhs cHat xHat AHat bHat c A b x} =
      {v : ℝ | ∃ x w U b, rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b ∧
        v = rcepTransformedProdObj δ_col δ_rhs cHat xHat AHat bHat w U b} := by
  ext v; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨c, A, b, x, hf, rfl⟩
    exact ⟨x, fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible hH hf, rfl⟩
  · rintro ⟨x, w, U, b, ht, rfl⟩
    obtain ⟨c, A, hf, hcx, hAx⟩ := exists_rcepFeasible_with_homog_of_rcepTransformedFeasible hH ht
    exact ⟨c, A, b, x, hf, by simp [rcepProdObj_def, rcepTransformedProdObj_def, hcx, hAx]⟩

/-- Infimal objective equality between the product-parameter `RCEP` objective and its homogenized
reformulation. -/
theorem rcep_prodObj_sInf_eq_transformed (hH : ColumnwiseParamSpace H H_col H_rhs) :
    sInf {v : ℝ | ∃ c A b x, rcepFeasible H D cHat xHat α c A b x ∧
        v = rcepProdObj δ_col δ_rhs cHat xHat AHat bHat c A b x} =
      sInf {v : ℝ | ∃ x w U b, rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b ∧
        v = rcepTransformedProdObj δ_col δ_rhs cHat xHat AHat bHat w U b} :=
  congrArg sInf (rcep_prodObj_image_eq_transformed hH)

/-- Joint convexity of the transformed-parameter separable objective on the homogenized feasible
set `P`. -/
theorem convexOn_rcepTransformedProdObj
    (hH_col : ∀ j : n, Convex ℝ (H_col j)) (hH_rhs : Convex ℝ H_rhs) (hD : Convex ℝ D)
    (hδ_col : ∀ j : n, ConvexOn ℝ Set.univ
      (fun u ↦ δ_col j u (cHat j * xHat j, fun i ↦ AHat i j * xHat j)))
    (hδ_rhs : ConvexOn ℝ H_rhs (fun b ↦ δ_rhs b bHat)) :
    ConvexOn ℝ {q : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
        rcepTransformedFeasible H_col H_rhs D cHat xHat α q.1 q.2.1 q.2.2.1 q.2.2.2}
      (fun q ↦ rcepTransformedProdObj δ_col δ_rhs cHat xHat AHat bHat q.2.1 q.2.2.1 q.2.2.2) := by
  refine ⟨convex_rcepTransformedFeasible hH_col hH_rhs hD, ?_⟩
  rintro ⟨x₁, w₁, U₁, b₁⟩ hq₁ ⟨x₂, w₂, U₂, b₂⟩ hq₂ t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, rcepTransformedFeasible_iff] at hq₁ hq₂
  dsimp only at hq₁ hq₂
  have hcol_le : ∀ j : n,
      δ_col j ((t₁ • w₁ + t₂ • w₂) j, fun i ↦ (t₁ • U₁ + t₂ • U₂) i j)
          (cHat j * xHat j, fun i ↦ AHat i j * xHat j) ≤
        t₁ * δ_col j (w₁ j, fun i ↦ U₁ i j) (cHat j * xHat j, fun i ↦ AHat i j * xHat j) +
        t₂ * δ_col j (w₂ j, fun i ↦ U₂ i j)
          (cHat j * xHat j, fun i ↦ AHat i j * xHat j) := fun j ↦ by
    have hstep := (hδ_col j).2 (Set.mem_univ (w₁ j, fun i ↦ U₁ i j))
      (Set.mem_univ (w₂ j, fun i ↦ U₂ i j)) ht₁ ht₂ hsum
    have hpt : ((t₁ • w₁ + t₂ • w₂) j, fun i ↦ (t₁ • U₁ + t₂ • U₂) i j) =
        t₁ • (w₁ j, fun i ↦ U₁ i j) + t₂ • (w₂ j, fun i ↦ U₂ i j) := by
      ext i <;> simp
    rw [hpt]; simpa [smul_eq_mul] using hstep
  have hsum_le := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol_le j).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hrhs_le := hδ_rhs.2 hq₁.2.2.2.2.1 hq₂.2.2.2.2.1 ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hrhs_le
  simp only [Prod.smul_mk, Prod.mk_add_mk, rcepTransformedProdObj_def, smul_eq_mul]
  linarith

end Case4ProdObj

end TractableCases

/-! ### Feasibility tests for relative and weak counterfactual explanations -/

section FeasibilityTests

variable {m n : Type*} [Fintype n]
  {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
  {cHat xHat c : n → ℝ} {α : ℝ} {A : Matrix m n ℝ} {b : m → ℝ}

/-- Feasibility test for relative CEs: if `optVal` is the minimum objective value of the
`D`-restricted LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0, x ∈ D}`, then `(c, A, b)` is a relative CE
if and only if `(c, A, b) ∈ H` and `optVal ≤ α * (cHat ⬝ᵥ xHat)`. -/
theorem isRelativeCE_iff_of_restricted_isLeast {optVal : ℝ}
    (hleast : IsLeast
      ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x ∧ x ∈ D})
      optVal) :
    IsRelativeCE H D cHat xHat α c A b ↔ (c, A, b) ∈ H ∧ optVal ≤ α * (cHat ⬝ᵥ xHat) := by
  rw [isRelativeCE_iff]
  constructor
  · rintro ⟨hp, x, hxFeas, hobj, hxD⟩
    exact ⟨hp, (hleast.2 ⟨x, ⟨hxFeas, hxD⟩, rfl⟩).trans hobj⟩
  · rintro ⟨hp, hopt⟩
    obtain ⟨x, ⟨hxFeas, hxD⟩, hxEq⟩ := hleast.1
    exact ⟨hp, x, hxFeas, hxEq.trans_le hopt, hxD⟩

/-- Feasibility test for relative CEs via an explicit optimal solution `xStar` of the
`D`-restricted LP. -/
theorem isRelativeCE_iff_of_restricted_optimal {xStar : n → ℝ}
    (hxStarD : xStar ∈ D) (hxStarFeas : LinearProgramming.IsIneqPrimalFeasible A b xStar)
    (hxStarOpt : ∀ x ∈ D, LinearProgramming.IsIneqPrimalFeasible A b x → c ⬝ᵥ xStar ≤ c ⬝ᵥ x) :
    IsRelativeCE H D cHat xHat α c A b ↔ (c, A, b) ∈ H ∧ c ⬝ᵥ xStar ≤ α * (cHat ⬝ᵥ xHat) :=
  isRelativeCE_iff_of_restricted_isLeast
    ⟨⟨xStar, ⟨hxStarFeas, hxStarD⟩, rfl⟩, fun _ ⟨x, ⟨hxFeas, hxD⟩, hxEq⟩ ↦
      hxEq ▸ hxStarOpt x hxD hxFeas⟩

/-- Feasibility test for weak CEs: when both the unrestricted LP and the `D`-restricted LP attain
their minima at `x₀` and `xStar`, `(c, A, b) ∈ H` is a weak CE if and only if the two optimal
objective values coincide. -/
theorem isWeakCE_iff_sInf_eq {x₀ xStar : n → ℝ}
    (hp : (c, A, b) ∈ H) (hx₀Opt : LinearProgramming.IsIneqPrimalOptimal A b c x₀)
    (hxStarD : xStar ∈ D) (hxStarFeas : LinearProgramming.IsIneqPrimalFeasible A b xStar)
    (hxStarOpt : ∀ z ∈ D, LinearProgramming.IsIneqPrimalFeasible A b z → c ⬝ᵥ xStar ≤ c ⬝ᵥ z) :
    IsWeakCE H D c A b ↔
      sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}) =
        sInf ((c ⬝ᵥ ·) ''
          {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x ∧ x ∈ D}) := by
  refine ⟨weakCE_sInf_eq_sInf_inter, fun heq ↦ ?_⟩
  have hleastRes : IsLeast
      ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x ∧ x ∈ D})
      (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, ⟨hxStarFeas, hxStarD⟩, rfl⟩, fun _ ⟨z, ⟨hzFeas, hzD⟩, hzEq⟩ ↦
      hzEq ▸ hxStarOpt z hzD hzFeas⟩
  have hval : c ⬝ᵥ xStar = c ⬝ᵥ x₀ := by
    rw [← hleastRes.csInf_eq, ← heq, ← hx₀Opt.dotProduct_eq_sInf]
  exact isWeakCE_of_restricted_optimal_eq hp hxStarFeas hxStarD hx₀Opt hval

end FeasibilityTests

/-! ### Reduced diet problem and `WCEP ≤ SCEP` -/

section ReducedDietAndComparison

noncomputable section

/-- Constraint matrix `A` for the reduced diet problem (`A *ᵥ x ≥ b`), combining energy, protein,
and fat lower bounds with upper bounds `-x_j ≥ -100` for two suppliers and three products. -/
def reducedDietA : Matrix (Fin 9) (Fin 6) ℝ :=
  Matrix.of ![
    ![335, 360, 330, 335, 360, 330], ![20, 7, 12, 20, 7, 12], ![1, 1 / 2, 2, 1, 1 / 2, 2],
    ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1]]

/-- Definitional unfolding of `reducedDietA`. -/
theorem reducedDietA_def :
    reducedDietA = Matrix.of ![
      ![335, 360, 330, 335, 360, 330], ![20, 7, 12, 20, 7, 12], ![1, 1 / 2, 2, 1, 1 / 2, 2],
      ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1]] := (rfl)

/-- Right-hand side vector `b` for the reduced diet problem. -/
def reducedDietB : Fin 9 → ℝ := ![2100, 52.5, 35, -100, -100, -100, -100, -100, -100]

/-- Definitional unfolding of `reducedDietB`. -/
theorem reducedDietB_def :
    reducedDietB = ![2100, 52.5, 35, -100, -100, -100, -100, -100, -100] := (rfl)

/-- Present price vector `cHat` (per `100g`) for the reduced diet problem. -/
def reducedDietCHat : Fin 6 → ℝ := ![800, 1003, 300, 1434, 1336, 500]

/-- Definitional unfolding of `reducedDietCHat`. -/
theorem reducedDietCHat_def : reducedDietCHat = ![800, 1003, 300, 1434, 1336, 500] := (rfl)

/-- Present optimal food-basket vector `xHat` (`1750g` of wheat from Supplier 1). -/
def reducedDietXHat : Fin 6 → ℝ := ![0, 0, 17.5, 0, 0, 0]

/-- Definitional unfolding of `reducedDietXHat`. -/
theorem reducedDietXHat_def : reducedDietXHat = ![0, 0, 17.5, 0, 0, 0] := (rfl)

/-- Favored solution space `D = {x | 1 ≤ x_beans^2 ∧ 2.5 ≤ x_rice^2}` requiring at least `100g`
of beans and `250g` of rice from Supplier 2. -/
def reducedDietD : Set (Fin 6 → ℝ) := {x : Fin 6 → ℝ | 1 ≤ x 3 ∧ 2.5 ≤ x 4}

/-- Definitional unfolding of `reducedDietD`. -/
theorem reducedDietD_def : reducedDietD = {x : Fin 6 → ℝ | 1 ≤ x 3 ∧ 2.5 ≤ x 4} := (rfl)

@[simp, grind =]
theorem mem_reducedDietD_iff {x : Fin 6 → ℝ} : x ∈ reducedDietD ↔ 1 ≤ x 3 ∧ 2.5 ≤ x 4 := (Iff.rfl)

/-- Price-only mutable parameter space for Supplier 2: `A`, `b`, and Supplier 1 prices are fixed,
while each Supplier 2 price may vary within `±100%` of its present value. -/
def reducedDietPriceH : Set ((Fin 6 → ℝ) × Matrix (Fin 9) (Fin 6) ℝ × (Fin 9 → ℝ)) :=
  {p | p.2.1 = reducedDietA ∧ p.2.2 = reducedDietB ∧
    p.1 0 = reducedDietCHat 0 ∧ p.1 1 = reducedDietCHat 1 ∧ p.1 2 = reducedDietCHat 2 ∧
    0 ≤ p.1 3 ∧ p.1 3 ≤ 2 * reducedDietCHat 3 ∧ 0 ≤ p.1 4 ∧ p.1 4 ≤ 2 * reducedDietCHat 4 ∧
    0 ≤ p.1 5 ∧ p.1 5 ≤ 2 * reducedDietCHat 5}

/-- Definitional unfolding of `reducedDietPriceH`. -/
theorem reducedDietPriceH_def :
    reducedDietPriceH =
      {p | p.2.1 = reducedDietA ∧ p.2.2 = reducedDietB ∧
        p.1 0 = reducedDietCHat 0 ∧ p.1 1 = reducedDietCHat 1 ∧ p.1 2 = reducedDietCHat 2 ∧
        0 ≤ p.1 3 ∧ p.1 3 ≤ 2 * reducedDietCHat 3 ∧ 0 ≤ p.1 4 ∧ p.1 4 ≤ 2 * reducedDietCHat 4 ∧
        0 ≤ p.1 5 ∧ p.1 5 ≤ 2 * reducedDietCHat 5} := (rfl)

@[simp, grind =]
theorem mem_reducedDietPriceH_iff {p : (Fin 6 → ℝ) × Matrix (Fin 9) (Fin 6) ℝ × (Fin 9 → ℝ)} :
    p ∈ reducedDietPriceH ↔
      p.2.1 = reducedDietA ∧ p.2.2 = reducedDietB ∧
        p.1 0 = reducedDietCHat 0 ∧ p.1 1 = reducedDietCHat 1 ∧ p.1 2 = reducedDietCHat 2 ∧
        0 ≤ p.1 3 ∧ p.1 3 ≤ 2 * reducedDietCHat 3 ∧ 0 ≤ p.1 4 ∧ p.1 4 ≤ 2 * reducedDietCHat 4 ∧
        0 ≤ p.1 5 ∧ p.1 5 ≤ 2 * reducedDietCHat 5 := (Iff.rfl)

end

private lemma reducedDiet_fat_ge {x : Fin 6 → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB x) :
    35 ≤ x 0 + (1 / 2 : ℝ) * x 1 + 2 * x 2 + x 3 + (1 / 2 : ℝ) * x 4 + 2 * x 5 := by
  have hfat := hx.le_mulVec 2
  rw [reducedDietA_def, reducedDietB_def] at hfat
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfat
  linarith

private lemma reducedDietXHat_feasible :
    LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB reducedDietXHat := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, reducedDietA_def, reducedDietB_def,
    reducedDietXHat_def]
  refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num⟩
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num

/-- In the reduced diet problem, `reducedDietXHat` is the unique optimal solution with objective
value `5250`, and it does not belong to the favored set `reducedDietD`. -/
theorem reducedDiet_present_optimal :
    LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB reducedDietCHat
      reducedDietXHat ∧
    (∀ x : Fin 6 → ℝ,
      LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB reducedDietCHat x →
        x = reducedDietXHat) ∧
    reducedDietCHat ⬝ᵥ reducedDietXHat = 5250 ∧
    reducedDietXHat ∉ reducedDietD := by
  have hval : reducedDietCHat ⬝ᵥ reducedDietXHat = 5250 := by
    rw [reducedDietCHat_def, reducedDietXHat_def]
    simp only [dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hopt : LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB reducedDietCHat
      reducedDietXHat := ⟨reducedDietXHat_feasible, fun x hx ↦ by
    rw [hval, reducedDietCHat_def]
    simp only [dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith [reducedDiet_fat_ge hx, hx.nonneg 0, hx.nonneg 1, hx.nonneg 3,
      hx.nonneg 4, hx.nonneg 5]⟩
  refine ⟨hopt, fun x hx ↦ ?_, hval, by simp [reducedDietXHat_def]⟩
  have hle : reducedDietCHat ⬝ᵥ x ≤ 5250 := hval ▸ hx.le_dotProduct reducedDietXHat_feasible
  rw [reducedDietCHat_def] at hle
  simp only [dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hle
  have hfat := reducedDiet_fat_ge hx.isIneqPrimalFeasible
  have hx0 := hx.isIneqPrimalFeasible.nonneg 0; have hx1 := hx.isIneqPrimalFeasible.nonneg 1
  have hx3 := hx.isIneqPrimalFeasible.nonneg 3; have hx4 := hx.isIneqPrimalFeasible.nonneg 4
  have hx5 := hx.isIneqPrimalFeasible.nonneg 5
  have h0 : x 0 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith
  have h3 : x 3 = 0 := by linarith
  have h4 : x 4 = 0 := by linarith
  have h5 : x 5 = 0 := by linarith
  have h2 : x 2 = 17.5 := by linarith
  ext j; rw [reducedDietXHat_def]; fin_cases j <;> simp [h0, h1, h2, h3, h4, h5]

/-- Price-only weak CE witness for the reduced diet problem: lowering Supplier 2's bean and rice
prices to `150` and `75` yields a weak CE (witnessed by `![0, 0, 0, 1, 68, 0] ∈ reducedDietD`)
that is not a strong CE because `reducedDietXHat ∉ reducedDietD` remains optimal. -/
theorem reducedDiet_price_weakCE_witness :
    let cWeak : Fin 6 → ℝ := ![800, 1003, 300, 150, 75, 500]
    IsWeakCE reducedDietPriceH reducedDietD cWeak reducedDietA reducedDietB ∧
      ¬ IsStrongCE reducedDietPriceH reducedDietD cWeak reducedDietA reducedDietB := by
  intro cWeak
  have hcMem : (cWeak, reducedDietA, reducedDietB) ∈ reducedDietPriceH := by
    rw [mem_reducedDietPriceH_iff, reducedDietCHat_def]
    simp only [cWeak, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlb : ∀ x : Fin 6 → ℝ,
      LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB x →
        5250 ≤ cWeak ⬝ᵥ x := fun x hx ↦ by
    simp only [cWeak, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith [reducedDiet_fat_ge hx, hx.nonneg 0, hx.nonneg 1, hx.nonneg 5]
  let xWeak : Fin 6 → ℝ := ![0, 0, 0, 1, 68, 0]
  have hxWeakFeas : LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB xWeak := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, reducedDietA_def, reducedDietB_def]
    refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [xWeak]⟩
    fin_cases i <;> simp [xWeak, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  have hxWeakVal : cWeak ⬝ᵥ xWeak = 5250 := by
    simp only [cWeak, xWeak, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hxHatVal : cWeak ⬝ᵥ reducedDietXHat = 5250 := by
    rw [reducedDietXHat_def]
    simp only [cWeak, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  refine ⟨isWeakCE_iff.mpr ⟨hcMem, xWeak, ⟨hxWeakFeas, fun x hx ↦ hxWeakVal.trans_le (hlb x hx)⟩,
    ?_⟩, fun hstrong ↦ reducedDiet_present_optimal.2.2.2 ((isStrongCE_iff.mp hstrong).2 _
      ⟨reducedDietXHat_feasible, fun x hx ↦ hxHatVal.trans_le (hlb x hx)⟩)⟩
  simp only [mem_reducedDietD_iff, xWeak, Fin.isValue, Matrix.cons_val]; norm_num

/-- Price-only relative CE witness (`α = 1`) for the reduced diet problem: lowering only Supplier
2's wheat price to `3808 / 131` yields a relative CE (witnessed by
`![0, 0, 0, 1, 5 / 2, 131 / 8] ∈ reducedDietD` with exact cost `5250`), whereas the unrestricted LP
has unique optimal solution `![0, 0, 0, 0, 0, 35 / 2] ∉ reducedDietD` with strictly lower cost, so
this price vector is not a weak CE. -/
theorem reducedDiet_price_relativeCE_witness :
    let cRel : Fin 6 → ℝ := ![800, 1003, 300, 1434, 1336, 3808 / 131]
    let xD : Fin 6 → ℝ := ![0, 0, 0, 1, 5 / 2, 131 / 8]
    let xUnres : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 35 / 2]
    IsRelativeCE reducedDietPriceH reducedDietD reducedDietCHat reducedDietXHat 1 cRel
        reducedDietA reducedDietB ∧
      LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB cRel xUnres ∧
      (∀ x : Fin 6 → ℝ,
        LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB cRel x → x = xUnres) ∧
      xUnres ∉ reducedDietD ∧
      cRel ⬝ᵥ xUnres < cRel ⬝ᵥ xD ∧
      ¬ IsWeakCE reducedDietPriceH reducedDietD cRel reducedDietA reducedDietB := by
  intro cRel xD xUnres
  have hcMem : (cRel, reducedDietA, reducedDietB) ∈ reducedDietPriceH := by
    rw [mem_reducedDietPriceH_iff, reducedDietCHat_def]
    simp only [cRel, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hxDFeas : LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB xD := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, reducedDietA_def, reducedDietB_def]
    refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [xD]⟩
    fin_cases i <;> simp [xD, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  have hxDVal : cRel ⬝ᵥ xD = 5250 := by
    simp only [cRel, xD, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hxDD : xD ∈ reducedDietD := by
    simp only [mem_reducedDietD_iff, xD, Fin.isValue, Matrix.cons_val]; norm_num
  have hxUnresFeas : LinearProgramming.IsIneqPrimalFeasible reducedDietA reducedDietB xUnres := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, reducedDietA_def, reducedDietB_def]
    refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [xUnres]⟩
    fin_cases i <;> simp [xUnres, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  have hxUnresVal : cRel ⬝ᵥ xUnres = 66640 / 131 := by
    simp only [cRel, xUnres, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hUnresOpt : LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB cRel xUnres :=
    ⟨hxUnresFeas, fun x hx ↦ by
      rw [hxUnresVal]
      simp only [cRel, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith [reducedDiet_fat_ge hx, hx.nonneg 0, hx.nonneg 1, hx.nonneg 2, hx.nonneg 3,
        hx.nonneg 4]⟩
  have hUnresUniq : ∀ x : Fin 6 → ℝ,
      LinearProgramming.IsIneqPrimalOptimal reducedDietA reducedDietB cRel x → x = xUnres := by
    intro x hx
    have hle : cRel ⬝ᵥ x ≤ 66640 / 131 := hxUnresVal ▸ hx.le_dotProduct hxUnresFeas
    simp only [cRel, dotProduct, Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hle
    have hfat := reducedDiet_fat_ge hx.isIneqPrimalFeasible
    have hx0 := hx.isIneqPrimalFeasible.nonneg 0; have hx1 := hx.isIneqPrimalFeasible.nonneg 1
    have hx2 := hx.isIneqPrimalFeasible.nonneg 2; have hx3 := hx.isIneqPrimalFeasible.nonneg 3
    have hx4 := hx.isIneqPrimalFeasible.nonneg 4
    have h0 : x 0 = 0 := by linarith
    have h1 : x 1 = 0 := by linarith
    have h2 : x 2 = 0 := by linarith
    have h3 : x 3 = 0 := by linarith
    have h4 : x 4 = 0 := by linarith
    have h5 : x 5 = 35 / 2 := by linarith
    ext j; fin_cases j <;> simp [xUnres, h0, h1, h2, h3, h4, h5]
  have hxUnresNotD : xUnres ∉ reducedDietD := by
    simp only [mem_reducedDietD_iff, xUnres, Fin.isValue, Matrix.cons_val]; norm_num
  refine ⟨isRelativeCE_iff.mpr ⟨hcMem, xD, hxDFeas, ?_, hxDD⟩, hUnresOpt, hUnresUniq,
    hxUnresNotD, by rw [hxUnresVal, hxDVal]; norm_num, ?_⟩
  · rw [hxDVal, one_mul, reducedDiet_present_optimal.2.2.1]
  · intro hweak
    obtain ⟨_, x, hxOpt, hxD'⟩ := isWeakCE_iff.mp hweak
    exact hxUnresNotD (hUnresUniq x hxOpt ▸ hxD')

/-- The infimal objective value of `WCEP` is always at most that of nonempty-optimal-set strong
counterfactual explanations. -/
theorem sInf_wcep_le_sInf_isNonemptyStrongCE {m n : Type*} [Fintype n]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ)
    (hbdd : BddBelow {v : ℝ | ∃ c A b x, wcepFeasible H D c A b x ∧ v = δ (c, A, b)})
    (hne : {v : ℝ | ∃ c A b, IsNonemptyStrongCE H D c A b ∧ v = δ (c, A, b)}.Nonempty) :
    sInf {v : ℝ | ∃ c A b x, wcepFeasible H D c A b x ∧ v = δ (c, A, b)} ≤
      sInf {v : ℝ | ∃ c A b, IsNonemptyStrongCE H D c A b ∧ v = δ (c, A, b)} :=
  csInf_le_csInf hbdd hne fun _ ⟨c, A, b, hstrong, hv⟩ ↦ by
    obtain ⟨hp, x, hxOpt, hxD⟩ := isWeakCE_iff.mp hstrong.to_isWeakCE
    exact ⟨c, A, b, x, wcepFeasible_iff.mpr ⟨hp, hxOpt, hxD⟩, hv⟩

/-- When every parameter triple `(c, A, b) ∈ H` admits an optimal LP solution, the infimal
objective value of `WCEP` is at most that of literal `SCEP`. -/
theorem sInf_wcep_le_sInf_scep {m n : Type*} [Fintype n]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ)
    (hex : ∀ c A b, (c, A, b) ∈ H →
      ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x)
    (hbdd : BddBelow {v : ℝ | ∃ c A b x, wcepFeasible H D c A b x ∧ v = δ (c, A, b)})
    (hne : {v : ℝ | ∃ c A b, IsStrongCE H D c A b ∧ v = δ (c, A, b)}.Nonempty) :
    sInf {v : ℝ | ∃ c A b x, wcepFeasible H D c A b x ∧ v = δ (c, A, b)} ≤
      sInf {v : ℝ | ∃ c A b, IsStrongCE H D c A b ∧ v = δ (c, A, b)} :=
  csInf_le_csInf hbdd hne fun _ ⟨c, A, b, hstrong, hv⟩ ↦ by
    have hweak := hstrong.to_isWeakCE_of_exists_optimal (hex c A b (isStrongCE_iff.mp hstrong).1)
    obtain ⟨hp, x, hxOpt, hxD⟩ := isWeakCE_iff.mp hweak
    exact ⟨c, A, b, x, wcepFeasible_iff.mpr ⟨hp, hxOpt, hxD⟩, hv⟩

end ReducedDietAndComparison

end Papers.arxiv_2405_15431
