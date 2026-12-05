module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_10334.PermutationCycleIndex
public import Papers.arxiv_2410_10334.Spectrum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Perm.Centralizer
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Edge-Colored Magical Squares, Kőnig Surjectivity, Importance Sampling, and $f(n, 2)$

Formalizes Section 3, Section 2's $f(n, 2)$ formula, and Kőnig surjectivity of
Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`).

## Main declarations

* `\label{card}`: `ColoredMagicSquare`, `forgetColors`, `equivPermTuple`, `bluePerm`, `redPerm`,
  `equivPermPair`, `card_coloredMagicSquare`, `card_coloredMagicSquare_two`.
* Kőnig surjectivity: `forgetColors_surjective`.
* `\label{card3}`: `reachable_toGraph_inl_iff`, `componentCount_forgetColors_eq_permCycleCount`,
  `totalComponents_forgetColors`, `largestComponentSize_forgetColors_eq_sup`,
  `uniformColoredMagicSquare`, `map_equivPermPair_uniformColoredMagicSquare`,
  `hasLaw_bluePerm_uniformColoredMagicSquare`, `hasLaw_redPerm_uniformColoredMagicSquare`,
  `indepFun_bluePerm_redPerm_uniformColoredMagicSquare`,
  `map_redPerm_mul_inv_bluePerm_uniformColoredMagicSquare`,
  `map_componentCount_uniformColoredMagicSquare`, `map_componentCountVec_uniformColoredMagicSquare`.
* `\label{card2}` & $f(n, 2)$: `entry_le_one_of_isIrreducibleComponent_two`,
  `fiberForgetColorsEquiv`, `card_fiber_forgetColors`, `card_fiber_forgetColors_eq_sub`,
  `irreducibleCount_two_one`, `two_mul_irreducibleCount_two`, `irreducibleCount_two`.
* `\label{simul}`, `\label{resimport}`: `coloredPushforwardMeasure`,
  `uniformMagicSquare_real_singleton_eq_mul_coloredPushforward`, `permPairMeasure`, `isSampleTerm`,
  `isEstimator`, `integral_isEstimator_eq`, `variance_isEstimator_eq`,
  `tendsto_prob_abs_isEstimator_sub_integral`, `integral_uniformMagicSquare_eq_perm_weighted`,
  `magicSquareCount_two_div_sq_factorial_eq_integral`,
  `integral_uniformMagicSquare_eq_div_perm_weighted`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Sections 2–3):

* Section 3 `\label{card}` & Remark (`L398–405, L600–602`): `ColoredMagicSquare`,
  `forgetColors`, `equivPermTuple`, `equivPermPair`, `card_coloredMagicSquare`,
  `card_coloredMagicSquare_two`, `forgetColors_surjective`.
* Section 3 `\label{card3}` (`L406–415`): `componentCount_forgetColors_eq_permCycleCount`,
  `totalComponents_forgetColors`, `largestComponentSize_forgetColors_eq_sup`,
  `hasLaw_bluePerm_uniformColoredMagicSquare`, `hasLaw_redPerm_uniformColoredMagicSquare`,
  `indepFun_bluePerm_redPerm_uniformColoredMagicSquare`,
  `map_componentCountVec_uniformColoredMagicSquare`.
* Section 3 `\label{card2}` & Section 2 $f(n, 2)$ (`L416–430`): `fiberForgetColorsEquiv`,
  `card_fiber_forgetColors`, `card_fiber_forgetColors_eq_sub`, `two_mul_irreducibleCount_two`,
  `irreducibleCount_two`.
* Section 3 `\label{alg}` & `\label{resimport}` (`L439–456`): `coloredPushforwardMeasure`,
  `isEstimator`, `integral_isEstimator_eq`, `variance_isEstimator_eq`,
  `tendsto_prob_abs_isEstimator_sub_integral`, `integral_uniformMagicSquare_eq_perm_weighted`,
  `integral_uniformMagicSquare_eq_div_perm_weighted`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Graph Matrix

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Edge-Colored Magical Squares $\mathcal{M}^*(n, r)$ and Cardinality -/

section ColoredMagicSquare

/-- Edge-colored `r`-regular balanced bipartite multigraphs $\mathcal{M}^*(n, r)$ on `2 * n`
vertices, represented as `r`-tuples of 1-factors `MagicSquare n 1`. -/
def ColoredMagicSquare (n r : ℕ) : Type := Fin r → MagicSquare n 1

theorem coloredMagicSquare_def (n r : ℕ) :
    ColoredMagicSquare n r = (Fin r → MagicSquare n 1) := rfl
@[ext] theorem ColoredMagicSquare.ext {n r : ℕ} {G₁ G₂ : ColoredMagicSquare n r}
    (h : ∀ c : Fin r, G₁ c = G₂ c) : G₁ = G₂ := funext h
instance ColoredMagicSquare.instDecidableEq (n r : ℕ) : DecidableEq (ColoredMagicSquare n r) :=
  inferInstanceAs (DecidableEq (Fin r → MagicSquare n 1))
instance ColoredMagicSquare.instFintype (n r : ℕ) : Fintype (ColoredMagicSquare n r) :=
  inferInstanceAs (Fintype (Fin r → MagicSquare n 1))
instance ColoredMagicSquare.instNonempty (n r : ℕ) : Nonempty (ColoredMagicSquare n r) :=
  inferInstanceAs (Nonempty (Fin r → MagicSquare n 1))
instance ColoredMagicSquare.instMeasurableSpace (n r : ℕ) :
    MeasurableSpace (ColoredMagicSquare n r) := ⊤
instance ColoredMagicSquare.instMeasurableSingletonClass (n r : ℕ) :
    MeasurableSingletonClass (ColoredMagicSquare n r) := ⟨fun _ ↦ trivial⟩

/-- Color-forgetting map $\psi : \mathcal{M}^*(n, r) \to \mathcal{M}(n, r)$. -/
def forgetColors {n r : ℕ} (G : ColoredMagicSquare n r) : MagicSquare n r :=
  ⟨∑ c : Fin r, (G c).1, ⟨fun i ↦ by
      simp only [Matrix.sum_apply]; rw [Finset.sum_comm]; simp [fun c ↦ (G c).2.rowSum i],
    fun j ↦ by
      simp only [Matrix.sum_apply]; rw [Finset.sum_comm]; simp [fun c ↦ (G c).2.colSum j]⟩⟩

@[simp, grind =] theorem forgetColors_apply {n r : ℕ} (G : ColoredMagicSquare n r) (i j : Fin n) :
    (forgetColors G).1 i j = ∑ c : Fin r, (G c).1 i j := by
  change (∑ c : Fin r, (G c).1) i j = _; simp only [Matrix.sum_apply]

/-- Canonical equivalence `ColoredMagicSquare n r ≃ (Fin r → Equiv.Perm (Fin n))`. -/
noncomputable def equivPermTuple (n r : ℕ) :
    ColoredMagicSquare n r ≃ (Fin r → Equiv.Perm (Fin n)) where
  toFun G c := magicSquareOneEquivPerm n (G c)
  invFun π c := (magicSquareOneEquivPerm n).symm (π c)
  left_inv G := ColoredMagicSquare.ext fun c ↦ (magicSquareOneEquivPerm n).symm_apply_apply (G c)
  right_inv π := funext fun c ↦ (magicSquareOneEquivPerm n).apply_symm_apply (π c)

/-- Blue (`0`-th color) permutation of `G : ColoredMagicSquare n 2`. -/
noncomputable def bluePerm {n : ℕ} (G : ColoredMagicSquare n 2) : Equiv.Perm (Fin n) :=
  magicSquareOneEquivPerm n (G 0)
/-- Red (`1`-st color) permutation of `G : ColoredMagicSquare n 2`. -/
noncomputable def redPerm {n : ℕ} (G : ColoredMagicSquare n 2) : Equiv.Perm (Fin n) :=
  magicSquareOneEquivPerm n (G 1)
theorem bluePerm_def {n : ℕ} (G : ColoredMagicSquare n 2) :
    bluePerm G = magicSquareOneEquivPerm n (G 0) := rfl
theorem redPerm_def {n : ℕ} (G : ColoredMagicSquare n 2) :
    redPerm G = magicSquareOneEquivPerm n (G 1) := rfl

theorem forgetColors_two_apply {n : ℕ} (G : ColoredMagicSquare n 2) (i j : Fin n) :
    (forgetColors G).1 i j =
      (if bluePerm G i = j then 1 else 0) + (if redPerm G i = j then 1 else 0) := by
  rw [forgetColors_apply, Fin.sum_univ_two, bluePerm_def, redPerm_def,
    apply_magicSquareOneEquivPerm_eq_ite, apply_magicSquareOneEquivPerm_eq_ite]

/-- Canonical bijection $\varphi : \mathcal{M}^*(n, 2) \simeq \mathfrak{S}_n \times \mathfrak{S}_n$.
-/
noncomputable def equivPermPair (n : ℕ) :
    ColoredMagicSquare n 2 ≃ Equiv.Perm (Fin n) × Equiv.Perm (Fin n) where
  toFun G := (bluePerm G, redPerm G)
  invFun p c :=
    if c = 0 then (magicSquareOneEquivPerm n).symm p.1 else (magicSquareOneEquivPerm n).symm p.2
  left_inv G := by ext c; fin_cases c <;> simp [bluePerm_def, redPerm_def]
  right_inv p := Prod.ext (by simp [bluePerm]) (by simp [redPerm])

@[simp] theorem equivPermPair_apply {n : ℕ} (G : ColoredMagicSquare n 2) :
    equivPermPair n G = (bluePerm G, redPerm G) := rfl
@[simp] theorem bluePerm_equivPermPair_symm {n : ℕ}
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    bluePerm ((equivPermPair n).symm p) = p.1 :=
  congrArg Prod.fst ((equivPermPair n).apply_symm_apply p)
@[simp] theorem redPerm_equivPermPair_symm {n : ℕ}
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    redPerm ((equivPermPair n).symm p) = p.2 :=
  congrArg Prod.snd ((equivPermPair n).apply_symm_apply p)

/-- Lemma `\label{card}`: $\lvert \mathcal{M}^*(n, r) \rvert = (n!)^r$. -/
theorem card_coloredMagicSquare (n r : ℕ) :
    Fintype.card (ColoredMagicSquare n r) = (n.factorial) ^ r := by
  rw [Fintype.card_congr (equivPermTuple n r), Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]
/-- Lemma `\label{card}` for $r = 2$: $\lvert \mathcal{M}^*(n, 2) \rvert = (n!)^2$. -/
theorem card_coloredMagicSquare_two (n : ℕ) :
    Fintype.card (ColoredMagicSquare n 2) = (n.factorial) ^ 2 := card_coloredMagicSquare n 2

end ColoredMagicSquare

/-! ### 2. Kőnig Surjectivity Remark via Hall's Marriage Theorem -/

section KonigSurjectivity

private theorem exists_perm_le_of_isMagicSquare {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 0 < A.1 i (σ i) := by
  classical
  let E : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ 0 < A.1 i j
  have hHall : ∀ T : Finset (Fin n), T.card ≤ (T.biUnion E).card := fun T ↦ by
    have hrow : r * T.card = ∑ i ∈ T, ∑ j ∈ E i, A.1 i j := by
      have hT : ∀ i ∈ T, ∑ j ∈ E i, A.1 i j = r := fun i _ ↦ by
        have hz : ∑ j ∈ (E i)ᶜ, A.1 i j = 0 := Finset.sum_eq_zero fun j hj ↦
          Nat.eq_zero_of_not_pos (by simpa [E] using Finset.mem_compl.mp hj)
        have := A.2.rowSum i; rwa [← Finset.sum_add_sum_compl (E i), hz, add_zero] at this
      rw [Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : ∑ i ∈ T, ∑ j ∈ E i, A.1 i j ≤ ∑ j ∈ T.biUnion E, ∑ i : Fin n, A.1 i j :=
      (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset
        (Finset.subset_biUnion_of_mem E hi)).trans (Finset.sum_comm.trans_le
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ T)))
    have hcol : ∑ j ∈ T.biUnion E, ∑ i : Fin n, A.1 i j = r * (T.biUnion E).card := by
      rw [Finset.sum_congr rfl (fun j _ ↦ A.2.colSum j), Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left (hrow.trans_le (hle.trans_eq hcol)) hr
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).mp hHall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
    fun i ↦ (Finset.mem_filter.mp (hf_mem i)).2⟩

/-- Kőnig's edge-coloring surjectivity remark: for every `1 ≤ r`, `forgetColors` is surjective. -/
theorem forgetColors_surjective {n r : ℕ} (hr : 1 ≤ r) :
    Function.Surjective (forgetColors (n := n) (r := r)) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro A
    let G₀ : ColoredMagicSquare n 1 := fun _ ↦ A
    refine ⟨G₀, ?_⟩
    ext i j; rw [forgetColors_apply]; simp [G₀]
  | succ k hk ih =>
    intro A; obtain ⟨σ, hσ⟩ := exists_perm_le_of_isMagicSquare (by omega : 1 ≤ k + 1) A
    let P : MagicSquare n 1 := (magicSquareOneEquivPerm n).symm σ
    have hPA : ∀ i j : Fin n, P.1 i j ≤ A.1 i j := fun i j ↦ by
      rw [magicSquareOneEquivPerm_symm_apply_entry]; split_ifs with hij
      · have := hσ i; rw [hij] at this; omega
      · exact Nat.zero_le _
    let Bmat : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦ A.1 i j - P.1 i j
    have hB : IsMagicSquare k Bmat := ⟨fun i ↦ by
      have hs : ∑ j : Fin n, Bmat i j + ∑ j : Fin n, P.1 i j = k + 1 := by
        rw [← Finset.sum_add_distrib]; simp_rw [Bmat, Matrix.of_apply, Nat.sub_add_cancel (hPA i _)]
        exact A.2.rowSum i
      have := P.2.rowSum i; omega, fun j ↦ by
      have hs : ∑ i : Fin n, Bmat i j + ∑ i : Fin n, P.1 i j = k + 1 := by
        rw [← Finset.sum_add_distrib]; simp_rw [Bmat, Matrix.of_apply, Nat.sub_add_cancel (hPA _ j)]
        exact A.2.colSum j
      have := P.2.colSum j; omega⟩
    obtain ⟨G', hG'⟩ := ih ⟨Bmat, hB⟩; let G : ColoredMagicSquare n (k + 1) := Fin.cases P G'
    refine ⟨G, ?_⟩; ext i j; rw [forgetColors_apply, Fin.sum_univ_succ]
    have hc : ∀ c : Fin k, G c.succ = G' c := fun _ ↦ rfl
    have hrest : ∑ c : Fin k, (G c.succ).1 i j = Bmat i j := by
      simp_rw [hc]
      simpa [forgetColors_apply] using congrFun (congrFun (congrArg Subtype.val hG') i) j
    change P.1 i j + ∑ c : Fin k, (G c.succ).1 i j = A.1 i j
    have := hPA i j; dsimp only [Bmat, Matrix.of_apply] at hrest; omega

end KonigSurjectivity

/-! ### 3. Cycle–Component Correspondence and Uniform Law for `r = 2` -/

section CycleComponentCorrespondence

private theorem cycleOrbit_eq_of_mem_cycleFactors {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) {x : Fin n} (hx : x ∈ c.support) :
    c.support = π.cycleOrbit x := by
  have hxπ := Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx)
  ext y; rw [Equiv.Perm.cycle_is_cycleOf hx hc, Equiv.Perm.mem_support_cycleOf_iff' hxπ,
    Equiv.Perm.mem_cycleOrbit_iff]

private theorem permCycleCount_eq_card_filter_image {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    permCycleCount π k = ((Finset.univ.image π.cycleOrbit).filter (·.card = k)).card := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [permCycleCount_zero]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ x rfl; rw [Equiv.Perm.card_cycleOrbit]; exact Nat.ne_of_gt (π.one_le_cycleLength x)
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [permCycleCount_one, Equiv.Perm.fixedPointCount_def]
    refine Finset.card_bij (fun x _ ↦ π.cycleOrbit x) (fun x hx ↦ ?_) (fun x₁ hx₁ _ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.Perm.card_cycleOrbit, Equiv.Perm.cycleLength_eq_one_iff]
      exact ⟨⟨x, rfl⟩, Equiv.Perm.mem_fixedPointFinset_iff.mp hx⟩
    · exact (Equiv.Perm.cycleOrbit_eq_iff_sameCycle.mp h).eq_of_left
        (Equiv.Perm.mem_fixedPointFinset_iff.mp hx₁)
    · obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hs; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      rw [Equiv.Perm.card_cycleOrbit, Equiv.Perm.cycleLength_eq_one_iff] at hc
      exact ⟨x, Equiv.Perm.mem_fixedPointFinset_iff.mpr hc, rfl⟩
  · rw [permCycleCount_of_two_le π (by omega), Equiv.Perm.CycleType.count_def,
      Fintype.card_subtype]
    refine Finset.card_bij (fun c _ ↦ c.1.support) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
      rw [cycleOrbit_eq_of_mem_cycleFactors c.2 hx]; exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
         by rw [← cycleOrbit_eq_of_mem_cycleFactors c.2 hx]; exact (Finset.mem_filter.mp hc).2⟩
    · obtain ⟨x, hx₁⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c₁.2).1.nonempty_support
      exact Subtype.ext ((Equiv.Perm.cycle_is_cycleOf hx₁ c₁.2).trans
        (Equiv.Perm.cycle_is_cycleOf (h ▸ hx₁) c₂.2).symm)
    · obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hs; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      have hxs : x ∈ π.support := Equiv.Perm.mem_support.mpr fun hfx ↦ by
        have : (π.cycleOrbit x).card = 1 := by
          rw [Equiv.Perm.card_cycleOrbit, Equiv.Perm.cycleLength_eq_one_iff]; exact hfx
        omega
      have hcm := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxs
      have hsp := cycleOrbit_eq_of_mem_cycleFactors hcm
        (by rw [Equiv.Perm.mem_support_cycleOf_iff]; exact ⟨.rfl, hxs⟩)
      exact ⟨⟨π.cycleOf x, hcm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsp, hc]⟩, hsp⟩

private theorem isLink_walk_sameCycle {n : ℕ} (G : ColoredMagicSquare n 2) :
    ∀ {u v : Fin n ⊕ Fin n}, (forgetColors G).toGraph.Walk u v →
      ((redPerm G)⁻¹ * bluePerm G).SameCycle
        (Sum.elim id (fun j ↦ (redPerm G)⁻¹ j) u) (Sum.elim id (fun j ↦ (redPerm G)⁻¹ j) v)
  | _, _, .nil => .rfl
  | _, _, .cons e h p => by
    refine .trans ?_ (isLink_walk_sameCycle G p)
    rw [isLink_toGraph_iff, forgetColors_two_apply] at h
    have hpos : bluePerm G e.1 = e.2.1 ∨ redPerm G e.1 = e.2.1 := by
      by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at h
    have step : ((redPerm G)⁻¹ * bluePerm G).SameCycle e.1 ((redPerm G)⁻¹ e.2.1) := by
      rcases hpos with hb | hr <;> [exact ⟨1, by simp [Equiv.Perm.mul_apply, hb]⟩;
        exact ⟨0, by simp [← hr]⟩]
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact step; exact step.symm]

/-- Two left vertices `.inl i` and `.inl i'` are connected in `(forgetColors G).toGraph` iff `i`
and `i'` lie in the same cycle of `(redPerm G)⁻¹ * bluePerm G`. -/
theorem reachable_toGraph_inl_iff {n : ℕ} (G : ColoredMagicSquare n 2) (i i' : Fin n) :
    (forgetColors G).toGraph.Reachable (.inl i) (.inl i') ↔
      ((redPerm G)⁻¹ * bluePerm G).SameCycle i i' := by
  constructor
  · intro h; obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp h; simpa using isLink_walk_sameCycle G p
  · intro hsc; let τ := (redPerm G)⁻¹ * bluePerm G
    have hstep : ∀ x : Fin n, (forgetColors G).toGraph.Reachable (.inl x) (.inl (τ x)) := fun x ↦
      (by rw [isLink_toGraph_iff, forgetColors_two_apply]; simp :
        (forgetColors G).toGraph.IsLink (x, bluePerm G x, 0) (.inl x)
          (.inr (bluePerm G x))).reachable.trans
      (by have : redPerm G (τ x) = bluePerm G x := by simp [τ, Equiv.Perm.mul_apply]
          rw [isLink_toGraph_iff, forgetColors_two_apply]; simp [this] :
        (forgetColors G).toGraph.IsLink (τ x, bluePerm G x, 0) (.inr (bluePerm G x))
          (.inl (τ x))).reachable
    have hpow : ∀ (k : ℕ) (x : Fin n),
        (forgetColors G).toGraph.Reachable (.inl x) (.inl ((τ ^ k) x)) := fun k x ↦ by
      induction k with | zero => exact .refl (by simp) | succ k ih =>
        simpa only [pow_succ', Equiv.Perm.mul_apply] using ih.trans (hstep _)
    obtain ⟨k, _, _, hk⟩ := hsc.exists_pow_eq; exact hk ▸ hpow k i

private theorem permCycleCount_inv_red_mul_blue {n : ℕ} (G : ColoredMagicSquare n 2) :
    permCycleCount ((redPerm G)⁻¹ * bluePerm G) =
      permCycleCount (redPerm G * (bluePerm G)⁻¹) := by
  ext k; have hconj : bluePerm G * ((redPerm G)⁻¹ * bluePerm G) * (bluePerm G)⁻¹ =
      (redPerm G * (bluePerm G)⁻¹)⁻¹ := by group
  rw [← permCycleCount_conj (bluePerm G), hconj, permCycleCount_inv]

private theorem leftVertexFinset_connectedComponent_eq_cycleOrbit {n : ℕ}
    (G : ColoredMagicSquare n 2) (i : Fin n) :
    leftVertexFinset ((forgetColors G).toGraph.connectedComponentOf (.inl i) (by simp)).1 =
      ((redPerm G)⁻¹ * bluePerm G).cycleOrbit i := by
  ext i'; rw [mem_leftVertexFinset_iff, Graph.mem_vertexSet_connectedComponentOf_iff,
    reachable_toGraph_inl_iff, Equiv.Perm.mem_cycleOrbit_iff]

/-- `componentCount (forgetColors G) k` equals `permCycleCount (redPerm G * (bluePerm G)⁻¹) k`. -/
theorem componentCount_forgetColors_eq_permCycleCount {n : ℕ} (G : ColoredMagicSquare n 2)
    (k : ℕ) :
    componentCount (forgetColors G) k = permCycleCount (redPerm G * (bluePerm G)⁻¹) k := by
  rw [← permCycleCount_inv_red_mul_blue, componentCount_def,
    permCycleCount_eq_card_filter_image]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun s hs ↦ ?_)
  · obtain ⟨hpm, hpc⟩ := Finset.mem_filter.mp hp
    have hirred := (mem_irreducibleComponentFinset_iff (forgetColors G) p).mp hpm
    obtain ⟨i, hi⟩ := hirred.1.1
    let C := irreducibleComponentEquivConnectedComponent (by decide : 1 ≤ 2)
      (forgetColors G) ⟨p, hirred⟩
    have hiV : (.inl i : Fin n ⊕ Fin n) ∈ V(C.1) := by
      change (.inl i : Fin n ⊕ Fin n) ∈ V((irreducibleComponentEquivConnectedComponent
        (by decide : 1 ≤ 2) (forgetColors G) ⟨p, hirred⟩).1); simp [hi]
    have hS : p.1 = leftVertexFinset C.1 := by ext x; simp [C]
    rw [hS, C.eq_connectedComponentOf hiV, leftVertexFinset_connectedComponent_eq_cycleOrbit]
      at hpc ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hpc⟩
  · have h₁ := (mem_irreducibleComponentFinset_iff (forgetColors G) p₁).mp
      (Finset.mem_filter.mp hp₁).1
    have h₂ := (mem_irreducibleComponentFinset_iff (forgetColors G) p₂).mp
      (Finset.mem_filter.mp hp₂).1
    have heq := eq_of_not_disjoint_left (by decide : 1 ≤ 2) h₁ h₂
      (by rw [h, Finset.disjoint_self_iff_empty]; exact h₂.1.1.ne_empty)
    exact Prod.ext heq.1 heq.2
  · obtain ⟨himg, hcard⟩ := Finset.mem_filter.mp hs; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg
    let C := (forgetColors G).toGraph.connectedComponentOf (.inl i) (by simp)
    refine ⟨(leftVertexFinset C.1, rightVertexFinset C.1), ?_,
      leftVertexFinset_connectedComponent_eq_cycleOrbit G i⟩
    rw [Finset.mem_filter, mem_irreducibleComponentFinset_iff]
    exact ⟨isIrreducibleComponent_of_connectedComponent (by decide : 1 ≤ 2) C,
      by rwa [leftVertexFinset_connectedComponent_eq_cycleOrbit]⟩

/-- `1`-component count of `forgetColors G` equals fixed points of `redPerm G * (bluePerm G)⁻¹`. -/
theorem componentCount_forgetColors_one {n : ℕ} (G : ColoredMagicSquare n 2) :
    componentCount (forgetColors G) 1 = (redPerm G * (bluePerm G)⁻¹).fixedPointCount := by
  rw [componentCount_forgetColors_eq_permCycleCount, permCycleCount_one]

/-- For `2 ≤ k`, `componentCount (forgetColors G) k` equals `k`-cycle multiplicity of
`redPerm G * (bluePerm G)⁻¹`. -/
theorem componentCount_forgetColors_of_two_le {n : ℕ} (G : ColoredMagicSquare n 2)
    {k : ℕ} (hk : 2 ≤ k) :
    componentCount (forgetColors G) k = (redPerm G * (bluePerm G)⁻¹).cycleType.count k := by
  rw [componentCount_forgetColors_eq_permCycleCount, permCycleCount_of_two_le _ hk]

/-- Total component count of `forgetColors G` equals `(redPerm G * (bluePerm G)⁻¹).totalCycleCount`.
-/
theorem totalComponents_forgetColors {n : ℕ} (G : ColoredMagicSquare n 2) :
    totalComponents (forgetColors G) = (redPerm G * (bluePerm G)⁻¹).totalCycleCount := by
  rw [totalComponents_def]; simp_rw [componentCount_forgetColors_eq_permCycleCount]
  rw [Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : redPerm G * (bluePerm G)⁻¹ = 1 := Subsingleton.elim _ _; simp [h1]
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by ext a; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), permCycleCount_one, add_comm]; congr 1
    rw [Finset.sum_congr rfl (fun k hk ↦ permCycleCount_of_two_le _ (Finset.mem_Icc.mp hk).1),
      ← Multiset.sum_count_eq_card]
    intro a ha; rw [Finset.mem_Icc]
    exact ⟨Equiv.Perm.two_le_of_mem_cycleType ha, by
      simpa using (Equiv.Perm.le_card_support_of_mem_cycleType ha).trans (Finset.card_le_univ _)⟩

/-- Largest component size of `forgetColors G` equals the supremum of cycle lengths of
`redPerm G * (bluePerm G)⁻¹`. -/
theorem largestComponentSize_forgetColors_eq_sup {n : ℕ} (G : ColoredMagicSquare n 2) :
    largestComponentSize (forgetColors G) =
      Finset.univ.sup (fun i : Fin n ↦ (redPerm G * (bluePerm G)⁻¹).cycleLength i) := by
  let σ := redPerm G * (bluePerm G)⁻¹
  have hpos : ∀ k, 0 < permCycleCount σ k ↔ ∃ i : Fin n, σ.cycleLength i = k := fun k ↦ by
    rw [permCycleCount_eq_card_filter_image, Finset.card_pos]
    simp [Finset.Nonempty, Equiv.Perm.card_cycleOrbit]
  rw [largestComponentSize_def]; simp_rw [componentCount_forgetColors_eq_permCycleCount]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount σ k} = ∅ := Set.eq_empty_of_forall_notMem
      fun k hk ↦ by obtain ⟨i, _⟩ := (hpos k).mp hk.2; exact Fin.elim0 i
    rw [hE]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount σ k}
    have hS_ne : S.Nonempty := ⟨σ.cycleLength ⟨0, hn⟩, σ.one_le_cycleLength _,
      (hpos _).mpr ⟨⟨0, hn⟩, rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨n, fun k hk ↦ by
      obtain ⟨i, rfl⟩ := (hpos k).mp hk.2
      simpa only [Fintype.card_fin] using σ.cycleLength_le_card i⟩
    refine le_antisymm (csSup_le hS_ne fun k hk ↦ ?_) ?_
    · obtain ⟨i, rfl⟩ := (hpos k).mp hk.2; exact Finset.le_sup (Finset.mem_univ i)
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : Fin n ↦ σ.cycleLength i)
      rw [hi₀]; exact le_csSup hS_bdd ⟨σ.one_le_cycleLength i₀, (hpos _).mpr ⟨i₀, rfl⟩⟩

/-- Uniform probability measure on `ColoredMagicSquare n r`. -/
noncomputable def uniformColoredMagicSquare (n r : ℕ) : Measure (ColoredMagicSquare n r) :=
  ProbabilityTheory.uniformOn Set.univ
theorem uniformColoredMagicSquare_def (n r : ℕ) :
    uniformColoredMagicSquare n r = ProbabilityTheory.uniformOn Set.univ := rfl
instance instIsProbabilityMeasureUniformColoredMagicSquare (n r : ℕ) :
    IsProbabilityMeasure (uniformColoredMagicSquare n r) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
@[simp] theorem uniformColoredMagicSquare_singleton {n r : ℕ} (G : ColoredMagicSquare n r) :
    uniformColoredMagicSquare n r {G} = ((n.factorial : ENNReal) ^ r)⁻¹ := by
  rw [uniformColoredMagicSquare_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp [card_coloredMagicSquare]

section UniformPermLaw

variable (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Lemma `\label{card3}` (product law): `(bluePerm, redPerm)` pushes forward to the product of
two independent uniform permutation measures. -/
theorem map_equivPermPair_uniformColoredMagicSquare :
    (uniformColoredMagicSquare n 2).map (equivPermPair n) =
      (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n)) := by
  rw [uniformColoredMagicSquare_def, (equivPermPair n).map_uniformOn_univ]
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Equiv.Perm.uniformMeasure_singleton,
    Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin, Set.singleton_prod_singleton,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp [Fintype.card_perm, Fintype.card_fin, ENNReal.mul_inv]

/-- Under `uniformColoredMagicSquare n 2`, `bluePerm` is uniformly distributed on `Perm (Fin n)`. -/
theorem hasLaw_bluePerm_uniformColoredMagicSquare : HasLaw (bluePerm (n := n))
    (Equiv.Perm.uniformMeasure (Fin n)) (uniformColoredMagicSquare n 2) :=
  ⟨(measurable_of_countable _).aemeasurable, by
    rw [show (bluePerm (n := n)) = Prod.fst ∘ equivPermPair n from rfl,
      ← Measure.map_map measurable_fst (measurable_of_countable _),
      map_equivPermPair_uniformColoredMagicSquare n, ← Measure.fst, Measure.fst_prod]⟩

/-- Under `uniformColoredMagicSquare n 2`, `redPerm` is uniformly distributed on `Perm (Fin n)`. -/
theorem hasLaw_redPerm_uniformColoredMagicSquare : HasLaw (redPerm (n := n))
    (Equiv.Perm.uniformMeasure (Fin n)) (uniformColoredMagicSquare n 2) :=
  ⟨(measurable_of_countable _).aemeasurable, by
    rw [show (redPerm (n := n)) = Prod.snd ∘ equivPermPair n from rfl,
      ← Measure.map_map measurable_snd (measurable_of_countable _),
      map_equivPermPair_uniformColoredMagicSquare n, ← Measure.snd, Measure.snd_prod]⟩

/-- Lemma `\label{card3}` (independence): `bluePerm` and `redPerm` are independent uniform
permutations under `uniformColoredMagicSquare n 2`. -/
theorem indepFun_bluePerm_redPerm_uniformColoredMagicSquare :
    IndepFun (bluePerm (n := n)) (redPerm (n := n)) (uniformColoredMagicSquare n 2) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hasLaw_bluePerm_uniformColoredMagicSquare n).aemeasurable
    (hasLaw_redPerm_uniformColoredMagicSquare n).aemeasurable,
    (hasLaw_bluePerm_uniformColoredMagicSquare n).map_eq,
    (hasLaw_redPerm_uniformColoredMagicSquare n).map_eq]
  exact map_equivPermPair_uniformColoredMagicSquare n

/-- Lemma `\label{card3}` (ratio law): `redPerm G * (bluePerm G)⁻¹` is uniformly distributed on
`Equiv.Perm (Fin n)` under `uniformColoredMagicSquare n 2`. -/
theorem map_redPerm_mul_inv_bluePerm_uniformColoredMagicSquare :
    (uniformColoredMagicSquare n 2).map (fun G ↦ redPerm G * (bluePerm G)⁻¹) =
      Equiv.Perm.uniformMeasure (Fin n) := by
  refine Measure.ext_of_singleton fun π₀ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton π₀),
    Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  have hpre : (fun G ↦ redPerm G * (bluePerm G)⁻¹) ⁻¹' {π₀} = ((Finset.univ.image
      (fun π : Equiv.Perm (Fin n) ↦ (equivPermPair n).symm (π, π₀ * π)) : Finset _) : Set _) := by
    ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨bluePerm G, (equivPermPair n).injective (by simp [← h])⟩,
      fun ⟨π, hπ⟩ ↦ by simp [← hπ]⟩
  rw [hpre, uniformColoredMagicSquare_def, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_image_of_injective _ (fun _ _ h ↦
      congrArg Prod.fst ((equivPermPair n).symm.injective h)),
    Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_coloredMagicSquare_two, Nat.cast_pow, sq]
  nth_rw 1 [← mul_one (n.factorial : ENNReal)]
  rw [ENNReal.mul_div_mul_left _ _ (by simp [Nat.factorial_ne_zero]) (ENNReal.natCast_ne_top _),
    one_div]

/-- Lemma `\label{card3}` (spectrum law): `componentCount` of `forgetColors G` has the same law as
`permCycleCount π` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem map_componentCount_uniformColoredMagicSquare :
    (uniformColoredMagicSquare n 2).map (fun G : ColoredMagicSquare n 2 ↦
        fun k ↦ componentCount (forgetColors G) k) =
      (Equiv.Perm.uniformMeasure (Fin n)).map (fun π k ↦ permCycleCount π k) := by
  have hcomp : (fun G : ColoredMagicSquare n 2 ↦ fun k ↦ componentCount (forgetColors G) k) =
      (fun π k ↦ permCycleCount π k) ∘ (fun G ↦ redPerm G * (bluePerm G)⁻¹) := by
    ext G k; exact componentCount_forgetColors_eq_permCycleCount G k
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_redPerm_mul_inv_bluePerm_uniformColoredMagicSquare n]

/-- Finite-tuple form of `\label{card3}`: `(χ₁, ..., χₙ)` of `forgetColors G` has the same law as
`(c₁, ..., cₙ)` under `Equiv.Perm.uniformMeasure`. -/
theorem map_componentCountVec_uniformColoredMagicSquare :
    (uniformColoredMagicSquare n 2).map (fun G : ColoredMagicSquare n 2 ↦ fun k : Fin n ↦
        componentCount (forgetColors G) (k.1 + 1)) =
      (Equiv.Perm.uniformMeasure (Fin n)).map
        (fun π (k : Fin n) ↦ permCycleCount π (k.1 + 1)) := by
  have hcomp : (fun G : ColoredMagicSquare n 2 ↦ fun k : Fin n ↦
        componentCount (forgetColors G) (k.1 + 1)) =
      (fun (π : Equiv.Perm (Fin n)) (k : Fin n) ↦ permCycleCount π (k.1 + 1)) ∘
        (fun G ↦ redPerm G * (bluePerm G)⁻¹) := by
    ext G k; exact componentCount_forgetColors_eq_permCycleCount G (k.1 + 1)
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_redPerm_mul_inv_bluePerm_uniformColoredMagicSquare n]

end UniformPermLaw

end CycleComponentCorrespondence

/-! ### 4. Fiber Cardinality and Exact Irreducible Count $f(n, 2)$ -/

section FiberCardinality

/-- Every entry inside an irreducible component of size `≥ 2` in `MagicSquare n 2` is `≤ 1`. -/
theorem entry_le_one_of_isIrreducibleComponent_two {n : ℕ} {A : MagicSquare n 2}
    {S T : Finset (Fin n)} (hST : IsIrreducibleComponent A S T) (hcard : 2 ≤ S.card)
    {i : Fin n} (hi : i ∈ S) {j : Fin n} (hj : j ∈ T) : A.1 i j ≤ 1 := by
  have hle : A.1 i j ≤ 2 := A.2.entry_le i j; by_contra hnot; have h2 : A.1 i j = 2 := by omega
  have h1c : IsComponent A {i} {j} :=
    ⟨Finset.singleton_nonempty i, rfl, ⟨fun ⟨x, hx⟩ ↦ by
      obtain rfl : x = i := Finset.mem_singleton.mp hx; simp [h2], fun ⟨y, hy⟩ ↦ by
      obtain rfl : y = j := Finset.mem_singleton.mp hy; simp [h2]⟩⟩
  have hSeq := (hST.2 {i} {j} h1c (Finset.singleton_subset_iff.mpr hi)
    (Finset.singleton_subset_iff.mpr hj)).1
  rw [← hSeq, Finset.card_singleton] at hcard; omega

private theorem perm_mem_right_iff {n : ℕ} {A : MagicSquare n 2} {G : ColoredMagicSquare n 2}
    {S T : Finset (Fin n)} (hST : IsComponent A S T)
    (σ : ColoredMagicSquare n 2 → Equiv.Perm (Fin n))
    (hpos : ∀ i : Fin n, 0 < A.1 i (σ G i)) (i : Fin n) : σ G i ∈ T ↔ i ∈ S :=
  ⟨fun hj ↦ by_contra fun hi ↦ (hpos i).ne' (hST.eq_zero_of_notMem_of_mem hi hj),
   fun hi ↦ by_contra fun hj ↦ (hpos i).ne' (hST.eq_zero_of_mem_of_notMem hi hj)⟩

private theorem blue_red_mem_right_iff {n : ℕ} {A : MagicSquare n 2} {G : ColoredMagicSquare n 2}
    (hG : forgetColors G = A) {S T : Finset (Fin n)} (hST : IsComponent A S T) (i : Fin n) :
    (bluePerm G i ∈ T ↔ i ∈ S) ∧ (redPerm G i ∈ T ↔ i ∈ S) :=
  ⟨perm_mem_right_iff hST bluePerm (fun x ↦ by
    have hA := congrFun (congrFun (congrArg Subtype.val hG) x) (bluePerm G x)
    rw [forgetColors_two_apply] at hA; simp only [↓reduceIte] at hA; omega) i,
   perm_mem_right_iff hST redPerm (fun x ↦ by
    have hA := congrFun (congrFun (congrArg Subtype.val hG) x) (redPerm G x)
    rw [forgetColors_two_apply] at hA; simp only [↓reduceIte] at hA; omega) i⟩

private theorem redPerm_ne_bluePerm_of_two_le {n : ℕ} {A : MagicSquare n 2}
    {G : ColoredMagicSquare n 2} (hG : forgetColors G = A) {S T : Finset (Fin n)}
    (hST : IsIrreducibleComponent A S T) (hcard : 2 ≤ S.card) {i : Fin n} (hi : i ∈ S) :
    redPerm G i ≠ bluePerm G i := fun heq ↦ by
  have hA := congrFun (congrFun (congrArg Subtype.val hG) i) (bluePerm G i)
  rw [forgetColors_two_apply, heq] at hA; simp only [↓reduceIte] at hA
  have := entry_le_one_of_isIrreducibleComponent_two hST hcard hi
    ((blue_red_mem_right_iff hG hST.1 i).1.mpr hi); omega

private theorem redPerm_eq_of_bluePerm_eq {n : ℕ} {G G' : ColoredMagicSquare n 2}
    (hGG' : forgetColors G = forgetColors G') (i : Fin n) (hblue : bluePerm G i = bluePerm G' i) :
    redPerm G i = redPerm G' i := by
  have hA := congrFun (congrFun (congrArg Subtype.val hGG') i) (redPerm G i)
  rw [forgetColors_two_apply, forgetColors_two_apply, hblue] at hA; simp only [↓reduceIte] at hA
  split_ifs at hA with h1 h2 h3 <;> first | exact h2.symm | exact h3.symm | omega

private theorem eq_on_component_of_bluePerm_eq {n : ℕ} {A : MagicSquare n 2}
    {G G' : ColoredMagicSquare n 2} (hG : forgetColors G = A) (hG' : forgetColors G' = A)
    {S T : Finset (Fin n)} (hST : IsIrreducibleComponent A S T)
    {i₀ : Fin n} (hi₀ : i₀ ∈ S) (hblue₀ : bluePerm G i₀ = bluePerm G' i₀) :
    ∀ i ∈ S, bluePerm G i = bluePerm G' i ∧ redPerm G i = redPerm G' i := by
  let τ := (redPerm G)⁻¹ * bluePerm G; have hGG' := hG.trans hG'.symm
  have hstep : ∀ x : Fin n, bluePerm G x = bluePerm G' x →
      bluePerm G (τ⁻¹ x) = bluePerm G' (τ⁻¹ x) := fun x hbx ↦ by
    have hrx := redPerm_eq_of_bluePerm_eq hGG' x hbx
    let j := redPerm G x; let y := (bluePerm G)⁻¹ j
    have hy_eq : τ⁻¹ x = y := by simp [τ, y, j, Equiv.Perm.mul_apply]
    rw [hy_eq]; have hA := congrFun (congrFun (congrArg Subtype.val hGG') y) j
    rw [forgetColors_two_apply, forgetColors_two_apply] at hA
    have hby : bluePerm G y = j := (bluePerm G).apply_symm_apply j
    simp only [hby, ↓reduceIte] at hA
    by_cases hby' : bluePerm G' y = j
    · exact hby.trans hby'.symm
    · simp only [hby', ↓reduceIte, zero_add] at hA
      by_cases hry : redPerm G y = j
      · simp only [hry, ↓reduceIte] at hA; split_ifs at hA; omega
      · have hry' : redPerm G' y ≠ j := fun h ↦ hry (((redPerm G').injective (h.trans hrx)) ▸ rfl)
        simp [hry, hry'] at hA
  have hpow : ∀ k : ℕ, bluePerm G ((τ⁻¹ ^ k) i₀) = bluePerm G' ((τ⁻¹ ^ k) i₀) := fun k ↦ by
    induction k with | zero => simpa using hblue₀ | succ k ih =>
      simpa only [pow_succ', Equiv.Perm.mul_apply] using hstep _ ih
  intro i hi
  have hCeq : (forgetColors G).toGraph.connectedComponentOf (.inl i₀) (by simp) =
      irreducibleComponentEquivConnectedComponent (by decide : 1 ≤ 2)
        (forgetColors G) ⟨(S, T), hG ▸ hST⟩ := Graph.ConnectedComponent.eq_of_mem_of_mem
    (Graph.mem_vertexSet_connectedComponentOf_self (by simp)) (by simp [hi₀])
  have hV := congrArg Graph.vertexSet (congrArg Subtype.val hCeq)
  have hC : S = τ.cycleOrbit i₀ := by
    rw [← leftVertexFinset_connectedComponent_eq_cycleOrbit G i₀]; ext x
    rw [mem_leftVertexFinset_iff, hV]; simp
  have hsc : τ⁻¹.SameCycle i₀ i := by
    rw [← Equiv.Perm.mem_cycleOrbit_iff, Equiv.Perm.cycleOrbit_inv, ← hC]
    exact hi
  obtain ⟨k, _, _, hk⟩ := hsc.exists_pow_eq
  rw [← hk]; exact ⟨hpow k, redPerm_eq_of_bluePerm_eq hGG' _ (hpow k)⟩

private theorem swap_blue_injective {n : ℕ} {A : MagicSquare n 2} {G₀ : ColoredMagicSquare n 2}
    (hG₀ : forgetColors G₀ = A) (swap : Fin n → Bool)
    (hconst : ∀ S T, IsIrreducibleComponent A S T → ∀ i₁ ∈ S, ∀ i₂ ∈ S, swap i₁ = swap i₂) :
    Function.Injective (fun i ↦ if swap i then redPerm G₀ i else bluePerm G₀ i) := by
  intro i₁ i₂ heq; dsimp only at heq
  obtain ⟨S₁, T₁, hST₁, hi₁⟩ := exists_isIrreducibleComponent_mem_left (by decide : 1 ≤ 2) A i₁
  obtain ⟨S₂, T₂, hST₂, hi₂⟩ := exists_isIrreducibleComponent_mem_left (by decide : 1 ≤ 2) A i₂
  have hf₁ : (if swap i₁ then redPerm G₀ i₁ else bluePerm G₀ i₁) ∈ T₁ := by
    cases hs : swap i₁ <;> [simpa [hs] using (blue_red_mem_right_iff hG₀ hST₁.1 i₁).1.mpr hi₁;
      simpa [hs] using (blue_red_mem_right_iff hG₀ hST₁.1 i₁).2.mpr hi₁]
  have hf₂ : (if swap i₂ then redPerm G₀ i₂ else bluePerm G₀ i₂) ∈ T₂ := by
    cases hs : swap i₂ <;> [simpa [hs] using (blue_red_mem_right_iff hG₀ hST₂.1 i₂).1.mpr hi₂;
      simpa [hs] using (blue_red_mem_right_iff hG₀ hST₂.1 i₂).2.mpr hi₂]
  have hSeq := (eq_of_not_disjoint_right (by decide : 1 ≤ 2) hST₁ hST₂
    (Finset.not_disjoint_iff.mpr ⟨_, hf₁, heq ▸ hf₂⟩)).1
  rw [hconst S₁ T₁ hST₁ i₁ hi₁ i₂ (hSeq ▸ hi₂)] at heq
  cases hs : swap i₂ <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at heq
  · exact (bluePerm G₀).injective heq
  · exact (redPerm G₀).injective heq

private theorem swap_const_and_eval {n : ℕ} {A : MagicSquare n 2}
    (b : {p : Finset (Fin n) × Finset (Fin n) //
      p ∈ irreducibleComponentFinset A ∧ 2 ≤ p.1.card} → Bool) :
    (∀ S T, IsIrreducibleComponent A S T → ∀ i₁ ∈ S, ∀ i₂ ∈ S,
      @decide (∃ p, i₁ ∈ p.1.1 ∧ b p = true) (Classical.propDecidable _) =
        @decide (∃ p, i₂ ∈ p.1.1 ∧ b p = true) (Classical.propDecidable _)) ∧
    (∀ p {i : Fin n}, i ∈ p.1.1 →
      @decide (∃ q, i ∈ q.1.1 ∧ b q = true) (Classical.propDecidable _) = b p) := by
  have hd : ∀ {S₁ T₁ S₂ T₂ : Finset (Fin n)} {i}, IsIrreducibleComponent A S₁ T₁ →
      IsIrreducibleComponent A S₂ T₂ → i ∈ S₁ → i ∈ S₂ → S₁ = S₂ ∧ T₁ = T₂ := fun h₁ h₂ a b ↦
    eq_of_not_disjoint_left (by decide : 1 ≤ 2) h₁ h₂ (Finset.not_disjoint_iff.mpr ⟨_, a, b⟩)
  refine ⟨fun S T hST i₁ hi₁ i₂ hi₂ ↦ ?_, fun p i hi ↦ ?_⟩
  · have heq : (∃ q, i₁ ∈ q.1.1 ∧ b q = true) ↔ (∃ q, i₂ ∈ q.1.1 ∧ b q = true) :=
      ⟨fun ⟨q, hq, hb⟩ ↦ ⟨q, (hd hST ((mem_irreducibleComponentFinset_iff A q.1).mp q.2.1)
          hi₁ hq).1 ▸ hi₂, hb⟩,
       fun ⟨q, hq, hb⟩ ↦ ⟨q, (hd hST ((mem_irreducibleComponentFinset_iff A q.1).mp q.2.1)
          hi₂ hq).1 ▸ hi₁, hb⟩⟩
    by_cases h1 : ∃ q, i₁ ∈ q.1.1 ∧ b q = true <;> simp [h1, heq.mp, ← heq]
  · by_cases hbp : b p = true
    · simp [show ∃ q, i ∈ q.1.1 ∧ b q = true from ⟨p, hi, hbp⟩, hbp]
    · have hno : ¬ ∃ q, i ∈ q.1.1 ∧ b q = true := fun ⟨q, hqi, hbq⟩ ↦ by
        have hST := hd ((mem_irreducibleComponentFinset_iff A p.1).mp p.2.1)
          ((mem_irreducibleComponentFinset_iff A q.1).mp q.2.1) hi hqi
        exact hbp ((Subtype.ext (Prod.ext hST.1 hST.2) : p = q) ▸ hbq)
      simp [hno, Bool.eq_false_iff.mpr hbp]

/-- Explicit equivalence between `{G : ColoredMagicSquare n 2 // forgetColors G = A}` and
`Bool`-assignments on irreducible components of `A` of size `≥ 2`. -/
noncomputable def fiberForgetColorsEquiv {n : ℕ} (A : MagicSquare n 2) :
    {G : ColoredMagicSquare n 2 // forgetColors G = A} ≃
      (∀ _ : {p : Finset (Fin n) × Finset (Fin n) //
        p ∈ irreducibleComponentFinset A ∧ 2 ≤ p.1.card}, Bool) :=
  let P := {p : Finset (Fin n) × Finset (Fin n) // p ∈ irreducibleComponentFinset A ∧ 2 ≤ p.1.card}
  let G₀ := (forgetColors_surjective (n := n) (r := 2) (by decide) A).choose
  let hG₀ : forgetColors G₀ = A :=
    (forgetColors_surjective (n := n) (r := 2) (by decide) A).choose_spec
  let swap (b : P → Bool) (i : Fin n) : Bool :=
    @decide (∃ p, i ∈ p.1.1 ∧ b p = true) (Classical.propDecidable _)
  have hsw₀ : ∀ b : P → Bool, Function.Injective
      (fun i ↦ if swap b i then redPerm G₀ i else bluePerm G₀ i) := by
    intro b; exact swap_blue_injective hG₀ (swap b) (swap_const_and_eval b).1
  have hsw₁ : ∀ b : P → Bool, Function.Injective
      (fun i ↦ if !(swap b i) then redPerm G₀ i else bluePerm G₀ i) := by
    intro b; exact swap_blue_injective hG₀ (fun i ↦ !(swap b i)) fun S T hST i₁ hi₁ i₂ hi₂ ↦
      congrArg Bool.not ((swap_const_and_eval b).1 S T hST i₁ hi₁ i₂ hi₂)
  let flip (b : P → Bool) : ColoredMagicSquare n 2 := (equivPermPair n).symm
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hsw₀ b)),
     Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hsw₁ b)))
  have hflip_eq : ∀ b, forgetColors (flip b) = A := fun b ↦ by
    rw [← hG₀]; ext i j; simp only [flip, forgetColors_two_apply, bluePerm_equivPermPair_symm,
      redPerm_equivPermPair_symm, Equiv.ofBijective_apply]
    cases swap b i <;> simp [add_comm]
  have hblue_flip : ∀ b (p : P) {i : Fin n}, i ∈ p.1.1 →
      bluePerm (flip b) i = if b p then redPerm G₀ i else bluePerm G₀ i := fun b p i hi ↦ by
    have hs : swap b i = b p := (swap_const_and_eval b).2 p hi
    simp only [flip, bluePerm_equivPermPair_symm, Equiv.ofBijective_apply, hs]
  let idx (p : P) : Fin n :=
    p.1.1.min' ((mem_irreducibleComponentFinset_iff A p.1).mp p.2.1).1.1
  { toFun := fun G p ↦ @decide (bluePerm G.1 (idx p) ≠ bluePerm G₀ (idx p))
      (Classical.propDecidable _)
    invFun := fun b ↦ ⟨flip b, hflip_eq b⟩
    left_inv := fun G ↦ by
      apply Subtype.ext
      let b : P → Bool := fun p ↦
        @decide (bluePerm G.1 (idx p) ≠ bluePerm G₀ (idx p)) (Classical.propDecidable _)
      have hagree : ∀ i : Fin n,
          bluePerm (flip b) i = bluePerm G.1 i ∧ redPerm (flip b) i = redPerm G.1 i := fun i ↦ by
        obtain ⟨S, T, hST, hiS⟩ := exists_isIrreducibleComponent_mem_left (by decide : 1 ≤ 2) A i
        rcases eq_or_lt_of_le hST.1.one_le_card with h1 | hgt
        · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hST.1.2.1.symm.trans h1.symm)
          have hAij : A.1 i j = 2 := by
            have hr := hST.1.2.2.rowSum ⟨i, hiS⟩; simp_rw [Matrix.submatrix_apply] at hr
            rw [Finset.sum_coe_sort T (fun y ↦ A.1 i y), hj, Finset.sum_singleton] at hr; exact hr
          have hGij : ∀ H : ColoredMagicSquare n 2, forgetColors H = A →
              bluePerm H i = j ∧ redPerm H i = j := fun H hH ↦ by
            have hsum := congrFun (congrFun (congrArg Subtype.val hH) i) j
            rw [forgetColors_two_apply, hAij] at hsum; split_ifs at hsum with hb hr <;> omega
          obtain ⟨hb1, hr1⟩ := hGij (flip b) (hflip_eq b); obtain ⟨hb2, hr2⟩ := hGij G.1 G.2
          exact ⟨hb1.trans hb2.symm, hr1.trans hr2.symm⟩
        · let p : P := ⟨(S, T), (mem_irreducibleComponentFinset_iff A (S, T)).mpr hST, hgt⟩
          have hi₀S : idx p ∈ S := Finset.min'_mem S hST.1.1
          have hblue₀ : bluePerm (flip b) (idx p) = bluePerm G.1 (idx p) := by
            rw [hblue_flip b p hi₀S]
            by_cases hne : bluePerm G.1 (idx p) = bluePerm G₀ (idx p)
            · have hbf : b p = false := by simp [b, hne]
              simp [hbf, hne]
            · have hbt : b p = true := by simp [b, hne]
              have hsumG := congrFun (congrFun (congrArg Subtype.val G.2) (idx p))
                (bluePerm G.1 (idx p))
              rw [forgetColors_two_apply] at hsumG; simp only [↓reduceIte] at hsumG
              have hred₀ : redPerm G₀ (idx p) = bluePerm G.1 (idx p) := by
                by_contra hred
                have hA0 : A.1 (idx p) (bluePerm G.1 (idx p)) = 0 := by
                  have h := congrFun (congrFun (congrArg Subtype.val hG₀) (idx p))
                    (bluePerm G.1 (idx p))
                  rw [forgetColors_two_apply] at h; rw [← h]; simp [Ne.symm hne, hred]
                rw [hA0] at hsumG; split_ifs at hsumG; omega
              simp [hbt, hred₀]
          exact eq_on_component_of_bluePerm_eq (hflip_eq b) G.2 hST hi₀S hblue₀ i hiS
      exact (equivPermPair n).injective (Prod.ext (Equiv.Perm.ext fun i ↦ (hagree i).1)
        (Equiv.Perm.ext fun i ↦ (hagree i).2))
    right_inv := fun b ↦ by
      funext p; dsimp only; have hp := (mem_irreducibleComponentFinset_iff A p.1).mp p.2.1
      have hidx : idx p ∈ p.1.1 := Finset.min'_mem p.1.1 hp.1.1; rw [hblue_flip b p hidx]
      cases hbp : b p with | false => simp | true =>
        simp [redPerm_ne_bluePerm_of_two_le hG₀ hp p.2.2 hidx] }

/-- Lemma `\label{card2}`: fiber over `A : MagicSquare n 2` has cardinality
$2^{\sum_{k=2}^n \chi_k(A)}$. -/
theorem card_fiber_forgetColors {n : ℕ} (A : MagicSquare n 2) :
    Fintype.card {G : ColoredMagicSquare n 2 // forgetColors G = A} =
      2 ^ (∑ k ∈ Finset.Icc 2 n, componentCount A k) := by
  rw [Fintype.card_congr (fiberForgetColorsEquiv A), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype]; congr 1
  have hdisj : (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint
      (fun k ↦ (irreducibleComponentFinset A).filter (·.1.card = k)) := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun p hp₁ hp₂ ↦ hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hbi : (Finset.Icc 2 n).biUnion
      (fun k ↦ (irreducibleComponentFinset A).filter (·.1.card = k)) =
      (irreducibleComponentFinset A).filter (fun p ↦ 2 ≤ p.1.card) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨fun ⟨k, hk, hp, hpk⟩ ↦ ⟨hp, hpk ▸ hk.1⟩, fun ⟨hp, h2⟩ ↦
      ⟨p.1.card, ⟨h2, ((mem_irreducibleComponentFinset_iff A p).mp hp).1.card_le⟩, hp, rfl⟩⟩
  rw [show (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
      p ∈ irreducibleComponentFinset A ∧ 2 ≤ p.1.card) =
      (irreducibleComponentFinset A).filter (fun p ↦ 2 ≤ p.1.card) by ext p; simp,
    ← hbi, Finset.card_biUnion hdisj]; rfl

/-- Component-total form of `\label{card2}`: fiber cardinality equals $2^{C(A) - \chi_1(A)}$. -/
theorem card_fiber_forgetColors_eq_sub {n : ℕ} (A : MagicSquare n 2) :
    Fintype.card {G : ColoredMagicSquare n 2 // forgetColors G = A} =
      2 ^ (totalComponents A - componentCount A 1) := by
  rw [card_fiber_forgetColors]; congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [totalComponents_def]
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by ext a; simp; omega
    rw [totalComponents_def, hsplit, Finset.sum_insert (by simp)]; omega

/-- Section 2 base evaluation: $f(1, 2) = 1$. -/
theorem irreducibleCount_two_one : irreducibleCount 1 2 = 1 := irreducibleCount_one 2

private theorem totalCycleCount_eq_one_iff_cycleType_singleton {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) : σ.totalCycleCount = 1 ↔ σ.cycleType = {n} := by
  rw [Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]; constructor
  · intro hsum
    have hc_ne0 : σ.cycleType.card ≠ 0 := fun hc0 ↦ by
      rw [Equiv.Perm.card_cycleType_eq_zero] at hc0
      rw [hc0, Equiv.Perm.fixedPointCount_one, Fintype.card_fin] at hsum; omega
    have hfix0 : σ.fixedPointCount = 0 := by omega
    have hsupp : σ.support.card = n := by
      have h := σ.fixedPointCount_add_card_support
      rw [hfix0, zero_add, Fintype.card_fin] at h; exact h
    rw [(Equiv.Perm.card_cycleType_eq_one.mp (by omega)).cycleType, hsupp]
  · intro hct
    have hfix0 : σ.fixedPointCount = 0 := by
      rw [Equiv.Perm.fixedPointCount_eq_card_sub_card_support, Fintype.card_fin,
        ← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton, Nat.sub_self]
    rw [hct, Multiset.card_singleton, hfix0]

/-- Section 2 identity (`2 ≤ n`): $2 \cdot f(n, 2) = n!(n - 1)!$. -/
theorem two_mul_irreducibleCount_two {n : ℕ} (hn : 2 ≤ n) :
    2 * irreducibleCount n 2 = n.factorial * (n - 1).factorial := by
  have hfib : Fintype.card {G : ColoredMagicSquare n 2 // IsIrreducible (forgetColors G)} =
      2 * irreducibleCount n 2 := by
    let s := (Finset.univ : Finset (ColoredMagicSquare n 2)).filter
      (fun G ↦ IsIrreducible (forgetColors G))
    let t := (Finset.univ : Finset (MagicSquare n 2)).filter IsIrreducible
    have hsum := Finset.card_eq_sum_card_fiberwise (f := forgetColors) (s := s) (t := t)
      (fun G hG ↦ by simpa [s, t] using hG)
    have hterm : ∀ A ∈ t, (s.filter (fun G ↦ forgetColors G = A)).card = 2 := fun A hA ↦ by
      have hAirred : IsIrreducible A := (Finset.mem_filter.mp hA).2
      have htot1 := (isIrreducible_iff_totalComponents_eq_one (by decide : 1 ≤ 2) A).mp hAirred
      have hc1 : componentCount A 1 = 0 := by
        rw [componentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hcard
        have heq := hAirred.2.2 p.1 p.2 ((mem_irreducibleComponentFinset_iff A p).mp hp).1
          (Finset.subset_univ _) (Finset.subset_univ _)
        have : p.1.card = n := by rw [heq.1, Finset.card_univ, Fintype.card_fin]
        omega
      have hfilt : s.filter (fun G ↦ forgetColors G = A) =
          Finset.univ.filter (fun G : ColoredMagicSquare n 2 ↦ forgetColors G = A) := by
        ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hAirred, h⟩⟩
      rw [hfilt, ← Fintype.card_subtype, card_fiber_forgetColors_eq_sub A, htot1, hc1]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    have hsc : s.card =
        Fintype.card {G : ColoredMagicSquare n 2 // IsIrreducible (forgetColors G)} :=
      (Fintype.card_subtype _).symm
    have htc : t.card = irreducibleCount n 2 := by rw [irreducibleCount_def, Fintype.card_subtype]
    rw [← hsc, ← htc]; exact hsum
  have hperm : Fintype.card {G : ColoredMagicSquare n 2 // IsIrreducible (forgetColors G)} =
      n.factorial * (n - 1).factorial := by
    let e : {G : ColoredMagicSquare n 2 // IsIrreducible (forgetColors G)} ≃
        Equiv.Perm (Fin n) × {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}} :=
      { toFun := fun G ↦ ⟨bluePerm G.1, ⟨redPerm G.1 * (bluePerm G.1)⁻¹, by
          rw [← totalCycleCount_eq_one_iff_cycleType_singleton hn, ← totalComponents_forgetColors,
            ← isIrreducible_iff_totalComponents_eq_one (by decide : 1 ≤ 2)]; exact G.2⟩⟩
        invFun := fun p ↦ ⟨(equivPermPair n).symm (p.1, p.2.1 * p.1), by
          rw [isIrreducible_iff_totalComponents_eq_one (by decide : 1 ≤ 2),
            totalComponents_forgetColors]
          simp only [bluePerm_equivPermPair_symm, redPerm_equivPermPair_symm, mul_inv_cancel_right]
          exact (totalCycleCount_eq_one_iff_cycleType_singleton hn _).mpr p.2.2⟩
        left_inv := fun G ↦ Subtype.ext ((equivPermPair n).injective (by simp))
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_subtype, Equiv.Perm.card_of_cycleType_singleton hn (by simp),
      Fintype.card_fin, Nat.choose_self, mul_one]
  exact hfib.symm.trans hperm

/-- Section 2 formula (line 174): for `2 ≤ n`, $f(n, 2) = \frac{1}{2} n!(n - 1)!$. -/
theorem irreducibleCount_two {n : ℕ} (hn : 2 ≤ n) :
    irreducibleCount n 2 = n.factorial * (n - 1).factorial / 2 := by
  have h := two_mul_irreducibleCount_two hn; omega

end FiberCardinality

/-! ### 5. Radon–Nikodym Density, Importance Sampling, and Permutation Reduction -/

section ImportanceSampling

/-- Pushforward measure $\mathbb{Q}_{\mathrm{col}, n}$ on `MagicSquare n 2` under `forgetColors`.
-/
noncomputable def coloredPushforwardMeasure (n : ℕ) : Measure (MagicSquare n 2) :=
  (uniformColoredMagicSquare n 2).map forgetColors
theorem coloredPushforwardMeasure_def (n : ℕ) :
    coloredPushforwardMeasure n = (uniformColoredMagicSquare n 2).map forgetColors := rfl

/-- Exact `ENNReal` point mass of `coloredPushforwardMeasure n` at `A : MagicSquare n 2`. -/
theorem coloredPushforwardMeasure_singleton {n : ℕ} (A : MagicSquare n 2) :
    coloredPushforwardMeasure n {A} =
      (2 ^ (totalComponents A - componentCount A 1) : ENNReal) / ((n.factorial : ENNReal) ^ 2) := by
  rw [coloredPushforwardMeasure_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton A)]
  have hpre : forgetColors ⁻¹' {A} = ((Finset.univ.filter
      (fun G : ColoredMagicSquare n 2 ↦ forgetColors G = A) : Finset _) : Set _) := by ext G; simp
  rw [hpre, uniformColoredMagicSquare_def, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, ← Fintype.card_subtype, Finset.card_univ, card_fiber_forgetColors_eq_sub A,
    card_coloredMagicSquare_two n]; simp

/-- Real-valued point mass of `coloredPushforwardMeasure n` at `A : MagicSquare n 2`. -/
theorem coloredPushforwardMeasure_real_singleton {n : ℕ} (A : MagicSquare n 2) :
    (coloredPushforwardMeasure n).real {A} =
      (2 : ℝ) ^ (totalComponents A - componentCount A 1) / ((n.factorial : ℝ) ^ 2) := by
  rw [measureReal_def, coloredPushforwardMeasure_singleton, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

private theorem two_pow_sub_mul_zpow {n : ℕ} (A : MagicSquare n 2) :
    (2 : ℝ) ^ (totalComponents A - componentCount A 1) *
      (2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ)) = 1 := by
  have hle : componentCount A 1 ≤ totalComponents A := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [componentCount_eq_zero_of_gt]
    · rw [totalComponents_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  rw [← zpow_natCast (2 : ℝ) (totalComponents A - componentCount A 1), Nat.cast_sub hle,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have : ((totalComponents A : ℤ) - (componentCount A 1 : ℤ)) +
      (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ)) = 0 := by ring
  rw [this, zpow_zero]

/-- Equation `\label{simul}`: Radon–Nikodym pointwise relation between `uniformMagicSquare n 2`
and `coloredPushforwardMeasure n`. -/
theorem uniformMagicSquare_real_singleton_eq_mul_coloredPushforward {n : ℕ}
    (A : MagicSquare n 2) : (uniformMagicSquare n 2).real {A} =
      (coloredPushforwardMeasure n).real {A} *
        ((2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ)) /
          ((magicSquareCount n 2 : ℝ) / ((n.factorial : ℝ) ^ 2))) := by
  rw [uniformMagicSquare_real_singleton, coloredPushforwardMeasure_real_singleton]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (magicSquareCount_pos n 2).ne']
  exact (two_pow_sub_mul_zpow A).symm

/-- Expectation transfer from `uniformMagicSquare n 2` to `coloredPushforwardMeasure n`. -/
theorem integral_uniformMagicSquare_eq_integral_coloredPushforward (n : ℕ)
    (h : MagicSquare n 2 → ℝ) :
    ∫ A, h A ∂uniformMagicSquare n 2 =
      ((n.factorial : ℝ) ^ 2 / (magicSquareCount n 2 : ℝ)) *
        ∫ A, h A * (2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ))
          ∂coloredPushforwardMeasure n := by
  have hint1 : Integrable h (uniformMagicSquare n 2) := by
    rw [uniformMagicSquare_def, ← Finset.coe_univ]; exact Finset.integrable_uniformOn_finset _ h
  have : IsProbabilityMeasure (coloredPushforwardMeasure n) := by
    rw [coloredPushforwardMeasure_def]; infer_instance
  rw [integral_fintype hint1, integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [smul_eq_mul]; rw [uniformMagicSquare_real_singleton_eq_mul_coloredPushforward A]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (magicSquareCount_pos n 2).ne']

/-- Product measure of two independent uniform permutations on `Fin n`. -/
noncomputable def permPairMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
instance instIsProbabilityMeasurePermPairMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (permPairMeasure n) := by rw [permPairMeasure]; infer_instance

/-- Single-draw importance-sampling summand for `h : MagicSquare n 2 → ℝ` in `\label{alg}`. -/
noncomputable def isSampleTerm (n : ℕ) (h : MagicSquare n 2 → ℝ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ :=
  let A := forgetColors ((equivPermPair n).symm p)
  ((n.factorial : ℝ) ^ 2 / (magicSquareCount n 2 : ℝ)) *
    (h A * (2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ)))

/-- $N$-sample importance sampling estimator in Algorithm `\label{alg}`. -/
noncomputable def isEstimator (n N : ℕ) (h : MagicSquare n 2 → ℝ)
    (ω : Fin N → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, isSampleTerm n h (ω i)

theorem isSampleTerm_def (n : ℕ) (h : MagicSquare n 2 → ℝ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : isSampleTerm n h p =
      let A := forgetColors ((equivPermPair n).symm p)
      ((n.factorial : ℝ) ^ 2 / (magicSquareCount n 2 : ℝ)) *
        (h A * (2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ))) := rfl
theorem isEstimator_def (n N : ℕ) (h : MagicSquare n 2 → ℝ)
    (ω : Fin N → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    isEstimator n N h ω = (N : ℝ)⁻¹ * ∑ i : Fin N, isSampleTerm n h (ω i) := rfl

section Algorithm

variable (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Exact unbiasedness of a single importance-sampling draw under `permPairMeasure n`. -/
theorem integral_isSampleTerm_eq (h : MagicSquare n 2 → ℝ) :
    ∫ p, isSampleTerm n h p ∂permPairMeasure n = ∫ A, h A ∂uniformMagicSquare n 2 := by
  have hlaw : (permPairMeasure n).map (fun p ↦ forgetColors ((equivPermPair n).symm p)) =
      coloredPushforwardMeasure n := by
    rw [permPairMeasure, ← map_equivPermPair_uniformColoredMagicSquare n,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      coloredPushforwardMeasure_def]
    congr 1; funext G; rw [Function.comp_apply, (equivPermPair n).symm_apply_apply]
  rw [integral_uniformMagicSquare_eq_integral_coloredPushforward n h, ← hlaw,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← integral_const_mul]; rfl

private theorem memLp_isSampleTerm (h : MagicSquare n 2 → ℝ) :
    MemLp (isSampleTerm n h) 2 (permPairMeasure n) :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖isSampleTerm n h p‖))
    (Filter.Eventually.of_forall fun p ↦
      Finset.le_sup' (fun q ↦ ‖isSampleTerm n h q‖) (Finset.mem_univ p))

/-- Exact unbiasedness in Algorithm `\label{alg}` (`0 < N`). -/
theorem integral_isEstimator_eq {N : ℕ} (hN : 0 < N) (h : MagicSquare n 2 → ℝ) :
    ∫ ω, isEstimator n N h ω ∂Measure.pi (fun _ : Fin N ↦ permPairMeasure n) =
      ∫ A, h A ∂uniformMagicSquare n 2 := by
  let P := Measure.pi (fun _ : Fin N ↦ permPairMeasure n)
  have hint : ∀ i : Fin N, Integrable (fun ω : Fin N → _ ↦ isSampleTerm n h (ω i)) P := fun i ↦
    ((memLp_isSampleTerm n h).comp_measurePreserving (measurePreserving_eval _ i)).integrable
      one_le_two
  simp_rw [isEstimator_def, integral_const_mul]; rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin N,
      ∫ ω, isSampleTerm n h (ω i) ∂P = ∫ A, h A ∂uniformMagicSquare n 2 := fun i ↦ by
    have hev := (measurePreserving_eval (fun _ : Fin N ↦ permPairMeasure n) i).map_eq
    change ∫ ω, isSampleTerm n h ((fun x : Fin N → _ ↦ x i) ω) ∂P = _
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hev, integral_isSampleTerm_eq n h]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Exact variance scaling in Algorithm `\label{alg}` (`0 < N`). -/
theorem variance_isEstimator_eq {N : ℕ} (hN : 0 < N) (h : MagicSquare n 2 → ℝ) :
    variance (isEstimator n N h) (Measure.pi (fun _ : Fin N ↦ permPairMeasure n)) =
      (N : ℝ)⁻¹ * variance (isSampleTerm n h) (permPairMeasure n) := by
  have hfun : isEstimator n N h =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, fun ω' ↦ isSampleTerm n h (ω' i)) ω := by
    ext ω; simp [isEstimator_def]
  rw [hfun, variance_const_mul, variance_sum_pi (fun _ ↦ memLp_isSampleTerm n h),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]

/-- Weak law consistency of Algorithm `\label{alg}` as $N \to \infty$. -/
theorem tendsto_prob_abs_isEstimator_sub_integral (h : MagicSquare n 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N ↦ (Measure.pi (fun _ : Fin N ↦ permPairMeasure n)).real
        {ω | ε ≤ |isEstimator n N h ω - ∫ A, h A ∂uniformMagicSquare n 2|})
      Filter.atTop (nhds 0) := by
  let v := variance (isSampleTerm n h) (permPairMeasure n)
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (v / ε ^ 2) * (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := v / ε ^ 2)).mul tendsto_inv_atTop_nhds_zero_nat
  have htend : Filter.Tendsto (fun N : ℕ ↦ v / ((N : ℝ) * ε ^ 2)) Filter.atTop (nhds 0) :=
    h0.congr fun N ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  rw [Filter.eventually_atTop]; refine ⟨1, fun N hN ↦ ?_⟩
  let P := Measure.pi (fun _ : Fin N ↦ permPairMeasure n)
  have hLp : MemLp (isEstimator n N h) 2 P := by
    rw [show isEstimator n N h = fun ω ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, fun ω' ↦ isSampleTerm n h (ω' i)) ω from by ext ω; simp [isEstimator_def]]
    exact (memLp_finsetSum' Finset.univ fun i _ ↦
      (memLp_isSampleTerm n h).comp_measurePreserving (measurePreserving_eval _ i)).const_mul _
  have hcheb := meas_ge_le_variance_div_sq hLp hε
  rw [integral_isEstimator_eq n hN h, variance_isEstimator_eq n hN h] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg N)) (variance_nonneg _ _)) (sq_nonneg _))] at hreal
  exact hreal.trans_eq (by ring)

end Algorithm

section ResultImport

variable (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Result `\label{resimport}` (expectation formula): spectral expectations under
`uniformMagicSquare n 2` reduce to weighted averages under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_uniformMagicSquare_eq_perm_weighted (h : MagicSquare n 2 → ℝ)
    (h_star : (ℕ → ℕ) → ℝ) (hh : ∀ A : MagicSquare n 2, h A = h_star (fun k ↦ componentCount A k)) :
    ∫ A, h A ∂uniformMagicSquare n 2 =
      ((n.factorial : ℝ) ^ 2 / (magicSquareCount n 2 : ℝ)) *
        ∫ π, h_star (permCycleCount π) *
          (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  let f : MagicSquare n 2 → ℝ := fun A ↦
    h A * (2 : ℝ) ^ (-(totalComponents A : ℤ) + (componentCount A 1 : ℤ))
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
    h_star (permCycleCount π) * (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
  have hmap1 := integral_map (μ := uniformColoredMagicSquare n 2)
    (measurable_of_countable forgetColors).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  have hmap2 := integral_map (μ := uniformColoredMagicSquare n 2)
    (measurable_of_countable (fun G : ColoredMagicSquare n 2 ↦
      redPerm G * (bluePerm G)⁻¹)).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable
  rw [map_redPerm_mul_inv_bluePerm_uniformColoredMagicSquare n] at hmap2
  have hfun : (fun G : ColoredMagicSquare n 2 ↦ f (forgetColors G)) =
      fun G ↦ g (redPerm G * (bluePerm G)⁻¹) := by
    ext G; simp only [f, g, hh (forgetColors G)]
    rw [show (fun k ↦ componentCount (forgetColors G) k) =
        permCycleCount (redPerm G * (bluePerm G)⁻¹) from
        funext (componentCount_forgetColors_eq_permCycleCount G),
      totalComponents_forgetColors, componentCount_forgetColors_one]; ring_nf
  rw [integral_uniformMagicSquare_eq_integral_coloredPushforward n h, coloredPushforwardMeasure_def,
    hmap1]
  change ((n.factorial : ℝ) ^ 2 / (magicSquareCount n 2 : ℝ)) *
      ∫ G : ColoredMagicSquare n 2, f (forgetColors G) ∂uniformColoredMagicSquare n 2 = _
  rw [hfun, ← hmap2]

/-- Result `\label{resimport}` (partition identity, `h ≡ 1`):
$H(n, 2) / (n!)^2 = \mathbb{E}[2^{-C(\Pi) + c_1(\Pi)}]$. -/
theorem magicSquareCount_two_div_sq_factorial_eq_integral :
    (magicSquareCount n 2 : ℝ) / ((n.factorial : ℝ) ^ 2) =
      ∫ π, (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have h1 := integral_uniformMagicSquare_eq_perm_weighted n
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac, Nat.cast_ne_zero.mpr (magicSquareCount_pos n 2).ne'] at h1
  rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hfac)]

/-- Result `\label{resimport}` (ratio identity):
$\mathbb{E}[h(\mathcal{A}_n)] = \mathbb{E}[h^*(c(\Pi)) 2^{-C(\Pi)+c_1(\Pi)}] /
\mathbb{E}[2^{-C(\Pi)+c_1(\Pi)}]$. -/
theorem integral_uniformMagicSquare_eq_div_perm_weighted (h : MagicSquare n 2 → ℝ)
    (h_star : (ℕ → ℕ) → ℝ) (hh : ∀ A : MagicSquare n 2, h A = h_star (fun k ↦ componentCount A k)) :
    ∫ A, h A ∂uniformMagicSquare n 2 =
      (∫ π, h_star (permCycleCount π) *
        (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
        ∂Equiv.Perm.uniformMeasure (Fin n)) /
      (∫ π, (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
        ∂Equiv.Perm.uniformMeasure (Fin n)) := by
  rw [integral_uniformMagicSquare_eq_perm_weighted n h h_star hh,
    ← magicSquareCount_two_div_sq_factorial_eq_integral n]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (magicSquareCount_pos n 2).ne']

end ResultImport

end ImportanceSampling

end Papers.arxiv_2410_10334.MagicSquare
