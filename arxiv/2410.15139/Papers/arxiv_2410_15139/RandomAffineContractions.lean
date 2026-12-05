module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.EuclideanContractivity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# Random Affine Contractions and Sampling Equivalence

Formalization of Section 5.3 (`\label{sect_more_often}`, lines 506–615) of Tomasz Martyn,
*"The discrete charm of iterated function systems. A computer scientist's perspective on
approximation of IFS invariant sets and measures"*, `arXiv:2410.15139v1`:
1. Affine contractions $w(x) = l(x - x_f) + x_f$, contractivity wrt the induced operator norm
   $\|l\| < 1$, and exact translation/scaling conjugation on the parameter $(l, x_f)$.
2. The minimal absorbing set cardinality $\mathcal{M}^{\#}[L, X_f]$ (`cardMAS`) and component-count
   $\mathcal{M}_{\#}[L, X_f]$ (`compCountMAS`), together with Borel measurability on
   $\{(l, x_f) : \|l\| < 1\}$.
3. Lemma 5.8: translation invariance of conditional distributions over
   $\delta$-cubes implies equality of unconditional and cube-conditional distributions of
   $\mathcal{M}^{\#}[L, X_f]$ and $\mathcal{M}_{\#}[L, X_f]$.
4. Theorem 5.9: for fixed points distributed uniformly over arbitrary
   nonempty finite unions of $\delta_1$-cubes and $\delta_2$-cubes, the unconditional distribution
   at scale $\delta_2$ coincides with the cube-conditional distribution at scale $\delta_1$.

## Main declarations

* `affineContraction`, `cardMAS`, `compCountMAS`: affine contractions centered at a fixed point
  and the minimal absorbing set cardinality/component-count statistics.
* `measurable_cardMAS_of_lt_one`, `measurable_compCountMAS_of_lt_one`: Borel measurability of
  `cardMAS` and `compCountMAS` on contractive random pairs `(L, X_f)`.
* `map_cardMAS_eq_map_cond`, `map_compCountMAS_eq_map_cond`: Lemma 5.8.
* `map_cardMAS_uniform_eq`, `map_compCountMAS_uniform_eq`: Theorem 5.9.
* `exists_nonvacuous_sampling_thm`: joint intended-domain non-vacuity witness on
  $\mathbb{R}^2$ across distinct grid scales.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### Affine Contractions, Minimal Absorbing Statistics, and Conjugation -/

section AffineStats

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine self-map $w(x) = l(x - x_f) + x_f$ on `E` parameterized by linear part `l` and
fixed point `x_f` (Eq. `\eqref{affine_fixed_point}`). -/
def affineContraction (l : E →L[ℝ] E) (x_f x : E) : E :=
  l (x - x_f) + x_f

lemma affineContraction_def (l : E →L[ℝ] E) (x_f x : E) :
    affineContraction l x_f x = l (x - x_f) + x_f := rfl

@[simp, grind =]
lemma affineContraction_apply (l : E →L[ℝ] E) (x_f x : E) :
    affineContraction l x_f x = l (x - x_f) + x_f := rfl

lemma affineContraction_self (l : E →L[ℝ] E) (x_f : E) :
    affineContraction l x_f x_f = x_f := by
  simp [affineContraction]

lemma contractingWith_affineContraction {l : E →L[ℝ] E} (hl : ‖l‖ < 1) (x_f : E) :
    ContractingWith ‖l‖₊ (affineContraction l x_f) := by
  refine ⟨hl, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  calc dist (affineContraction l x_f x) (affineContraction l x_f y)
      = ‖l (x - x_f) + x_f - (l (y - x_f) + x_f)‖ := dist_eq_norm _ _
    _ = ‖l (x - y)‖ := by
        rw [add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    _ ≤ ‖l‖ * ‖x - y‖ := l.le_opNorm _
    _ = (‖l‖₊ : ℝ) * dist x y := by rw [← dist_eq_norm]; rfl

lemma translateMap_affineContraction (l : E →L[ℝ] E) (x_f t : E) :
    translateMap t (affineContraction l x_f) = affineContraction l (x_f + t) := by
  ext x
  simp only [translateMap_apply, affineContraction_apply]
  rw [show x - t - x_f = x - (x_f + t) by abel]
  abel

lemma translateMap_neg_affineContraction (l : E →L[ℝ] E) (x_f t : E) :
    translateMap (-t) (affineContraction l x_f) = affineContraction l (x_f - t) := by
  rw [translateMap_affineContraction, ← sub_eq_add_neg]

lemma scaleMap_affineContraction {α : ℝ} (hα : α ≠ 0) (l : E →L[ℝ] E) (x_f : E) :
    scaleMap α (affineContraction l x_f) = affineContraction l (α • x_f) := by
  ext x
  simp only [scaleMap_apply, affineContraction_apply, smul_add, ← map_smul, smul_sub,
    smul_inv_smul₀ hα]

/-- Random variable $\mathcal{M}^{\#}[l, x_f] = |\mathcal{M}\widetilde{[l, x_f]}|$:
cardinality of the minimal absorbing set of the $\delta$-roundoff of `affineContraction l x_f`. -/
noncomputable def cardMAS (b : Module.Basis (Fin n) ℝ E) (δ : ℝ)
    (l : E →L[ℝ] E) (x_f : E) : ℕ :=
  (periodicCore (roundoffMap b δ (affineContraction l x_f)) (discretizationLattice b δ)).ncard

lemma cardMAS_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (l : E →L[ℝ] E) (x_f : E) :
    cardMAS b δ l x_f =
      (periodicCore (roundoffMap b δ (affineContraction l x_f))
        (discretizationLattice b δ)).ncard := rfl

/-- Random variable $\mathcal{M}_{\#}[l, x_f]$: number of minimal absorbing set components of the
$\delta$-roundoff of `affineContraction l x_f`. -/
noncomputable def compCountMAS (b : Module.Basis (Fin n) ℝ E) (δ : ℝ)
    (l : E →L[ℝ] E) (x_f : E) : ℕ :=
  (minimalAbsorbingComponents (roundoffMap b δ (affineContraction l x_f))
    (discretizationLattice b δ)).ncard

lemma compCountMAS_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (l : E →L[ℝ] E) (x_f : E) :
    compCountMAS b δ l x_f =
      (minimalAbsorbingComponents (roundoffMap b δ (affineContraction l x_f))
        (discretizationLattice b δ)).ncard := rfl

lemma cardMAS_sub_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (l : E →L[ℝ] E) (x_f : E) (m : Fin n → ℤ) :
    cardMAS b δ l (x_f - gridPoint b δ m) = cardMAS b δ l x_f := by
  rw [cardMAS_def, cardMAS_def, ← translateMap_neg_affineContraction, ← gridPoint_neg]
  exact ncard_periodicCore_translateMap b hδ (affineContraction l x_f) (-m)

lemma compCountMAS_sub_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (l : E →L[ℝ] E) (x_f : E) (m : Fin n → ℤ) :
    compCountMAS b δ l (x_f - gridPoint b δ m) = compCountMAS b δ l x_f := by
  rw [compCountMAS_def, compCountMAS_def, ← translateMap_neg_affineContraction, ← gridPoint_neg]
  exact ncard_minimalAbsorbingComponents_translateMap b hδ (affineContraction l x_f) (-m)

lemma cardMAS_scale_sub_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (l : E →L[ℝ] E) (x_f : E) (k : Fin n → ℤ) :
    cardMAS b δ₂ l ((δ₂ / δ₁) • x_f - gridPoint b δ₂ k) = cardMAS b δ₁ l x_f := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  rw [cardMAS_def, cardMAS_def, ← translateMap_neg_affineContraction, ← gridPoint_neg,
    ← scaleMap_affineContraction hα,
    ncard_periodicCore_translateMap b hδ₂ _ (-k),
    ncard_periodicCore_scaleMap b hδ₁ hδ₂ (affineContraction l x_f)]

lemma compCountMAS_scale_sub_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (l : E →L[ℝ] E) (x_f : E) (k : Fin n → ℤ) :
    compCountMAS b δ₂ l ((δ₂ / δ₁) • x_f - gridPoint b δ₂ k) = compCountMAS b δ₁ l x_f := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  rw [compCountMAS_def, compCountMAS_def, ← translateMap_neg_affineContraction, ← gridPoint_neg,
    ← scaleMap_affineContraction hα,
    ncard_minimalAbsorbingComponents_translateMap b hδ₂ _ (-k),
    ncard_minimalAbsorbingComponents_scaleMap b hδ₁ hδ₂ (affineContraction l x_f)]

end AffineStats

/-! ### Finite-Horizon Reduction and Borel Measurability -/

section Measurability

private lemma periodicCore_and_orbRel_finite_characterization {α : Type*} {f : α → α} {L : Set α}
    (hL : MapsTo f L L) {F : Finset α} (hFL : (F : Set α) ⊆ L)
    (hsub : periodicCore f L ⊆ (F : Set α)) :
    (∀ x, x ∈ periodicCore f L ↔
      x ∈ F ∧ ∃ j ∈ Finset.Icc 1 F.card, f^[j] x = x) ∧
    (∀ x y, x ∈ periodicCore f L → y ∈ periodicCore f L →
      (OrbRel f x y ↔ ∃ j ∈ Finset.range F.card, f^[j] x = y)) := by
  have hmin_per : ∀ x ∈ periodicCore f L,
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ F.card ∧ f^[q] x = x := by
    intro x hx
    obtain ⟨hxL, p, hp0, hpx⟩ := hx
    let P : ℕ → Prop := fun q ↦ 1 ≤ q ∧ f^[q] x = x
    have hex : ∃ q, P q := ⟨p, hp0, hpx.eq⟩
    classical
    let q : ℕ := Nat.find hex
    have hq : P q := Nat.find_spec hex
    have hq_inj : Function.Injective (fun i : Fin q ↦ f^[i.1] x) := by
      intro i j hij
      have hij' : f^[i.1] x = f^[j.1] x := hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exfalso
        have hbad : 1 ≤ q - j.1 + i.1 ∧ f^[q - j.1 + i.1] x = x := by
          refine ⟨by omega, ?_⟩
          calc f^[q - j.1 + i.1] x
              = f^[q - j.1] (f^[i.1] x) := iterate_add_apply f (q - j.1) i.1 x
            _ = f^[q - j.1] (f^[j.1] x) := by rw [hij']
            _ = f^[q - j.1 + j.1] x := (iterate_add_apply f (q - j.1) j.1 x).symm
            _ = f^[q] x := by congr 1; omega
            _ = x := hq.2
        exact Nat.find_min hex (by omega : q - j.1 + i.1 < q) hbad
      · exact Fin.ext heq
      · exfalso
        have hbad : 1 ≤ q - i.1 + j.1 ∧ f^[q - i.1 + j.1] x = x := by
          refine ⟨by omega, ?_⟩
          calc f^[q - i.1 + j.1] x
              = f^[q - i.1] (f^[j.1] x) := iterate_add_apply f (q - i.1) j.1 x
            _ = f^[q - i.1] (f^[i.1] x) := by rw [← hij']
            _ = f^[q - i.1 + i.1] x := (iterate_add_apply f (q - i.1) i.1 x).symm
            _ = f^[q] x := by congr 1; omega
            _ = x := hq.2
        exact Nat.find_min hex (by omega : q - i.1 + j.1 < q) hbad
    have hq_mem : ∀ i : Fin q, f^[i.1] x ∈ F := by
      intro i
      refine hsub ⟨hL.iterate i.1 hxL, q, hq.1, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← iterate_add_apply, add_comm,
        iterate_add_apply, hq.2]
    let g : Fin q → F := fun i ↦ ⟨f^[i.1] x, hq_mem i⟩
    have hg_inj : Function.Injective g := fun i j h ↦ hq_inj (congrArg Subtype.val h)
    have hcard : q ≤ F.card := by simpa using Fintype.card_le_of_injective g hg_inj
    exact ⟨q, hq.1, hcard, hq.2⟩
  refine ⟨fun x ↦ ?_, fun x y hx hy ↦ ?_⟩
  · constructor
    · intro hx
      obtain ⟨q, hq1, hqF, hqx⟩ := hmin_per x hx
      exact ⟨Finset.mem_coe.mp (hsub hx), q, Finset.mem_Icc.mpr ⟨hq1, hqF⟩, hqx⟩
    · rintro ⟨hxF, j, hj, hjx⟩
      rw [Finset.mem_Icc] at hj
      exact ⟨hFL hxF, j, hj.1, hjx⟩
  · constructor
    · rintro ⟨a, b, hab⟩
      obtain ⟨q, hq1, _, hqy⟩ := hmin_per y hy
      have hmul : ∀ m : ℕ, f^[q * m] y = y := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hqy, ih]
      have hy_reach : f^[a + (q * b - b)] x = y := by
        have hqb : b ≤ q * b := Nat.le_mul_of_pos_left b hq1
        rw [add_comm a (q * b - b), iterate_add_apply, hab, ← iterate_add_apply,
          Nat.sub_add_cancel hqb, hmul b]
      obtain ⟨p, hp1, hpF, hpx⟩ := hmin_per x hx
      have hmod : ∀ n : ℕ, f^[n] x = f^[n % p] x := fun n ↦ by
        have hp_mul : ∀ d : ℕ, f^[p * d + n % p] x = f^[n % p] x := fun d ↦ by
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Nat.mul_succ, add_assoc, add_comm p (n % p), ← add_assoc, iterate_add_apply,
              hpx, ih]
        rw [← hp_mul (n / p), Nat.div_add_mod n p]
      refine ⟨(a + (q * b - b)) % p, Finset.mem_range.mpr ?_, ?_⟩
      · exact (Nat.mod_lt _ hp1).trans_le hpF
      · rw [← hmod, hy_reach]
    · rintro ⟨j, _, hj⟩
      exact ⟨j, 0, hj⟩

private lemma ncard_minimalAbsorbingComponents_eq_set_ncard {α : Type*} {f : α → α} {L : Set α}
    (hL : MapsTo f L L) {F : Finset α} (hFL : (F : Set α) ⊆ L)
    (hsub : periodicCore f L ⊆ (F : Set α)) :
    (minimalAbsorbingComponents f L).ncard =
      ({i : Fin (Fintype.card F) |
        ((Fintype.equivFin F).symm i).1 ∈ periodicCore f L ∧
          ∀ j < i, ¬(((Fintype.equivFin F).symm j).1 ∈ periodicCore f L ∧
            ∃ t ∈ Finset.range F.card,
              f^[t] ((Fintype.equivFin F).symm j).1 = ((Fintype.equivFin F).symm i).1)} :
        Set (Fin (Fintype.card F))).ncard := by
  classical
  have hchar := periodicCore_and_orbRel_finite_characterization hL hFL hsub
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let pt : Fin (Fintype.card F) → α := fun i ↦ (e.symm i).1
  let R : Set (Fin (Fintype.card F)) :=
    {i | pt i ∈ periodicCore f L ∧
      ∀ j < i, ¬(pt j ∈ periodicCore f L ∧ ∃ t ∈ Finset.range F.card, f^[t] (pt j) = pt i)}
  symm
  refine Set.ncard_congr (fun i _ ↦ {z ∈ periodicCore f L | OrbRel f (pt i) z}) ?_ ?_ ?_
  · intro i hi
    exact ⟨pt i, hi.1, rfl⟩
  · intro i₁ i₂ hi₁ hi₂ heq
    have hmem₁₂ : pt i₂ ∈ {z ∈ periodicCore f L | OrbRel f (pt i₁) z} := by
      rw [heq]
      exact ⟨hi₂.1, (orbRel_equivalence f).refl _⟩
    have hmem₂₁ : pt i₁ ∈ {z ∈ periodicCore f L | OrbRel f (pt i₂) z} := by
      rw [← heq]
      exact ⟨hi₁.1, (orbRel_equivalence f).refl _⟩
    have hle₁₂ : i₁ ≤ i₂ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hi₁.2 i₂ hlt ⟨hi₂.1, (hchar.2 _ _ hi₂.1 hi₁.1).mp hmem₂₁.2⟩
    have hle₂₁ : i₂ ≤ i₁ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hi₂.2 i₁ hlt ⟨hi₁.1, (hchar.2 _ _ hi₁.1 hi₂.1).mp hmem₁₂.2⟩
    exact le_antisymm hle₁₂ hle₂₁
  · rintro K ⟨x, hx, rfl⟩
    let T : Finset (Fin (Fintype.card F)) :=
      Finset.univ.filter fun i ↦ pt i ∈ {z ∈ periodicCore f L | OrbRel f x z}
    have hT_ne : T.Nonempty := by
      refine ⟨e ⟨x, hsub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [pt, Equiv.symm_apply_apply]
      exact ⟨hx, (orbRel_equivalence f).refl x⟩
    let m := T.min' hT_ne
    have hm_mem : pt m ∈ {z ∈ periodicCore f L | OrbRel f x z} :=
      (Finset.mem_filter.mp (T.min'_mem hT_ne)).2
    have hm_R : m ∈ R := by
      refine ⟨hm_mem.1, fun j hjm ⟨hj_core, hj_reach⟩ ↦ ?_⟩
      have hj_orb : OrbRel f (pt j) (pt m) :=
        (hchar.2 _ _ hj_core hm_mem.1).mpr hj_reach
      have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_core,
        (orbRel_equivalence f).trans hm_mem.2 ((orbRel_equivalence f).symm hj_orb)⟩
      exact (not_le_of_gt hjm) (T.min'_le j hj_mem)
    refine ⟨m, hm_R, ?_⟩
    ext z
    exact ⟨fun hz ↦ ⟨hz.1, (orbRel_equivalence f).trans hm_mem.2 hz.2⟩,
      fun hz ↦ ⟨hz.1, (orbRel_equivalence f).trans ((orbRel_equivalence f).symm hm_mem.2) hz.2⟩⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma measurableSet_gridCube (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    MeasurableSet (gridCube b δ m) := by
  have hcont : ∀ i : Fin n, Continuous (fun x : E ↦ b.repr x i) := fun i ↦ by
    have heq : (fun x : E ↦ b.repr x i) = fun x : E ↦ b.equivFunL x i := by
      ext x; rw [← Module.Basis.equivFun_apply]; rfl
    rw [heq]
    exact (continuous_apply i).comp b.equivFunL.continuous
  have heq : gridCube b δ m =
      ⋂ i : Fin n, (fun x : E ↦ b.repr x i) ⁻¹'
        Set.Ico (((m i : ℝ) - 1 / 2) * δ) (((m i : ℝ) + 1 / 2) * δ) := by
    ext x
    simp [mem_gridCube_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (hcont i).measurable

lemma measurable_roundoff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (roundoff b δ) := by
  intro s _
  have hpre : roundoff b δ ⁻¹' s =
      ⋃ (m : Fin n → ℤ) (_ : gridPoint b δ m ∈ s), gridCube b δ m := by
    ext x
    simp only [mem_preimage, mem_iUnion, exists_prop]
    constructor
    · intro hx
      exact ⟨roundCoord b δ x, hx, mem_gridCube_roundCoord b hδ x⟩
    · rintro ⟨m, hms, hxm⟩
      rwa [(roundoff_eq_gridPoint_iff b hδ x m).mpr hxm]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_gridCube b δ m

private lemma measurable_eval_roundoff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun q : ((E →L[ℝ] E) × E) × E ↦
      roundoffMap b δ (affineContraction q.1.1 q.1.2) q.2) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have heval_cont : Continuous (fun q : ((E →L[ℝ] E) × E) × E ↦ q.1.1 (q.2 - q.1.2) + q.1.2) :=
    (isBoundedBilinearMap_apply.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.sub (continuous_snd.comp continuous_fst)))).add
      (continuous_snd.comp continuous_fst)
  exact (measurable_roundoff b hδ).comp heval_cont.measurable

private lemma measurable_iterate_roundoff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (z : E) (j : ℕ) :
    Measurable (fun p : (E →L[ℝ] E) × E ↦
      (roundoffMap b δ (affineContraction p.1 p.2))^[j] z) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let stepF : ((E →L[ℝ] E) × E) × E → E :=
    fun q ↦ roundoffMap b δ (affineContraction q.1.1 q.1.2) q.2
  have hstepF : Measurable stepF := measurable_eval_roundoff b hδ
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hstep : (fun p : (E →L[ℝ] E) × E ↦
        (roundoffMap b δ (affineContraction p.1 p.2))^[j + 1] z) =
        stepF ∘ (fun p ↦ (p, (roundoffMap b δ (affineContraction p.1 p.2))^[j] z)) := by
      ext p
      exact iterate_succ_apply' _ j z
    rw [hstep]
    exact hstepF.comp (measurable_id.prodMk ih)

private noncomputable def localBoxFinset (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (k R : ℕ) : Finset E :=
  (finite_closedBall_inter_lattice b hδ (0 : E)
    ((R : ℝ) + halfCubeDiam b δ * ((k : ℝ) + 1))).toFinset

private noncomputable def localCardFn (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (k R : ℕ) (p : (E →L[ℝ] E) × E) : ℕ :=
  let F := localBoxFinset b hδ k R
  ∑ z ∈ F,
    @ite ℕ (∃ j ∈ Finset.Icc 1 F.card, (roundoffMap b δ (affineContraction p.1 p.2))^[j] z = z)
      (Classical.propDecidable _) 1 0

private noncomputable def localCompFn (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (k R : ℕ) (p : (E →L[ℝ] E) × E) : ℕ :=
  let F := localBoxFinset b hδ k R
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let pt : Fin (Fintype.card F) → E := fun i ↦ (e.symm i).1
  let isPer : E → Prop := fun z ↦
    ∃ j ∈ Finset.Icc 1 F.card, (roundoffMap b δ (affineContraction p.1 p.2))^[j] z = z
  let isReach : E → E → Prop := fun z₁ z₂ ↦
    ∃ t ∈ Finset.range F.card, (roundoffMap b δ (affineContraction p.1 p.2))^[t] z₁ = z₂
  ∑ i : Fin (Fintype.card F),
    @ite ℕ (isPer (pt i) ∧ ∀ j < i, ¬(isPer (pt j) ∧ isReach (pt j) (pt i)))
      (Classical.propDecidable _) 1 0

private lemma ite_one_zero_congr {P Q : Prop} {instP : Decidable P} {instQ : Decidable Q}
    (h : P ↔ Q) : (@ite ℕ P instP 1 0) = @ite ℕ Q instQ 1 0 := by
  cases instP <;> cases instQ <;> simp_all

private lemma local_stats_properties (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (k R : ℕ) :
    MeasurableSet {p : (E →L[ℝ] E) × E | ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) ∧ ‖p.2‖ < (R : ℝ)} ∧
    Measurable (localCardFn b hδ k R) ∧ Measurable (localCompFn b hδ k R) ∧
    ∀ p : (E →L[ℝ] E) × E,
      ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) → ‖p.2‖ < (R : ℝ) →
      localCardFn b hδ k R p = cardMAS b δ p.1 p.2 ∧
        localCompFn b hδ k R p = compCountMAS b δ p.1 p.2 := by
  classical
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let S : Set ((E →L[ℝ] E) × E) :=
    {p : (E →L[ℝ] E) × E | ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) ∧ ‖p.2‖ < (R : ℝ)}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  let rad : ℝ := (R : ℝ) + halfCubeDiam b δ * ((k : ℝ) + 1)
  have hF_fin := finite_closedBall_inter_lattice b hδ (0 : E) rad
  let F : Finset E := localBoxFinset b hδ k R
  have hF_eq : F = hF_fin.toFinset := rfl
  have hFL : (F : Set E) ⊆ discretizationLattice b δ := by
    intro x hx
    rw [hF_eq] at hx
    exact ((hF_fin.mem_toFinset).mp hx).2
  have hS_sub : ∀ p : (E →L[ℝ] E) × E,
      ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) → ‖p.2‖ < (R : ℝ) →
      periodicCore (roundoffMap b δ (affineContraction p.1 p.2)) (discretizationLattice b δ) ⊆
        (F : Set E) := by
    intro p hp1 hp2
    have hl : ‖p.1‖ < 1 :=
      lt_of_lt_of_le hp1 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have hw := contractingWith_affineContraction hl p.2
    have hcore := periodicCore_contraction_subset b hδ hw (affineContraction_self p.1 p.2)
    refine hcore.trans fun x ⟨hx_ball, hxL⟩ ↦ ?_
    rw [hF_eq]
    refine hF_fin.mem_toFinset.mpr ⟨?_, hxL⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : dist x p.2 ≤ halfCubeDiam b δ / (1 - (‖p.1‖₊ : ℝ)) :=
      Metric.mem_closedBall.mp hx_ball
    have hinv : (1 - (‖p.1‖₊ : ℝ))⁻¹ ≤ (k : ℝ) + 1 := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hpos' : (0 : ℝ) < 1 - (‖p.1‖₊ : ℝ) := by change 0 < 1 - ‖p.1‖; linarith
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 - (‖p.1‖₊ : ℝ) := by
        change 1 / ((k : ℝ) + 1) ≤ 1 - ‖p.1‖; linarith
      calc (1 - (‖p.1‖₊ : ℝ))⁻¹
          ≤ (1 / ((k : ℝ) + 1))⁻¹ := (inv_le_inv₀ hpos' hpos).mpr hle
        _ = (k : ℝ) + 1 := by simp
    have hrad_le : halfCubeDiam b δ / (1 - (‖p.1‖₊ : ℝ)) ≤ halfCubeDiam b δ * ((k : ℝ) + 1) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (halfCubeDiam_nonneg b δ)
    calc ‖x‖
        = dist x 0 := (dist_zero_right x).symm
      _ ≤ dist x p.2 + dist p.2 0 := dist_triangle x p.2 0
      _ = dist x p.2 + ‖p.2‖ := by rw [dist_zero_right]
      _ ≤ halfCubeDiam b δ * ((k : ℝ) + 1) + (R : ℝ) := add_le_add (hx_dist.trans hrad_le) hp2.le
      _ = rad := add_comm _ _
  let isPerAt : E → (E →L[ℝ] E) × E → Prop := fun z p ↦
    ∃ j ∈ Finset.Icc 1 F.card, (roundoffMap b δ (affineContraction p.1 p.2))^[j] z = z
  have hmeas_isPer : ∀ z : E, MeasurableSet {p : (E →L[ℝ] E) × E | isPerAt z p} := by
    intro z
    have heq : {p : (E →L[ℝ] E) × E | isPerAt z p} =
        ⋃ j ∈ Finset.Icc 1 F.card,
          (fun p : (E →L[ℝ] E) × E ↦ (roundoffMap b δ (affineContraction p.1 p.2))^[j] z) ⁻¹'
            {z} := by
      ext p; simp [isPerAt]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun j _ ↦
      (measurableSet_singleton z).preimage (measurable_iterate_roundoff b hδ z j)
  have hCard_meas : Measurable (localCardFn b hδ k R) := by
    have hfun : localCardFn b hδ k R =
        fun p ↦ ∑ z ∈ F, @ite ℕ (isPerAt z p) (Classical.propDecidable _) 1 0 := rfl
    rw [hfun]
    exact Finset.measurable_sum _ fun z _ ↦ Measurable.ite (hmeas_isPer z) measurable_const
      measurable_const
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let pt : Fin (Fintype.card F) → E := fun i ↦ (e.symm i).1
  let isReachAt : E → E → (E →L[ℝ] E) × E → Prop := fun z₁ z₂ p ↦
    ∃ t ∈ Finset.range F.card, (roundoffMap b δ (affineContraction p.1 p.2))^[t] z₁ = z₂
  have hmeas_isReach : ∀ z₁ z₂ : E, MeasurableSet {p : (E →L[ℝ] E) × E | isReachAt z₁ z₂ p} := by
    intro z₁ z₂
    have heq : {p : (E →L[ℝ] E) × E | isReachAt z₁ z₂ p} =
        ⋃ t ∈ Finset.range F.card,
          (fun p : (E →L[ℝ] E) × E ↦ (roundoffMap b δ (affineContraction p.1 p.2))^[t] z₁) ⁻¹'
            {z₂} := by
      ext p; simp [isReachAt]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun t _ ↦
      (measurableSet_singleton z₂).preimage (measurable_iterate_roundoff b hδ z₁ t)
  let isRepAt : Fin (Fintype.card F) → (E →L[ℝ] E) × E → Prop := fun i p ↦
    isPerAt (pt i) p ∧
      ∀ j < i, ¬(isPerAt (pt j) p ∧ isReachAt (pt j) (pt i) p)
  have hmeas_isRep : ∀ i : Fin (Fintype.card F), MeasurableSet {p | isRepAt i p} := by
    intro i
    have heq : {p : (E →L[ℝ] E) × E | isRepAt i p} =
        {p | isPerAt (pt i) p} ∩
          ⋂ j ∈ Finset.univ.filter (· < i),
            ({p | isPerAt (pt j) p} ∩ {p | isReachAt (pt j) (pt i) p})ᶜ := by
      ext p
      simp only [isRepAt, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_compl_iff]
    rw [heq]
    refine (hmeas_isPer (pt i)).inter (Finset.measurableSet_biInter _ fun j _ ↦ ?_)
    exact ((hmeas_isPer (pt j)).inter (hmeas_isReach (pt j) (pt i))).compl
  have hComp_meas : Measurable (localCompFn b hδ k R) := by
    have hfun : localCompFn b hδ k R =
        fun p ↦ ∑ i : Fin (Fintype.card F), @ite ℕ (isRepAt i p) (Classical.propDecidable _) 1 0 :=
      rfl
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hmeas_isRep i) measurable_const
      measurable_const
  refine ⟨hS_open.measurableSet, hCard_meas, hComp_meas, fun p hp1 hp2 ↦ ?_⟩
  have hmap : MapsTo (roundoffMap b δ (affineContraction p.1 p.2))
      (discretizationLattice b δ) (discretizationLattice b δ) :=
    mapsTo_roundoffMap_lattice b δ _
  have hsub := hS_sub p hp1 hp2
  have hchar := periodicCore_and_orbRel_finite_characterization hmap hFL hsub
  have hcard_eq : localCardFn b hδ k R p = cardMAS b δ p.1 p.2 := by
    have hcore_eq :
        periodicCore (roundoffMap b δ (affineContraction p.1 p.2)) (discretizationLattice b δ) =
          (F.filter fun z ↦ isPerAt z p : Set E) := by
      ext z
      rw [Finset.mem_coe, Finset.mem_filter]
      exact hchar.1 z
    rw [cardMAS_def, hcore_eq, Set.ncard_coe_finset, Finset.card_filter]
    exact Finset.sum_congr rfl fun z _ ↦ ite_one_zero_congr Iff.rfl
  have hcomp_eq : localCompFn b hδ k R p = compCountMAS b δ p.1 p.2 := by
    rw [compCountMAS_def, ncard_minimalAbsorbingComponents_eq_set_ncard hmap hFL hsub]
    let Srep : Set (Fin (Fintype.card F)) :=
      {i | ((Fintype.equivFin F).symm i).1 ∈
          periodicCore (roundoffMap b δ (affineContraction p.1 p.2)) (discretizationLattice b δ) ∧
        ∀ j < i, ¬(((Fintype.equivFin F).symm j).1 ∈
            periodicCore (roundoffMap b δ (affineContraction p.1 p.2))
              (discretizationLattice b δ) ∧
          ∃ t ∈ Finset.range F.card,
            (roundoffMap b δ (affineContraction p.1 p.2))^[t]
              ((Fintype.equivFin F).symm j).1 = ((Fintype.equivFin F).symm i).1)}
    have hSrep_coe : Srep = (Finset.univ.filter (· ∈ Srep) : Set (Fin (Fintype.card F))) := by
      ext i; simp
    change localCompFn b hδ k R p = Srep.ncard
    rw [hSrep_coe, Set.ncard_coe_finset, Finset.card_filter]
    have hmem : ∀ idx : Fin (Fintype.card F),
        ((Fintype.equivFin F).symm idx).1 ∈
            periodicCore (roundoffMap b δ (affineContraction p.1 p.2))
              (discretizationLattice b δ) ↔
          isPerAt (pt idx) p := fun idx ↦ by
      rw [hchar.1]
      exact and_iff_right (e.symm idx).2
    have hiff : ∀ i, isRepAt i p ↔ i ∈ Srep := fun i ↦ by
      simp only [isRepAt, Srep, mem_ofPred_eq, hmem]
      rfl
    exact Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (hiff i)
  exact ⟨hcard_eq, hcomp_eq⟩

theorem measurable_cardMAS_ite (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun p : (E →L[ℝ] E) × E ↦ if ‖p.1‖ < 1 then cardMAS b δ p.1 p.2 else 0) := by
  classical
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let U : Set ((E →L[ℝ] E) × E) := {p | ‖p.1‖ < 1}
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_fst.norm continuous_const).measurableSet
  refine measurable_to_countable' fun c ↦ ?_
  let f : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then cardMAS b δ p.1 p.2 else 0
  have heq : f ⁻¹' {c} =
      (Uᶜ ∩ {p : (E →L[ℝ] E) × E | (0 : ℕ) = c}) ∪
        ⋃ (k : ℕ) (R : ℕ),
          ({p : (E →L[ℝ] E) × E | ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) ∧ ‖p.2‖ < (R : ℝ)} ∩
            (localCardFn b hδ k R) ⁻¹' {c}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, f, U]
    by_cases hp : ‖p.1‖ < 1
    · simp only [hp, ↓reduceIte, not_true_eq_false, false_and, false_or]
      constructor
      · intro hfc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
        obtain ⟨R, hR⟩ := exists_nat_gt ‖p.2‖
        have hp1 : ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) := by linarith
        refine ⟨k, R, ⟨hp1, hR⟩, ?_⟩
        rw [(local_stats_properties b hδ k R).2.2.2 p hp1 hR |>.1, hfc]
      · rintro ⟨k, R, ⟨hp1, hp2⟩, hc⟩
        rw [← (local_stats_properties b hδ k R).2.2.2 p hp1 hp2 |>.1, hc]
    · simp only [hp, ↓reduceIte, not_false_eq_true, true_and]
      constructor
      · intro h0; exact Or.inl h0
      · rintro (h0 | ⟨k, R, ⟨hp1, _⟩, _⟩)
        · exact h0
        · exfalso
          exact hp (lt_of_lt_of_le hp1
            (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
  rw [heq]
  refine (hU_meas.compl.inter (by
    by_cases h : (0 : ℕ) = c <;> simp [h])).union ?_
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun R ↦ ?_
  have hprops := local_stats_properties b hδ k R
  exact hprops.1.inter ((measurableSet_singleton c).preimage hprops.2.1)

theorem measurable_compCountMAS_ite (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun p : (E →L[ℝ] E) × E ↦ if ‖p.1‖ < 1 then compCountMAS b δ p.1 p.2 else 0) := by
  classical
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let U : Set ((E →L[ℝ] E) × E) := {p | ‖p.1‖ < 1}
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_fst.norm continuous_const).measurableSet
  refine measurable_to_countable' fun c ↦ ?_
  let f : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then compCountMAS b δ p.1 p.2 else 0
  have heq : f ⁻¹' {c} =
      (Uᶜ ∩ {p : (E →L[ℝ] E) × E | (0 : ℕ) = c}) ∪
        ⋃ (k : ℕ) (R : ℕ),
          ({p : (E →L[ℝ] E) × E | ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) ∧ ‖p.2‖ < (R : ℝ)} ∩
            (localCompFn b hδ k R) ⁻¹' {c}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, f, U]
    by_cases hp : ‖p.1‖ < 1
    · simp only [hp, ↓reduceIte, not_true_eq_false, false_and, false_or]
      constructor
      · intro hfc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
        obtain ⟨R, hR⟩ := exists_nat_gt ‖p.2‖
        have hp1 : ‖p.1‖ < 1 - 1 / ((k : ℝ) + 1) := by linarith
        refine ⟨k, R, ⟨hp1, hR⟩, ?_⟩
        rw [(local_stats_properties b hδ k R).2.2.2 p hp1 hR |>.2, hfc]
      · rintro ⟨k, R, ⟨hp1, hp2⟩, hc⟩
        rw [← (local_stats_properties b hδ k R).2.2.2 p hp1 hp2 |>.2, hc]
    · simp only [hp, ↓reduceIte, not_false_eq_true, true_and]
      constructor
      · intro h0; exact Or.inl h0
      · rintro (h0 | ⟨k, R, ⟨hp1, _⟩, _⟩)
        · exact h0
        · exfalso
          exact hp (lt_of_lt_of_le hp1
            (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
  rw [heq]
  refine (hU_meas.compl.inter (by
    by_cases h : (0 : ℕ) = c <;> simp [h])).union ?_
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun R ↦ ?_
  have hprops := local_stats_properties b hδ k R
  exact hprops.1.inter ((measurableSet_singleton c).preimage hprops.2.2.1)

theorem measurable_cardMAS_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {L : Ω → (E →L[ℝ] E)} {X_f : Ω → E}
    (hL : Measurable L) (hL_lt : ∀ ω, ‖L ω‖ < 1) (hX : Measurable X_f) :
    Measurable (fun ω ↦ cardMAS b δ (L ω) (X_f ω)) := by
  have heq : (fun ω ↦ cardMAS b δ (L ω) (X_f ω)) =
      (fun p : (E →L[ℝ] E) × E ↦ if ‖p.1‖ < 1 then cardMAS b δ p.1 p.2 else 0) ∘
        (fun ω ↦ (L ω, X_f ω)) := by
    ext ω
    simp [hL_lt ω]
  rw [heq]
  exact (measurable_cardMAS_ite b hδ).comp (hL.prodMk hX)

theorem measurable_compCountMAS_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {L : Ω → (E →L[ℝ] E)} {X_f : Ω → E}
    (hL : Measurable L) (hL_lt : ∀ ω, ‖L ω‖ < 1) (hX : Measurable X_f) :
    Measurable (fun ω ↦ compCountMAS b δ (L ω) (X_f ω)) := by
  have heq : (fun ω ↦ compCountMAS b δ (L ω) (X_f ω)) =
      (fun p : (E →L[ℝ] E) × E ↦ if ‖p.1‖ < 1 then compCountMAS b δ p.1 p.2 else 0) ∘
        (fun ω ↦ (L ω, X_f ω)) := by
    ext ω
    simp [hL_lt ω]
  rw [heq]
  exact (measurable_compCountMAS_ite b hδ).comp (hL.prodMk hX)

end Measurability

/-! ### Conditional Independence, Lemma 5.8 (`lemma_trans`), and Theorem 5.9 (`sampling_thm`) -/

section RandomAffine

private lemma map_prod_cond_eq_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {L : Ω → α} {X : Ω → β} (hL : Measurable L) (hX : Measurable X)
    (hind : L ⟂ᵢ[ℙ] X) {C : Set Ω} (hC : MeasurableSet[MeasurableSpace.comap X ‹_›] C)
    (hc : ℙ C ≠ 0) {φ : β → β} (hφ : Measurable φ) :
    Measure.map (fun ω ↦ (L ω, φ (X ω))) (ℙ[|C]) =
      (Measure.map L ℙ).prod (Measure.map (fun ω ↦ φ (X ω)) (ℙ[|C])) := by
  have hC_meas : MeasurableSet C := by
    obtain ⟨S, hS, rfl⟩ := hC
    exact hX hS
  have _ : IsProbabilityMeasure (ℙ[|C]) := cond_isProbabilityMeasure hc
  have hφX : Measurable (fun ω ↦ φ (X ω)) := hφ.comp hX
  have _ : SigmaFinite (Measure.map L ℙ) := inferInstance
  have _ : SigmaFinite (Measure.map (fun ω ↦ φ (X ω)) (ℙ[|C])) := inferInstance
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply (hL.prodMk hφX) (hA.prod hB),
    Measure.map_apply hL hA, Measure.map_apply hφX hB,
    cond_apply hC_meas, cond_apply hC_meas]
  have hinter : C ∩ (fun ω ↦ (L ω, φ (X ω))) ⁻¹' (A ×ˢ B) =
      (L ⁻¹' A) ∩ (C ∩ (fun ω ↦ φ (X ω)) ⁻¹' B) := by
    ext ω
    simp [and_left_comm]
  rw [hinter]
  have hCB_comap : MeasurableSet[MeasurableSpace.comap X ‹_›] (C ∩ (fun ω ↦ φ (X ω)) ⁻¹' B) := by
    obtain ⟨S, hS, rfl⟩ := hC
    exact ⟨S ∩ φ ⁻¹' B, hS.inter (hφ hB), by ext ω; simp⟩
  rw [hind.meas_inter ⟨A, hA, rfl⟩ hCB_comap]
  ring

private lemma map_cond_preimage_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (ℙ : Measure Ω) {X : Ω → β} (hX : Measurable X) {S : Set β} (hS : MeasurableSet S) :
    Measure.map X (ℙ[|X ⁻¹' S]) = (Measure.map X ℙ)[|S] := by
  ext T hT
  rw [Measure.map_apply hX hT, cond_apply (hX hS), cond_apply hS,
    Measure.map_apply hX hS, ← Set.preimage_inter, ← Measure.map_apply hX (hS.inter hT)]

private lemma cond_map_equiv {E : Type*} [MeasurableSpace E] (μ : Measure E) (e : E ≃ᵐ E)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hmap : Measure.map e μ = c • μ)
    {S : Set E} (hS : MeasurableSet S) :
    Measure.map e (μ[|S]) = μ[|e '' S] := by
  ext T hT
  rw [Measure.map_apply e.measurable hT, cond_apply hS, cond_apply (e.measurableSet_image.mpr hS)]
  have h1 : μ S = c * μ (e '' S) := by
    have := congr_arg (fun m : Measure E ↦ m (e '' S)) hmap
    rw [Measure.map_apply e.measurable (e.measurableSet_image.mpr hS),
      e.preimage_image S, smul_apply, smul_eq_mul] at this
    exact this
  have h2 : μ (S ∩ e ⁻¹' T) = c * μ ((e '' S) ∩ T) := by
    have heq : S ∩ e ⁻¹' T = e ⁻¹' ((e '' S) ∩ T) := by
      rw [Set.preimage_inter, e.preimage_image S]
    have := congr_arg (fun m : Measure E ↦ m ((e '' S) ∩ T)) hmap
    rw [Measure.map_apply e.measurable ((e.measurableSet_image.mpr hS).inter hT),
      ← heq, smul_apply, smul_eq_mul] at this
    exact this
  rw [h1, h2, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  calc c⁻¹ * (μ (e '' S))⁻¹ * (c * μ (e '' S ∩ T))
      = (μ (e '' S))⁻¹ * ((c⁻¹ * c) * μ (e '' S ∩ T)) := by ring
    _ = (μ (e '' S))⁻¹ * μ (e '' S ∩ T) := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma map_add_right_addHaar {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ] (v : E) :
    Measure.map (fun x ↦ x + v) μ = (1 : ℝ≥0∞) • μ := by
  have hmeas : Measurable (fun x : E ↦ x + v) := (continuous_id.add continuous_const).measurable
  ext A hA
  rw [Measure.map_apply hmeas hA, measure_preimage_add_right, one_smul]

private lemma cube_union_measure_ne_zero_and_ne_top {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (b : Module.Basis (Fin n) ℝ E)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    {M : Finset (Fin n → ℤ)} (hM : M.Nonempty) :
    μ (⋃ m ∈ M, gridCube b δ m) ≠ 0 ∧ μ (⋃ m ∈ M, gridCube b δ m) ≠ ⊤ := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨m₀, hm₀⟩ := hM
  let O : Set E := {x : E | ∀ i : Fin n,
    b.repr x i ∈ Set.Ioo (((m₀ i : ℝ) - 1 / 2) * δ) (((m₀ i : ℝ) + 1 / 2) * δ)}
  have hcont : ∀ i : Fin n, Continuous (fun x : E ↦ b.repr x i) := fun i ↦ by
    have heq : (fun x : E ↦ b.repr x i) = fun x : E ↦ b.equivFunL x i := by
      ext x; rw [← Module.Basis.equivFun_apply]; rfl
    rw [heq]
    exact (continuous_apply i).comp b.equivFunL.continuous
  have hO_open : IsOpen O := by
    have heq : O = ⋂ i : Fin n, (fun x : E ↦ b.repr x i) ⁻¹'
        Set.Ioo (((m₀ i : ℝ) - 1 / 2) * δ) (((m₀ i : ℝ) + 1 / 2) * δ) := by
      ext x; simp [O]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hcont i)
  have hO_ne : O.Nonempty := by
    refine ⟨gridPoint b δ m₀, fun i ↦ ?_⟩
    rw [repr_gridPoint]
    exact ⟨by nlinarith, by nlinarith⟩
  have hO_sub : O ⊆ ⋃ m ∈ M, gridCube b δ m := by
    intro x hx
    exact Set.mem_biUnion hm₀ fun i ↦ Set.Ioo_subset_Ico_self (hx i)
  have hpos : 0 < μ (⋃ m ∈ M, gridCube b δ m) :=
    (hO_open.measure_pos μ hO_ne).trans_le (measure_mono hO_sub)
  have hbdd : Bornology.IsBounded (⋃ m ∈ M, gridCube b δ m) :=
    (Bornology.isBounded_biUnion_finset M).2 fun m _ ↦ isBounded_gridCube b δ m
  exact ⟨hpos.ne', hbdd.measure_lt_top.ne⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lemma 5.8 (`\label{lemma_trans}`, cardinality $\mathcal{M}^{\#}[L, X_f]$): if `L` and `X_f`
are independent contractive linear and fixed-point random variables such that all
nonzero-probability cube-conditional laws of `X_f` are translates of each other, then the
unconditional law of `cardMAS b δ (L ω) (X_f ω)` equals its law conditioned on
`X_f ∈ gridCube b δ m`. -/
theorem map_cardMAS_eq_map_cond {Ω : Type*} [MeasurableSpace Ω]
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {L : Ω → (E →L[ℝ] E)} {X_f : Ω → E}
    (hL : Measurable L) (hL_lt : ∀ ω, ‖L ω‖ < 1)
    (hX : Measurable X_f) (hind : L ⟂ᵢ[ℙ] X_f)
    (hcond : ∀ m₁ m₂ : Fin n → ℤ,
      ℙ (X_f ⁻¹' gridCube b δ m₁) ≠ 0 → ℙ (X_f ⁻¹' gridCube b δ m₂) ≠ 0 →
      Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        Measure.map (fun ω ↦ X_f ω - gridPoint b δ (m₂ - m₁)) (ℙ[|X_f ⁻¹' gridCube b δ m₂]))
    {m : Fin n → ℤ} (hm : ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0) :
    Measure.map (fun ω ↦ cardMAS b δ (L ω) (X_f ω)) ℙ =
      Measure.map (fun ω ↦ cardMAS b δ (L ω) (X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m]) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let Φ : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then cardMAS b δ p.1 p.2 else 0
  have hΦ : Measurable Φ := measurable_cardMAS_ite b hδ
  let Z : Ω → ℕ := fun ω ↦ cardMAS b δ (L ω) (X_f ω)
  have hZ_eq : Z = Φ ∘ (fun ω ↦ (L ω, X_f ω)) := by
    ext ω; simp [Z, Φ, hL_lt ω]
  have hZ_meas : Measurable Z := measurable_cardMAS_of_lt_one b hδ hL hL_lt hX
  have hcond_Z : ∀ m₁ m₂ : Fin n → ℤ,
      ℙ (X_f ⁻¹' gridCube b δ m₁) ≠ 0 → ℙ (X_f ⁻¹' gridCube b δ m₂) ≠ 0 →
      Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₂]) := by
    intro m₁ m₂ hm₁ hm₂
    let sh : E → E := fun x ↦ x - gridPoint b δ (m₂ - m₁)
    have hsh_meas : Measurable sh := (continuous_sub_right _).measurable
    have hC₁ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ m₁) :=
      ⟨gridCube b δ m₁, measurableSet_gridCube b δ m₁, rfl⟩
    have hC₂ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ m₂) :=
      ⟨gridCube b δ m₂, measurableSet_gridCube b δ m₂, rfl⟩
    have hjoint₁ : Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        (Measure.map L ℙ).prod (Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m₁])) := by
      simpa using map_prod_cond_eq_prod hL hX hind hC₁ hm₁ measurable_id
    have hjoint₂ : Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂]) =
        (Measure.map L ℙ).prod (Measure.map (fun ω ↦ sh (X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₂])) :=
      map_prod_cond_eq_prod hL hX hind hC₂ hm₂ hsh_meas
    have hjoint_eq :
        Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
          Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂]) := by
      rw [hjoint₁, hjoint₂, hcond m₁ m₂ hm₁ hm₂]
    have hLHS : Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        (Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁])).map Φ := by
      have hg : Measurable (fun ω ↦ (L ω, X_f ω)) := hL.prodMk hX
      rw [hZ_eq, ← Measure.map_map hΦ hg]
    have hRHS_Z : Z = Φ ∘ (fun ω ↦ (L ω, sh (X_f ω))) := by
      ext ω
      simp only [Z, Φ, Function.comp_apply, sh, hL_lt ω, ↓reduceIte]
      exact (cardMAS_sub_gridPoint b hδ (L ω) (X_f ω) (m₂ - m₁)).symm
    have hRHS : Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₂]) =
        (Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂])).map Φ := by
      have hg : Measurable (fun ω ↦ (L ω, sh (X_f ω))) := hL.prodMk (hsh_meas.comp hX)
      rw [hRHS_Z, ← Measure.map_map hΦ hg]
    rw [hLHS, hRHS, hjoint_eq]
  let ν : Measure ℕ := Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m])
  ext s hs
  rw [Measure.map_apply hZ_meas hs]
  let E_m : (Fin n → ℤ) → Set Ω := fun k ↦ X_f ⁻¹' gridCube b δ k
  have hE_meas : ∀ k, MeasurableSet (E_m k) := fun k ↦ hX (measurableSet_gridCube b δ k)
  have hE_disj : Pairwise (Disjoint on fun k ↦ E_m k ∩ Z ⁻¹' s) := by
    intro k₁ k₂ hne
    exact ((pairwise_disjoint_gridCube b hδ hne).preimage X_f).mono inter_subset_left
      inter_subset_left
  have hE_union : (⋃ k : Fin n → ℤ, E_m k) = Set.univ := by
    rw [← preimage_iUnion, iUnion_gridCube b hδ, preimage_univ]
  have hpart : Z ⁻¹' s = ⋃ k : Fin n → ℤ, E_m k ∩ Z ⁻¹' s := by
    rw [← Set.iUnion_inter, hE_union, Set.univ_inter]
  have hprob_sum : ∑' k : Fin n → ℤ, ℙ (E_m k) = 1 := by
    rw [← measure_iUnion ((pairwise_disjoint_gridCube b hδ).mono fun k₁ k₂ h ↦ h.preimage X_f)
      hE_meas, hE_union, measure_univ]
  rw [hpart, measure_iUnion hE_disj fun k ↦ (hE_meas k).inter (hZ_meas hs)]
  have hterm : ∀ k : Fin n → ℤ, ℙ (E_m k ∩ Z ⁻¹' s) = ν s * ℙ (E_m k) := fun k ↦ by
    by_cases hk : ℙ (E_m k) = 0
    · rw [measure_mono_null inter_subset_left hk, hk, mul_zero]
    · have hk_eq := hcond_Z k m hk hm
      have hν_apply : ν s = (ℙ (E_m k))⁻¹ * ℙ (E_m k ∩ Z ⁻¹' s) := by
        dsimp only [ν]
        rw [← hk_eq, Measure.map_apply hZ_meas hs, cond_apply (hE_meas k)]
      rw [hν_apply, mul_assoc, mul_comm (ℙ (E_m k ∩ Z ⁻¹' s)) (ℙ (E_m k)), ← mul_assoc,
        ENNReal.inv_mul_cancel hk (measure_ne_top ℙ _), one_mul]
  simp_rw [hterm, ENNReal.tsum_mul_left, hprob_sum, mul_one]
  rfl

/-- Lemma 5.8 (`\label{lemma_trans}`, component count $\mathcal{M}_{\#}[L, X_f]$): component-count
counterpart of `map_cardMAS_eq_map_cond`. -/
theorem map_compCountMAS_eq_map_cond {Ω : Type*} [MeasurableSpace Ω]
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {L : Ω → (E →L[ℝ] E)} {X_f : Ω → E}
    (hL : Measurable L) (hL_lt : ∀ ω, ‖L ω‖ < 1)
    (hX : Measurable X_f) (hind : L ⟂ᵢ[ℙ] X_f)
    (hcond : ∀ m₁ m₂ : Fin n → ℤ,
      ℙ (X_f ⁻¹' gridCube b δ m₁) ≠ 0 → ℙ (X_f ⁻¹' gridCube b δ m₂) ≠ 0 →
      Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        Measure.map (fun ω ↦ X_f ω - gridPoint b δ (m₂ - m₁)) (ℙ[|X_f ⁻¹' gridCube b δ m₂]))
    {m : Fin n → ℤ} (hm : ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0) :
    Measure.map (fun ω ↦ compCountMAS b δ (L ω) (X_f ω)) ℙ =
      Measure.map (fun ω ↦ compCountMAS b δ (L ω) (X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m]) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let Φ : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then compCountMAS b δ p.1 p.2 else 0
  have hΦ : Measurable Φ := measurable_compCountMAS_ite b hδ
  let Z : Ω → ℕ := fun ω ↦ compCountMAS b δ (L ω) (X_f ω)
  have hZ_eq : Z = Φ ∘ (fun ω ↦ (L ω, X_f ω)) := by
    ext ω; simp [Z, Φ, hL_lt ω]
  have hZ_meas : Measurable Z := measurable_compCountMAS_of_lt_one b hδ hL hL_lt hX
  have hcond_Z : ∀ m₁ m₂ : Fin n → ℤ,
      ℙ (X_f ⁻¹' gridCube b δ m₁) ≠ 0 → ℙ (X_f ⁻¹' gridCube b δ m₂) ≠ 0 →
      Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₂]) := by
    intro m₁ m₂ hm₁ hm₂
    let sh : E → E := fun x ↦ x - gridPoint b δ (m₂ - m₁)
    have hsh_meas : Measurable sh := (continuous_sub_right _).measurable
    have hC₁ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ m₁) :=
      ⟨gridCube b δ m₁, measurableSet_gridCube b δ m₁, rfl⟩
    have hC₂ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ m₂) :=
      ⟨gridCube b δ m₂, measurableSet_gridCube b δ m₂, rfl⟩
    have hjoint₁ : Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        (Measure.map L ℙ).prod (Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m₁])) := by
      simpa using map_prod_cond_eq_prod hL hX hind hC₁ hm₁ measurable_id
    have hjoint₂ : Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂]) =
        (Measure.map L ℙ).prod (Measure.map (fun ω ↦ sh (X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₂])) :=
      map_prod_cond_eq_prod hL hX hind hC₂ hm₂ hsh_meas
    have hjoint_eq :
        Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
          Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂]) := by
      rw [hjoint₁, hjoint₂, hcond m₁ m₂ hm₁ hm₂]
    have hLHS : Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        (Measure.map (fun ω ↦ (L ω, X_f ω)) (ℙ[|X_f ⁻¹' gridCube b δ m₁])).map Φ := by
      have hg : Measurable (fun ω ↦ (L ω, X_f ω)) := hL.prodMk hX
      rw [hZ_eq, ← Measure.map_map hΦ hg]
    have hRHS_Z : Z = Φ ∘ (fun ω ↦ (L ω, sh (X_f ω))) := by
      ext ω
      simp only [Z, Φ, Function.comp_apply, sh, hL_lt ω, ↓reduceIte]
      exact (compCountMAS_sub_gridPoint b hδ (L ω) (X_f ω) (m₂ - m₁)).symm
    have hRHS : Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m₂]) =
        (Measure.map (fun ω ↦ (L ω, sh (X_f ω))) (ℙ[|X_f ⁻¹' gridCube b δ m₂])).map Φ := by
      have hg : Measurable (fun ω ↦ (L ω, sh (X_f ω))) := hL.prodMk (hsh_meas.comp hX)
      rw [hRHS_Z, ← Measure.map_map hΦ hg]
    rw [hLHS, hRHS, hjoint_eq]
  let ν : Measure ℕ := Measure.map Z (ℙ[|X_f ⁻¹' gridCube b δ m])
  ext s hs
  rw [Measure.map_apply hZ_meas hs]
  let E_m : (Fin n → ℤ) → Set Ω := fun k ↦ X_f ⁻¹' gridCube b δ k
  have hE_meas : ∀ k, MeasurableSet (E_m k) := fun k ↦ hX (measurableSet_gridCube b δ k)
  have hE_disj : Pairwise (Disjoint on fun k ↦ E_m k ∩ Z ⁻¹' s) := by
    intro k₁ k₂ hne
    exact ((pairwise_disjoint_gridCube b hδ hne).preimage X_f).mono inter_subset_left
      inter_subset_left
  have hE_union : (⋃ k : Fin n → ℤ, E_m k) = Set.univ := by
    rw [← preimage_iUnion, iUnion_gridCube b hδ, preimage_univ]
  have hpart : Z ⁻¹' s = ⋃ k : Fin n → ℤ, E_m k ∩ Z ⁻¹' s := by
    rw [← Set.iUnion_inter, hE_union, Set.univ_inter]
  have hprob_sum : ∑' k : Fin n → ℤ, ℙ (E_m k) = 1 := by
    rw [← measure_iUnion ((pairwise_disjoint_gridCube b hδ).mono fun k₁ k₂ h ↦ h.preimage X_f)
      hE_meas, hE_union, measure_univ]
  rw [hpart, measure_iUnion hE_disj fun k ↦ (hE_meas k).inter (hZ_meas hs)]
  have hterm : ∀ k : Fin n → ℤ, ℙ (E_m k ∩ Z ⁻¹' s) = ν s * ℙ (E_m k) := fun k ↦ by
    by_cases hk : ℙ (E_m k) = 0
    · rw [measure_mono_null inter_subset_left hk, hk, mul_zero]
    · have hk_eq := hcond_Z k m hk hm
      have hν_apply : ν s = (ℙ (E_m k))⁻¹ * ℙ (E_m k ∩ Z ⁻¹' s) := by
        dsimp only [ν]
        rw [← hk_eq, Measure.map_apply hZ_meas hs, cond_apply (hE_meas k)]
      rw [hν_apply, mul_assoc, mul_comm (ℙ (E_m k ∩ Z ⁻¹' s)) (ℙ (E_m k)), ← mul_assoc,
        ENNReal.inv_mul_cancel hk (measure_ne_top ℙ _), one_mul]
  simp_rw [hterm, ENNReal.tsum_mul_left, hprob_sum, mul_one]
  rfl

private lemma uniform_cube_union_cond_props {Ω : Type*} [MeasurableSpace Ω]
    (b : Module.Basis (Fin n) ℝ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) {M : Finset (Fin n → ℤ)} (hM : M.Nonempty)
    {ℙ : Measure Ω} {X_f : Ω → E} (hX : Measurable X_f)
    (hUnif : Measure.map X_f ℙ = μ[|⋃ m ∈ M, gridCube b δ m]) :
    (∀ m : Fin n → ℤ, ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0 → m ∈ M) ∧
    (∀ m ∈ M, ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0) ∧
    (∀ m ∈ M, Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m]) = μ[|gridCube b δ m]) ∧
    (∀ m₁ m₂ : Fin n → ℤ,
      ℙ (X_f ⁻¹' gridCube b δ m₁) ≠ 0 → ℙ (X_f ⁻¹' gridCube b δ m₂) ≠ 0 →
      Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m₁]) =
        Measure.map (fun ω ↦ X_f ω - gridPoint b δ (m₂ - m₁))
          (ℙ[|X_f ⁻¹' gridCube b δ m₂])) := by
  let U : Set E := ⋃ m ∈ M, gridCube b δ m
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_gridCube b δ m
  have ⟨_, hU_ne_top⟩ := cube_union_measure_ne_zero_and_ne_top b μ hδ hM
  have hmem_of_ne : ∀ m, ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0 → m ∈ M := by
    intro m hm
    by_contra hmM
    have hdisj : Disjoint U (gridCube b δ m) := by
      rw [disjoint_left]
      intro x hxU hxm
      rcases mem_iUnion₂.mp hxU with ⟨k, hkM, hxk⟩
      have hne : k ≠ m := fun h ↦ hmM (h ▸ hkM)
      exact Set.disjoint_left.mp (pairwise_disjoint_gridCube b hδ hne) hxk hxm
    have hzero : ℙ (X_f ⁻¹' gridCube b δ m) = 0 := by
      rw [← Measure.map_apply hX (measurableSet_gridCube b δ m), hUnif, cond_apply hU_meas,
        hdisj.inter_eq, measure_empty, mul_zero]
    exact hm hzero
  have hne_of_mem : ∀ m ∈ M, ℙ (X_f ⁻¹' gridCube b δ m) ≠ 0 := by
    intro m hm
    rw [← Measure.map_apply hX (measurableSet_gridCube b δ m), hUnif, cond_apply hU_meas]
    have hinter : U ∩ gridCube b δ m = gridCube b δ m :=
      Set.inter_eq_right.mpr (Set.subset_biUnion_of_mem hm)
    rw [hinter]
    have hm_pos := (cube_union_measure_ne_zero_and_ne_top b μ hδ (Finset.singleton_nonempty m)).1
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hm_pos
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hU_ne_top) hm_pos
  have hmap_cube : ∀ m ∈ M,
      Measure.map X_f (ℙ[|X_f ⁻¹' gridCube b δ m]) = μ[|gridCube b δ m] := by
    intro m hm
    rw [map_cond_preimage_eq ℙ hX (measurableSet_gridCube b δ m), hUnif,
      cond_cond_eq_cond_inter' hU_meas (measurableSet_gridCube b δ m) hU_ne_top,
      show U ∩ gridCube b δ m = gridCube b δ m from
        Set.inter_eq_right.mpr (Set.subset_biUnion_of_mem hm)]
  refine ⟨hmem_of_ne, hne_of_mem, hmap_cube, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hm₁M := hmem_of_ne m₁ hm₁
  have hm₂M := hmem_of_ne m₂ hm₂
  have hcomp_sh : (fun ω ↦ X_f ω - gridPoint b δ (m₂ - m₁)) =
      (fun x : E ↦ x - gridPoint b δ (m₂ - m₁)) ∘ X_f := rfl
  rw [hmap_cube m₁ hm₁M, hcomp_sh, ← Measure.map_map (continuous_sub_right _).measurable hX,
    hmap_cube m₂ hm₂M]
  let e : E ≃ᵐ E := (Homeomorph.addRight (-gridPoint b δ (m₂ - m₁))).toMeasurableEquiv
  have he_eq : (fun x : E ↦ x - gridPoint b δ (m₂ - m₁)) = e := by
    ext x; simp [e, sub_eq_add_neg]
  have he_map : Measure.map e μ = (1 : ℝ≥0∞) • μ := map_add_right_addHaar μ _
  have he_img : e '' gridCube b δ m₂ = gridCube b δ m₁ := by
    rw [gridCube_eq_vadd b δ m₂, gridCube_eq_vadd b δ m₁]
    ext y
    simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_addRight, mem_image,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [add_assoc, ← sub_eq_add_neg, ← gridPoint_sub, sub_sub_cancel]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [add_assoc, ← sub_eq_add_neg, ← gridPoint_sub, sub_sub_cancel]
  rw [he_eq, cond_map_equiv μ e one_ne_zero ENNReal.one_ne_top he_map
    (measurableSet_gridCube b δ m₂), he_img]

private lemma cond_cube_scale_sub_eq
    (b : Module.Basis (Fin n) ℝ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (m m' : Fin n → ℤ) :
    Measure.map (fun x : E ↦ (δ₂ / δ₁) • x - gridPoint b δ₂ (m - m')) (μ[|gridCube b δ₁ m]) =
      μ[|gridCube b δ₂ m'] := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let α : ℝ := δ₂ / δ₁
  have hα : 0 < α := div_pos hδ₂ hδ₁
  let e_smul : E ≃ᵐ E :=
    { toFun := (α • ·)
      invFun := (α⁻¹ • ·)
      left_inv := inv_smul_smul₀ hα.ne'
      right_inv := smul_inv_smul₀ hα.ne'
      measurable_toFun := (continuous_const_smul α).measurable
      measurable_invFun := (continuous_const_smul α⁻¹).measurable }
  have hsmul_map : Measure.map e_smul μ =
      ENNReal.ofReal |(α ^ Module.finrank ℝ E)⁻¹| • μ := by
    change Measure.map (fun x : E ↦ α • x) μ = _
    exact Measure.map_addHaar_smul μ hα.ne'
  have hc0 : ENNReal.ofReal |(α ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by positivity
  have hctop : ENNReal.ofReal |(α ^ Module.finrank ℝ E)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmul_img : e_smul '' gridCube b δ₁ m = gridCube b δ₂ m := by
    have hmul : α * δ₁ = δ₂ := div_mul_cancel₀ δ₂ hδ₁.ne'
    simpa [e_smul, hmul] using (gridCube_scale_eq b (δ := δ₁) hα m).symm
  let e_add : E ≃ᵐ E := (Homeomorph.addRight (-gridPoint b δ₂ (m - m'))).toMeasurableEquiv
  have hadd_map : Measure.map e_add μ = (1 : ℝ≥0∞) • μ := map_add_right_addHaar μ _
  have hadd_img : e_add '' gridCube b δ₂ m = gridCube b δ₂ m' := by
    rw [gridCube_eq_vadd b δ₂ m, gridCube_eq_vadd b δ₂ m']
    ext y
    simp only [e_add, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_addRight, mem_image,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [add_assoc, ← sub_eq_add_neg, ← gridPoint_sub, sub_sub_cancel]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [add_assoc, ← sub_eq_add_neg, ← gridPoint_sub, sub_sub_cancel]
  have hcomp : (fun x : E ↦ α • x - gridPoint b δ₂ (m - m')) = e_add ∘ e_smul := by
    ext x; simp [e_add, e_smul, sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map e_add.measurable e_smul.measurable,
    cond_map_equiv μ e_smul hc0 hctop hsmul_map (measurableSet_gridCube b δ₁ m), hsmul_img,
    cond_map_equiv μ e_add one_ne_zero ENNReal.one_ne_top hadd_map
      (measurableSet_gridCube b δ₂ m), hadd_img]

/-- Theorem 5.9 (`\label{sampling_thm}`, cardinality $\mathcal{M}^{\#}$): if $X_f$ and $Y_f$ are
uniformly distributed over nonempty finite unions of $\delta_1$-cubes and $\delta_2$-cubes
respectively, and $L_1, L_2$ have the same law independent of $X_f, Y_f$, then the unconditional
distribution of $\mathcal{M}^{\#}[L_2, Y_f]$ at scale $\delta_2$ equals the conditional
distribution of $\mathcal{M}^{\#}[L_1, X_f]$ given $X_f \in C_{\delta_1}(m)$ for every
$m \in M_{\delta_1}$. -/
theorem map_cardMAS_uniform_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (b : Module.Basis (Fin n) ℝ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : Finset (Fin n → ℤ)} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {L₁ : Ω₁ → (E →L[ℝ] E)} {X_f : Ω₁ → E}
    {L₂ : Ω₂ → (E →L[ℝ] E)} {Y_f : Ω₂ → E}
    (hL₁ : Measurable L₁) (hL₁_lt : ∀ ω, ‖L₁ ω‖ < 1) (hX : Measurable X_f) (hind₁ : L₁ ⟂ᵢ[ℙ₁] X_f)
    (hL₂ : Measurable L₂) (hL₂_lt : ∀ ω, ‖L₂ ω‖ < 1) (hY : Measurable Y_f) (hind₂ : L₂ ⟂ᵢ[ℙ₂] Y_f)
    (hL_law : Measure.map L₁ ℙ₁ = Measure.map L₂ ℙ₂)
    (hUnif₁ : Measure.map X_f ℙ₁ = μ[|⋃ m ∈ M₁, gridCube b δ₁ m])
    (hUnif₂ : Measure.map Y_f ℙ₂ = μ[|⋃ m ∈ M₂, gridCube b δ₂ m])
    {m : Fin n → ℤ} (hm : m ∈ M₁) :
    Measure.map (fun ω ↦ cardMAS b δ₂ (L₂ ω) (Y_f ω)) ℙ₂ =
      Measure.map (fun ω ↦ cardMAS b δ₁ (L₁ ω) (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨_, hne₁, hmap₁, _⟩ :=
    uniform_cube_union_cond_props b μ hδ₁ hM₁ hX hUnif₁
  obtain ⟨_, hne₂, hmap₂, hcond₂⟩ :=
    uniform_cube_union_cond_props b μ hδ₂ hM₂ hY hUnif₂
  obtain ⟨m', hm'⟩ := hM₂
  have hm₁_nz : ℙ₁ (X_f ⁻¹' gridCube b δ₁ m) ≠ 0 := hne₁ m hm
  have hm'₂_nz : ℙ₂ (Y_f ⁻¹' gridCube b δ₂ m') ≠ 0 := hne₂ m' hm'
  rw [map_cardMAS_eq_map_cond b hδ₂ hL₂ hL₂_lt hY hind₂ hcond₂ hm'₂_nz]
  let φ : E → E := fun x ↦ (δ₂ / δ₁) • x - gridPoint b δ₂ (m - m')
  have hφ_meas : Measurable φ :=
    ((continuous_const_smul (δ₂ / δ₁)).sub continuous_const).measurable
  have hXφ : Measure.map (fun ω ↦ φ (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) =
      Measure.map Y_f (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) := by
    change Measure.map (φ ∘ X_f) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) = _
    rw [← Measure.map_map hφ_meas hX, hmap₁ m hm, hmap₂ m' hm']
    exact cond_cube_scale_sub_eq b μ hδ₁ hδ₂ m m'
  have hC₁ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ₁ m) :=
    ⟨gridCube b δ₁ m, measurableSet_gridCube b δ₁ m, rfl⟩
  have hC₂ : MeasurableSet[MeasurableSpace.comap Y_f ‹_›] (Y_f ⁻¹' gridCube b δ₂ m') :=
    ⟨gridCube b δ₂ m', measurableSet_gridCube b δ₂ m', rfl⟩
  have hjoint₁ : Measure.map (fun ω ↦ (L₁ ω, φ (X_f ω))) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) =
      (Measure.map L₁ ℙ₁).prod
        (Measure.map (fun ω ↦ φ (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m])) :=
    map_prod_cond_eq_prod hL₁ hX hind₁ hC₁ hm₁_nz hφ_meas
  have hjoint₂ : Measure.map (fun ω ↦ (L₂ ω, Y_f ω)) (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) =
      (Measure.map L₂ ℙ₂).prod (Measure.map Y_f (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m'])) := by
    simpa using map_prod_cond_eq_prod hL₂ hY hind₂ hC₂ hm'₂_nz measurable_id
  have hjoint_eq :
      Measure.map (fun ω ↦ (L₂ ω, Y_f ω)) (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) =
        Measure.map (fun ω ↦ (L₁ ω, φ (X_f ω))) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) := by
    rw [hjoint₁, hjoint₂, hL_law, hXφ]
  let Φ₂ : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then cardMAS b δ₂ p.1 p.2 else 0
  have hΦ₂ : Measurable Φ₂ := measurable_cardMAS_ite b hδ₂
  have hLHS : (fun ω ↦ cardMAS b δ₂ (L₂ ω) (Y_f ω)) = Φ₂ ∘ (fun ω ↦ (L₂ ω, Y_f ω)) := by
    ext ω; simp [Φ₂, hL₂_lt ω]
  have hRHS : (fun ω ↦ cardMAS b δ₁ (L₁ ω) (X_f ω)) = Φ₂ ∘ (fun ω ↦ (L₁ ω, φ (X_f ω))) := by
    ext ω
    simp only [Φ₂, Function.comp_apply, hL₁_lt ω, ↓reduceIte, φ]
    exact (cardMAS_scale_sub_gridPoint b hδ₁ hδ₂ (L₁ ω) (X_f ω) (m - m')).symm
  have hg₂ : Measurable (fun ω ↦ (L₂ ω, Y_f ω)) := hL₂.prodMk hY
  have hg₁ : Measurable (fun ω ↦ (L₁ ω, φ (X_f ω))) := hL₁.prodMk (hφ_meas.comp hX)
  have hmap₂ := Measure.map_map hΦ₂ hg₂ (μ := ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m'])
  have hmap₁ := Measure.map_map hΦ₂ hg₁ (μ := ℙ₁[|X_f ⁻¹' gridCube b δ₁ m])
  rw [hLHS, hRHS, ← hmap₂, ← hmap₁, hjoint_eq]

/-- Theorem 5.9 (`\label{sampling_thm}`, component count $\mathcal{M}_{\#}$): component-count
counterpart of `map_cardMAS_uniform_eq`. -/
theorem map_compCountMAS_uniform_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (b : Module.Basis (Fin n) ℝ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : Finset (Fin n → ℤ)} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {L₁ : Ω₁ → (E →L[ℝ] E)} {X_f : Ω₁ → E}
    {L₂ : Ω₂ → (E →L[ℝ] E)} {Y_f : Ω₂ → E}
    (hL₁ : Measurable L₁) (hL₁_lt : ∀ ω, ‖L₁ ω‖ < 1) (hX : Measurable X_f) (hind₁ : L₁ ⟂ᵢ[ℙ₁] X_f)
    (hL₂ : Measurable L₂) (hL₂_lt : ∀ ω, ‖L₂ ω‖ < 1) (hY : Measurable Y_f) (hind₂ : L₂ ⟂ᵢ[ℙ₂] Y_f)
    (hL_law : Measure.map L₁ ℙ₁ = Measure.map L₂ ℙ₂)
    (hUnif₁ : Measure.map X_f ℙ₁ = μ[|⋃ m ∈ M₁, gridCube b δ₁ m])
    (hUnif₂ : Measure.map Y_f ℙ₂ = μ[|⋃ m ∈ M₂, gridCube b δ₂ m])
    {m : Fin n → ℤ} (hm : m ∈ M₁) :
    Measure.map (fun ω ↦ compCountMAS b δ₂ (L₂ ω) (Y_f ω)) ℙ₂ =
      Measure.map (fun ω ↦ compCountMAS b δ₁ (L₁ ω) (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨_, hne₁, hmap₁, _⟩ :=
    uniform_cube_union_cond_props b μ hδ₁ hM₁ hX hUnif₁
  obtain ⟨_, hne₂, hmap₂, hcond₂⟩ :=
    uniform_cube_union_cond_props b μ hδ₂ hM₂ hY hUnif₂
  obtain ⟨m', hm'⟩ := hM₂
  have hm₁_nz : ℙ₁ (X_f ⁻¹' gridCube b δ₁ m) ≠ 0 := hne₁ m hm
  have hm'₂_nz : ℙ₂ (Y_f ⁻¹' gridCube b δ₂ m') ≠ 0 := hne₂ m' hm'
  rw [map_compCountMAS_eq_map_cond b hδ₂ hL₂ hL₂_lt hY hind₂ hcond₂ hm'₂_nz]
  let φ : E → E := fun x ↦ (δ₂ / δ₁) • x - gridPoint b δ₂ (m - m')
  have hφ_meas : Measurable φ :=
    ((continuous_const_smul (δ₂ / δ₁)).sub continuous_const).measurable
  have hXφ : Measure.map (fun ω ↦ φ (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) =
      Measure.map Y_f (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) := by
    change Measure.map (φ ∘ X_f) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) = _
    rw [← Measure.map_map hφ_meas hX, hmap₁ m hm, hmap₂ m' hm']
    exact cond_cube_scale_sub_eq b μ hδ₁ hδ₂ m m'
  have hC₁ : MeasurableSet[MeasurableSpace.comap X_f ‹_›] (X_f ⁻¹' gridCube b δ₁ m) :=
    ⟨gridCube b δ₁ m, measurableSet_gridCube b δ₁ m, rfl⟩
  have hC₂ : MeasurableSet[MeasurableSpace.comap Y_f ‹_›] (Y_f ⁻¹' gridCube b δ₂ m') :=
    ⟨gridCube b δ₂ m', measurableSet_gridCube b δ₂ m', rfl⟩
  have hjoint₁ : Measure.map (fun ω ↦ (L₁ ω, φ (X_f ω))) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) =
      (Measure.map L₁ ℙ₁).prod
        (Measure.map (fun ω ↦ φ (X_f ω)) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m])) :=
    map_prod_cond_eq_prod hL₁ hX hind₁ hC₁ hm₁_nz hφ_meas
  have hjoint₂ : Measure.map (fun ω ↦ (L₂ ω, Y_f ω)) (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) =
      (Measure.map L₂ ℙ₂).prod (Measure.map Y_f (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m'])) := by
    simpa using map_prod_cond_eq_prod hL₂ hY hind₂ hC₂ hm'₂_nz measurable_id
  have hjoint_eq :
      Measure.map (fun ω ↦ (L₂ ω, Y_f ω)) (ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m']) =
        Measure.map (fun ω ↦ (L₁ ω, φ (X_f ω))) (ℙ₁[|X_f ⁻¹' gridCube b δ₁ m]) := by
    rw [hjoint₁, hjoint₂, hL_law, hXφ]
  let Φ₂ : (E →L[ℝ] E) × E → ℕ := fun p ↦ if ‖p.1‖ < 1 then compCountMAS b δ₂ p.1 p.2 else 0
  have hΦ₂ : Measurable Φ₂ := measurable_compCountMAS_ite b hδ₂
  have hLHS : (fun ω ↦ compCountMAS b δ₂ (L₂ ω) (Y_f ω)) = Φ₂ ∘ (fun ω ↦ (L₂ ω, Y_f ω)) := by
    ext ω; simp [Φ₂, hL₂_lt ω]
  have hRHS : (fun ω ↦ compCountMAS b δ₁ (L₁ ω) (X_f ω)) = Φ₂ ∘ (fun ω ↦ (L₁ ω, φ (X_f ω))) := by
    ext ω
    simp only [Φ₂, Function.comp_apply, hL₁_lt ω, ↓reduceIte, φ]
    exact (compCountMAS_scale_sub_gridPoint b hδ₁ hδ₂ (L₁ ω) (X_f ω) (m - m')).symm
  have hg₂ : Measurable (fun ω ↦ (L₂ ω, Y_f ω)) := hL₂.prodMk hY
  have hg₁ : Measurable (fun ω ↦ (L₁ ω, φ (X_f ω))) := hL₁.prodMk (hφ_meas.comp hX)
  have hmap₂ := Measure.map_map hΦ₂ hg₂ (μ := ℙ₂[|Y_f ⁻¹' gridCube b δ₂ m'])
  have hmap₁ := Measure.map_map hΦ₂ hg₁ (μ := ℙ₁[|X_f ⁻¹' gridCube b δ₁ m])
  rw [hLHS, hRHS, ← hmap₂, ← hmap₁, hjoint_eq]

/-- Joint intended-domain non-vacuity witness on Euclidean $\mathbb{R}^2$ verifying that all
hypotheses of Theorem 5.9 (`map_cardMAS_uniform_eq` / `map_compCountMAS_uniform_eq`) and Lemma 5.8
are jointly inhabited for distinct scales $\delta_1 = 1$, $\delta_2 = 2$, multi-cube regions, and a
nonzero contractive linear map $L = \frac{1}{3} I$. -/
theorem exists_nonvacuous_sampling_thm :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let b := euclidBasis 2
    let μ : Measure E₂ := Measure.addHaar
    let M₁ : Finset (Fin 2 → ℤ) := {0}
    let M₂ : Finset (Fin 2 → ℤ) := {0, fun _ ↦ 1}
    let ℙ₁ : Measure E₂ := μ[|⋃ m ∈ M₁, gridCube b 1 m]
    let ℙ₂ : Measure E₂ := μ[|⋃ m ∈ M₂, gridCube b 2 m]
    let L₀ : E₂ →L[ℝ] E₂ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ E₂
    IsProbabilityMeasure ℙ₁ ∧ IsProbabilityMeasure ℙ₂ ∧
    ‖L₀‖ < 1 ∧
    Measure.map (fun _ : E₂ ↦ L₀) ℙ₁ = Measure.map (fun _ : E₂ ↦ L₀) ℙ₂ ∧
    (fun _ : E₂ ↦ L₀) ⟂ᵢ[ℙ₁] id ∧ (fun _ : E₂ ↦ L₀) ⟂ᵢ[ℙ₂] id ∧
    Measure.map (fun ω : E₂ ↦ cardMAS b 2 L₀ ω) ℙ₂ =
      Measure.map (fun ω : E₂ ↦ cardMAS b 1 L₀ ω) (ℙ₁[|id ⁻¹' gridCube b 1 0]) := by
  dsimp only
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := euclidBasis 2
  let μ : Measure E₂ := Measure.addHaar
  let M₁ : Finset (Fin 2 → ℤ) := {0}
  let M₂ : Finset (Fin 2 → ℤ) := {0, fun _ ↦ 1}
  let ℙ₁ : Measure E₂ := μ[|⋃ m ∈ M₁, gridCube b 1 m]
  let ℙ₂ : Measure E₂ := μ[|⋃ m ∈ M₂, gridCube b 2 m]
  let L₀ : E₂ →L[ℝ] E₂ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ E₂
  have hM₁ : M₁.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hM₂ : M₂.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  have h1 := cube_union_measure_ne_zero_and_ne_top b μ one_pos hM₁
  have h2 := cube_union_measure_ne_zero_and_ne_top b μ two_pos hM₂
  have hℙ₁ : IsProbabilityMeasure ℙ₁ := cond_isProbabilityMeasure_of_finite h1.1 h1.2
  have hℙ₂ : IsProbabilityMeasure ℙ₂ := cond_isProbabilityMeasure_of_finite h2.1 h2.2
  have hL₀ : ‖L₀‖ < 1 := by
    have hnorm : ‖L₀‖ ≤ |(1 / 3 : ℝ)| * ‖ContinuousLinearMap.id ℝ E₂‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    have hid : ‖ContinuousLinearMap.id ℝ E₂‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h13 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E₂)]
  have hlaw : Measure.map (fun _ : E₂ ↦ L₀) ℙ₁ = Measure.map (fun _ : E₂ ↦ L₀) ℙ₂ := by
    simp only [Measure.map_const, measure_univ, one_smul]
  refine ⟨hℙ₁, hℙ₂, hL₀, hlaw, indepFun_const_left L₀ id, indepFun_const_left L₀ id, ?_⟩
  exact map_cardMAS_uniform_eq b μ one_pos two_pos hM₁ hM₂ measurable_const (fun _ ↦ hL₀)
    measurable_id (indepFun_const_left L₀ id) measurable_const (fun _ ↦ hL₀) measurable_id
    (indepFun_const_left L₀ id) hlaw (by simp [ℙ₁, M₁]) (by simp [ℙ₂, M₂])
    (Finset.mem_singleton_self 0)

end RandomAffine

end Papers.arxiv_2410_15139
