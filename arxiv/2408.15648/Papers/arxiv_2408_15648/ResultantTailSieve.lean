module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15648.ProjectiveBoxDensity
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2408_15648.BoxSchanuel
import Papers.arxiv_2408_15648.CoprimeBoxSieve
import Papers.arxiv_2408_15648.FiniteFieldEquations
import Papers.arxiv_2408_15648.GenericResultantIrreducibility

/-!
# Resultant Prime-Power Tail Sieve Estimates

Formalizes the affine prime-power resultant tail locus `divResTailSet d k Z` (`p^k ∣ 𝔯(C)` for some
prime `p > Z`) and proves the analytical tail-sieve vanishing theorems at the heart of Propositions
4.14 and 4.15 of `arXiv:2408.15648v3`: for every `d ≥ 2`, the upper affine height density of
`divResTailSet d (2 * d) Z` and every `i`-th upper affine weak box density of `divResTailSet d d Z`
tend to `0` as `Z → ∞` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.divResTailSet`, `Papers.arxiv_2408_15648.divResTailSet_def`,
  `Papers.arxiv_2408_15648.mem_divResTailSet_iff`: set of integer tuples `C ∈ ℤ^{2d+2}` for which
  some prime `p > Z` satisfies `p^k ∣ 𝔯(C)`.
* `Papers.arxiv_2408_15648.tendsto_upperAffineHeightDensity_divResTailSet`: as `Z → ∞`,
  `upperAffineHeightDensity d (divResTailSet d (2 * d) Z) → 0` for `d ≥ 2`.
* `Papers.arxiv_2408_15648.tendsto_upperAffineWeakBoxDensity_divResTailSet`: as `Z → ∞`,
  `upperAffineWeakBoxDensity d i (divResTailSet d d Z) → 0` for `d ≥ 2` and every coordinate `i`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.3, Proposition 4.14 (`v5_Submitted.tex:907-944`) and
  Proposition 4.15 (`v5_Submitted.tex:948-1006`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Polynomial Topology

/-! ### 1. Prime-power resultant tail set and partition components -/

/-- Affine resultant prime-power tail locus `{C ∈ ℤ^{2d+2} | ∃ p > Z prime, p^k ∣ 𝔯(C)}`
(`v5_Submitted.tex:905, 913-915, 947, 954-956`). -/
def divResTailSet (d k : ℕ) (Z : ℝ) : Set (Fin (2 * d + 2) → ℤ) :=
  {C | ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
    (p : ℤ) ^ k ∣ MvPolynomial.eval C (genericResultant d)}

/-- Definitional unfolding of `divResTailSet`. -/
theorem divResTailSet_def (d k : ℕ) (Z : ℝ) :
    divResTailSet d k Z =
      {C | ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
        (p : ℤ) ^ k ∣ MvPolynomial.eval C (genericResultant d)} :=
  rfl

/-- Membership characterization for `divResTailSet`. -/
@[simp, grind =]
theorem mem_divResTailSet_iff {d k : ℕ} {Z : ℝ} {C : Fin (2 * d + 2) → ℤ} :
    C ∈ divResTailSet d k Z ↔
      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
        (p : ℤ) ^ k ∣ MvPolynomial.eval C (genericResultant d) :=
  Iff.rfl

private def resPderivTailSet (d : ℕ) (i : Fin (2 * d + 2)) (Z : ℝ) :
    Set (Fin (2 * d + 2) → ℤ) :=
  {C | ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
    (p : ℤ) ∣ MvPolynomial.eval C (genericResultant d) ∧
    (p : ℤ) ∣ MvPolynomial.eval C (MvPolynomial.pderiv i (genericResultant d))}

private def resZeroSet (d : ℕ) : Set (Fin (2 * d + 2) → ℤ) :=
  {C | MvPolynomial.eval C (genericResultant d) = 0}

private def resSmoothTailSet (d k : ℕ) (i : Fin (2 * d + 2)) (Z : ℝ) :
    Set (Fin (2 * d + 2) → ℤ) :=
  {C | MvPolynomial.eval C (genericResultant d) ≠ 0 ∧
    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
      (p : ℤ) ^ k ∣ MvPolynomial.eval C (genericResultant d) ∧
      ¬ ((p : ℤ) ∣ MvPolynomial.eval C (MvPolynomial.pderiv i (genericResultant d)))}

private lemma divResTailSet_subset_partition {d k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * d + 2))
    (Z : ℝ) :
    divResTailSet d k Z ⊆
      (resPderivTailSet d i Z ∪ resZeroSet d) ∪ resSmoothTailSet d k i Z := by
  intro C hC
  rcases mem_divResTailSet_iff.mp hC with ⟨p, hp, hpZ, hpk⟩
  by_cases hps : (p : ℤ) ∣ MvPolynomial.eval C (MvPolynomial.pderiv i (genericResultant d))
  · exact Or.inl (Or.inl ⟨p, hp, hpZ, (dvd_pow_self (p : ℤ) (by omega)).trans hpk, hps⟩)
  · by_cases hz : MvPolynomial.eval C (genericResultant d) = 0
    · exact Or.inl (Or.inr hz)
    · exact Or.inr ⟨hz, p, hp, hpZ, hpk, hps⟩

/-! ### 2. Subadditivity of upper affine height and weak box densities -/

private lemma limsup_le_of_eventually_le_tendsto {α : Type*} {f : Filter α} [NeBot f]
    {u v : α → ℝ} {a b L : ℝ} (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b)
    (huv : ∀ᶠ x in f, u x ≤ v x) (hv : Tendsto v f (𝓝 L)) :
    Filter.limsup u f ≤ L := by
  obtain ⟨_, _, hcob, _⟩ := isBoundedUnder_of_eventually_Icc hu
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcob ?_
  filter_upwards [huv, (tendsto_order.mp hv).2 (L + ε) (by linarith)] with x h1 h2
  exact h1.trans h2.le

private lemma affineBoxRatio_mono (d : ℕ) {A B : Set (Fin (2 * d + 2) → ℤ)} (hAB : A ⊆ B)
    (r : Fin (2 * d + 2) → ℝ) :
    affineBoxRatio d A r ≤ affineBoxRatio d B r := by
  rw [affineBoxRatio_def, affineBoxRatio_def]
  gcongr
  rw [intBoxCount_def, intBoxCount_def]
  exact Nat.card_mono (finite_intBoxSlice B r) fun C hC ↦ ⟨hAB hC.1, hC.2⟩

private lemma affineBoxRatio_union_le (d : ℕ) (A B : Set (Fin (2 * d + 2) → ℤ))
    (r : Fin (2 * d + 2) → ℝ) :
    affineBoxRatio d (A ∪ B) r ≤ affineBoxRatio d A r + affineBoxRatio d B r := by
  rw [affineBoxRatio_def, affineBoxRatio_def, affineBoxRatio_def, ← add_div]
  gcongr
  have hsub : intBoxSlice (A ∪ B) r ⊆ intBoxSlice A r ∪ intBoxSlice B r := fun C ⟨h1, h2⟩ ↦
    h1.elim (fun h ↦ Or.inl ⟨h, h2⟩) (fun h ↦ Or.inr ⟨h, h2⟩)
  have hnat : intBoxCount (A ∪ B) r ≤ intBoxCount A r + intBoxCount B r := by
    rw [intBoxCount_def, intBoxCount_def, intBoxCount_def,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub
      ((finite_intBoxSlice A r).union (finite_intBoxSlice B r))).trans (Set.ncard_union_le _ _)
  exact_mod_cast hnat

private lemma upperAffineHeightDensity_nonneg (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    0 ≤ upperAffineHeightDensity d S := by
  rw [(affineHeightDensity_eq_diag_affineBoxRatio d S).2]
  have hbd : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ affineBoxRatio d S (fun _ ↦ x) ∧ affineBoxRatio d S (fun _ ↦ x) ≤ 1 :=
    Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d S (fun _ ↦ x)
  obtain ⟨hube, huge, _, hcobge⟩ := isBoundedUnder_of_eventually_Icc hbd
  exact (le_liminf_of_le hcobge (Eventually.of_forall fun x ↦
    (affineBoxRatio_mem_Icc d S (fun _ ↦ x)).1)).trans (liminf_le_limsup hube huge)

private lemma upperAffineHeightDensity_subset_union_le (d : ℕ)
    {S A B : Set (Fin (2 * d + 2) → ℤ)} (hsub : S ⊆ A ∪ B) :
    upperAffineHeightDensity d S ≤
      upperAffineHeightDensity d A + upperAffineHeightDensity d B := by
  rw [(affineHeightDensity_eq_diag_affineBoxRatio d S).2,
    (affineHeightDensity_eq_diag_affineBoxRatio d A).2,
    (affineHeightDensity_eq_diag_affineBoxRatio d B).2]
  have hbd (T : Set (Fin (2 * d + 2) → ℤ)) :
      ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ affineBoxRatio d T (fun _ ↦ x) ∧ affineBoxRatio d T (fun _ ↦ x) ≤ 1 :=
    Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d T (fun _ ↦ x)
  have hmono : Filter.limsup (fun x ↦ affineBoxRatio d S (fun _ ↦ x)) Filter.atTop ≤
      Filter.limsup (fun x ↦ affineBoxRatio d A (fun _ ↦ x) +
        affineBoxRatio d B (fun _ ↦ x)) Filter.atTop :=
    limsup_mono_of_bounded
      (Eventually.of_forall fun x ↦ ⟨(affineBoxRatio_mem_Icc d S (fun _ ↦ x)).1,
        (affineBoxRatio_mem_Icc d S (fun _ ↦ x)).2.trans (by norm_num)⟩)
      (Eventually.of_forall fun x ↦
        ⟨add_nonneg (affineBoxRatio_mem_Icc d A (fun _ ↦ x)).1
          (affineBoxRatio_mem_Icc d B (fun _ ↦ x)).1,
          add_le_add (affineBoxRatio_mem_Icc d A (fun _ ↦ x)).2
            (affineBoxRatio_mem_Icc d B (fun _ ↦ x)).2⟩)
      (Eventually.of_forall fun x ↦
        (affineBoxRatio_mono d hsub (fun _ ↦ x)).trans (affineBoxRatio_union_le d A B _))
  exact hmono.trans (limsup_add_le_of_bounded (hbd A) (hbd B))

private lemma inner_weakBox_limsup_mem_Icc (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
    0 ≤ Filter.limsup (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop ∧
      Filter.limsup (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop ≤ 1 := by
  have hbd : ∀ᶠ rn : ℝ in Filter.atTop,
      0 ≤ affineBoxRatio d S (spliceVec i rHat rn) ∧
        affineBoxRatio d S (spliceVec i rHat rn) ≤ 1 :=
    Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d S (spliceVec i rHat rn)
  obtain ⟨hube, huge, hcoble, hcobge⟩ := isBoundedUnder_of_eventually_Icc hbd
  exact ⟨(le_liminf_of_le hcobge (Eventually.of_forall fun rn ↦
      (affineBoxRatio_mem_Icc d S (spliceVec i rHat rn)).1)).trans (liminf_le_limsup hube huge),
    limsup_le_of_le hcoble (Eventually.of_forall fun rn ↦
      (affineBoxRatio_mem_Icc d S (spliceVec i rHat rn)).2)⟩

private lemma upperAffineWeakBoxDensity_nonneg (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    0 ≤ upperAffineWeakBoxDensity d i S := by
  rw [upperAffineWeakBoxDensity_def]
  have hbd := Eventually.of_forall (f := hatBoxFilter (2 * d + 2) i)
    (inner_weakBox_limsup_mem_Icc d i S)
  obtain ⟨hube, huge, _, hcobge⟩ := isBoundedUnder_of_eventually_Icc hbd
  exact (le_liminf_of_le hcobge (Eventually.of_forall fun rHat ↦
    (inner_weakBox_limsup_mem_Icc d i S rHat).1)).trans (liminf_le_limsup hube huge)

private lemma upperAffineWeakBoxDensity_subset_union_le (d : ℕ) (i : Fin (2 * d + 2))
    {S A B : Set (Fin (2 * d + 2) → ℤ)} (hsub : S ⊆ A ∪ B) :
    upperAffineWeakBoxDensity d i S ≤
      upperAffineWeakBoxDensity d i A + upperAffineWeakBoxDensity d i B := by
  rw [upperAffineWeakBoxDensity_def, upperAffineWeakBoxDensity_def, upperAffineWeakBoxDensity_def]
  let g (T : Set (Fin (2 * d + 2) → ℤ)) (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) : ℝ :=
    Filter.limsup (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop
  have hinner_le (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
      g S rHat ≤ g A rHat + g B rHat := by
    have hbd (T : Set (Fin (2 * d + 2) → ℤ)) :
        ∀ᶠ rn : ℝ in Filter.atTop,
          0 ≤ affineBoxRatio d T (spliceVec i rHat rn) ∧
            affineBoxRatio d T (spliceVec i rHat rn) ≤ 1 :=
      Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d T (spliceVec i rHat rn)
    have hmono : g S rHat ≤
        Filter.limsup (fun rn ↦ affineBoxRatio d A (spliceVec i rHat rn) +
          affineBoxRatio d B (spliceVec i rHat rn)) Filter.atTop :=
      limsup_mono_of_bounded
        (Eventually.of_forall fun rn ↦ ⟨(affineBoxRatio_mem_Icc d S (spliceVec i rHat rn)).1,
          (affineBoxRatio_mem_Icc d S (spliceVec i rHat rn)).2.trans (by norm_num)⟩)
        (Eventually.of_forall fun rn ↦
          ⟨add_nonneg (affineBoxRatio_mem_Icc d A (spliceVec i rHat rn)).1
            (affineBoxRatio_mem_Icc d B (spliceVec i rHat rn)).1,
            add_le_add (affineBoxRatio_mem_Icc d A (spliceVec i rHat rn)).2
              (affineBoxRatio_mem_Icc d B (spliceVec i rHat rn)).2⟩)
        (Eventually.of_forall fun rn ↦
          (affineBoxRatio_mono d hsub _).trans (affineBoxRatio_union_le d A B _))
    exact hmono.trans (limsup_add_le_of_bounded (hbd A) (hbd B))
  have hmono_outer : Filter.limsup (g S) (hatBoxFilter (2 * d + 2) i) ≤
      Filter.limsup (fun rHat ↦ g A rHat + g B rHat) (hatBoxFilter (2 * d + 2) i) :=
    limsup_mono_of_bounded
      (Eventually.of_forall fun rHat ↦ ⟨(inner_weakBox_limsup_mem_Icc d i S rHat).1,
        (inner_weakBox_limsup_mem_Icc d i S rHat).2.trans (by norm_num)⟩)
      (Eventually.of_forall fun rHat ↦
        ⟨add_nonneg (inner_weakBox_limsup_mem_Icc d i A rHat).1
          (inner_weakBox_limsup_mem_Icc d i B rHat).1,
          add_le_add (inner_weakBox_limsup_mem_Icc d i A rHat).2
            (inner_weakBox_limsup_mem_Icc d i B rHat).2⟩)
      (Eventually.of_forall hinner_le)
  exact hmono_outer.trans (limsup_add_le_of_bounded
    (Eventually.of_forall (inner_weakBox_limsup_mem_Icc d i A))
    (Eventually.of_forall (inner_weakBox_limsup_mem_Icc d i B)))

/-! ### 3. Coprime partial-derivative tail (`S_{>Z}`) and zero-locus (`A`) estimates -/

private lemma tendsto_upperAffineBoxDensity_resPderivTailSet {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (2 * d + 2)) :
    Tendsto (fun Z : ℝ ↦ upperAffineBoxDensity d (resPderivTailSet d i Z))
      Filter.atTop (𝓝 0) := by
  let sPoly := MvPolynomial.pderiv i (genericResultant d)
  have hdeg_lt : sPoly.totalDegree < (genericResultant d).totalDegree := by
    rw [totalDegree_pderiv_genericResultant hd i, totalDegree_genericResultant d]
    omega
  have hcop : IsRelPrime ((genericResultant d).map (Int.castRingHom ℚ))
      (sPoly.map (Int.castRingHom ℚ)) :=
    isRelPrime_of_irreducible_of_totalDegree_lt (irreducible_genericResultant_rat hd)
      (pderiv_genericResultant_ne_zero hd i) hdeg_lt
  have hpoonen := tendsto_limsup_coprime_prime_div_box (by omega : 1 ≤ 2 * d + 2) hcop
  refine hpoonen.congr fun Z ↦ ?_
  rw [upperAffineBoxDensity_def, boxFilter_def]
  congr 1
  ext r
  rw [affineBoxRatio_def, intBoxCount_def, intBoxSlice_def, coprimeTailCount_def,
    boxCount_def, intBox_def, boxCard_def]
  have hset :
      {C : Fin (2 * d + 2) → ℤ |
        (∀ j, |(C j : ℝ)| ≤ r j) ∧
          ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
            (p : ℤ) ∣ MvPolynomial.eval C (genericResultant d) ∧
            (p : ℤ) ∣ MvPolynomial.eval C sPoly} =
      {C ∈ resPderivTailSet d i Z | ∀ j, |(C j : ℝ)| ≤ r j} := by
    ext C
    exact and_comm
  rw [hset]

private noncomputable def symmIcc (t : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)

private lemma mem_symmIcc_iff {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    z ∈ symmIcc t ↔ |(z : ℝ)| ≤ t :=
  (abs_intCast_le_iff_mem_Icc ht).symm

private lemma card_symmIcc (t : ℝ) : (symmIcc t).card = 2 * ⌊t⌋₊ + 1 := by
  rw [symmIcc, Int.card_Icc]
  omega

private lemma card_symmIcc_pos (t : ℝ) : 0 < (symmIcc t).card := by
  rw [card_symmIcc]
  omega

private lemma le_card_symmIcc (t : ℝ) : t ≤ ((symmIcc t).card : ℝ) := by
  rw [card_symmIcc]
  push_cast
  have hlt := Nat.lt_floor_add_one t
  have hnn : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg ⌊t⌋₊
  linarith

private noncomputable def boxFinset {N : ℕ} (r : Fin N → ℝ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun j ↦ symmIcc (r j)

private lemma boxCount_eq_card_boxFinset {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 0 ≤ r j) :
    boxCount r = (boxFinset r).card := by
  rw [boxCount_eq_prod hr, boxFinset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ (card_symmIcc (r j)).symm

private lemma intBoxCount_eq_card_filter {N : ℕ} (S : Set (Fin N → ℤ))
    [DecidablePred (· ∈ S)] {r : Fin N → ℝ} (hr : ∀ j, 0 ≤ r j) :
    intBoxCount S r = ((boxFinset r).filter (· ∈ S)).card := by
  rw [intBoxCount_def]
  let F := (boxFinset r).filter (· ∈ S)
  have heq : Nat.card (intBoxSlice S r) = Nat.card ↥F := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ ?_)
    simp only [mem_intBoxSlice_iff, F, Finset.mem_filter, boxFinset, Fintype.mem_piFinset,
      and_comm]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ (mem_symmIcc_iff (hr j) (C j)).symm
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasAffineBoxDensity_resZeroSet (d : ℕ) :
    HasAffineBoxDensity d (resZeroSet d) 0 := by
  classical
  rw [hasAffineBoxDensity_def]
  have hsum_zero : Tendsto
      (fun r : Fin (2 * d + 2) → ℝ ↦ ∑ j : Fin (2 * d + 2), (d : ℝ) / r j)
      (boxFilter (2 * d + 2)) (𝓝 0) := by
    refine tendsto_sum_zero Finset.univ fun j _ ↦ ?_
    have hj : Tendsto (fun r : Fin (2 * d + 2) → ℝ ↦ r j) (boxFilter (2 * d + 2)) Filter.atTop := by
      rw [boxFilter_def]
      exact Filter.tendsto_eval_pi _ j
    exact tendsto_const_nhds.div_atTop hj
  refine squeeze_zero' (Eventually.of_forall fun r ↦ (affineBoxRatio_mem_Icc d _ r).1) ?_ hsum_zero
  rw [eventually_boxFilter_iff (by omega)]
  refine ⟨1, fun r hr1 ↦ ?_⟩
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ zero_le_one.trans (hr1 j)
  rw [affineBoxRatio_def, intBoxCount_eq_card_filter (resZeroSet d) hr0,
    boxCount_eq_card_boxFinset hr0]
  have hsz := MvPolynomial.schwartz_zippel_sum_degreeOf (genericResultant_ne_zero d)
    (fun j ↦ symmIcc (r j))
  have hcast := (NNRat.cast_le (K := ℝ)).mpr hsz
  rw [NNRat.cast_div, NNRat.cast_natCast, ← NNRat.coe_castHom, map_prod, map_sum] at hcast
  simp only [NNRat.coe_castHom, NNRat.cast_div, NNRat.cast_natCast] at hcast
  have hprod : (∏ j : Fin (2 * d + 2), ((symmIcc (r j)).card : ℝ)) = ((boxFinset r).card : ℝ) := by
    rw [boxFinset, Fintype.card_piFinset, Nat.cast_prod]
  have hfilt : ((boxFinset r).filter (· ∈ resZeroSet d)) =
      (Fintype.piFinset fun j ↦ symmIcc (r j)).filter
        (fun C ↦ MvPolynomial.eval C (genericResultant d) = 0) := by
    ext C
    simp [boxFinset, resZeroSet]
  rw [hfilt, ← hprod]
  refine hcast.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hr_pos : 0 < r j := lt_of_lt_of_le zero_lt_one (hr1 j)
  have hdeg : ((genericResultant d).degreeOf j : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast degreeOf_genericResultant_le d j
  calc ((genericResultant d).degreeOf j : ℝ) / ((symmIcc (r j)).card : ℝ)
      ≤ (d : ℝ) / ((symmIcc (r j)).card : ℝ) :=
        div_le_div_of_nonneg_right hdeg (Nat.cast_nonneg _)
    _ ≤ (d : ℝ) / r j :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) hr_pos (le_card_symmIcc (r j))

private lemma upperAffineHeightDensity_resZeroSet (d : ℕ) :
    upperAffineHeightDensity d (resZeroSet d) = 0 :=
  (hasAffineBoxDensity_resZeroSet d).hasAffineHeightDensity.limsup_eq

private lemma upperAffineWeakBoxDensity_resZeroSet (d : ℕ) (i : Fin (2 * d + 2)) :
    upperAffineWeakBoxDensity d i (resZeroSet d) = 0 :=
  ((hasAffineBoxDensity_resZeroSet d).hasAffineWeakBoxDensity i).2

/-! ### 4. Coordinate specialization, Hensel fiber bound, and prime-counting tail -/

private def spliceCoord {α : Type*} {N : ℕ} (i : Fin N)
    (Q : {j : Fin N // j ≠ i} → α) (u : α) : Fin N → α :=
  fun j ↦ if h : j = i then u else Q ⟨j, h⟩

private noncomputable def specPoly {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (i : Fin N)
    (Q : {j : Fin N // j ≠ i} → ℤ) : ℤ[X] :=
  MvPolynomial.aeval
    (fun j : Fin N ↦ if h : j = i then Polynomial.X else Polynomial.C (Q ⟨j, h⟩)) P

private lemma eval_specPoly {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (i : Fin N)
    (Q : {j : Fin N // j ≠ i} → ℤ) (u : ℤ) :
    Polynomial.eval u (specPoly P i Q) = MvPolynomial.eval (spliceCoord i Q u) P := by
  change ((Polynomial.aeval u).comp (MvPolynomial.aeval _)) P = MvPolynomial.aeval _ P
  congr 1
  ext j
  by_cases hj : j = i <;> simp [spliceCoord, hj]

private lemma natDegree_specPoly_le {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (i : Fin N)
    (Q : {j : Fin N // j ≠ i} → ℤ) :
    (specPoly P i Q).natDegree ≤ P.degreeOf i := by
  let w : Fin N → ℤ[X] := fun j ↦ if h : j = i then Polynomial.X else Polynomial.C (Q ⟨j, h⟩)
  change (MvPolynomial.aeval w P).natDegree ≤ P.degreeOf i
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hterm : ∀ j ∈ m.support, (w j ^ m j).natDegree ≤ if j = i then m i else 0 := by
    intro j _
    by_cases hji : j = i
    · subst hji; simp [w]
    · simp [w, hji]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun μ : Fin N →₀ ℕ ↦ μ i) hm
  · exact Nat.zero_le _

private lemma derivative_specPoly {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (i : Fin N)
    (Q : {j : Fin N // j ≠ i} → ℤ) :
    (specPoly P i Q).derivative = specPoly (MvPolynomial.pderiv i P) i Q := by
  let w : Fin N → ℤ[X] := fun j ↦ if h : j = i then Polynomial.X else Polynomial.C (Q ⟨j, h⟩)
  change (MvPolynomial.aeval w P).derivative = MvPolynomial.aeval w (MvPolynomial.pderiv i P)
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.derivative_add, ih₁, ih₂, Derivation.map_add, map_add]
  | mul_X P₀ j ih =>
    rw [map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      ih, MvPolynomial.aeval_X]
    by_cases hji : j = i
    · subst hji
      simp [w]
    · simp [w, hji]

private lemma aeval_intCast_eq_cast {R : Type*} [CommRing R] (P : ℤ[X]) (u : ℤ) :
    Polynomial.aeval (u : R) P = ↑(Polynomial.eval u P) := by
  rw [Polynomial.aeval_def, show algebraMap ℤ R = Int.castRingHom R from RingHom.ext_int _ _]
  simp

private lemma eval_map_intCast {R : Type*} [CommRing R] (P : ℤ[X]) (a : R) :
    Polynomial.eval a (P.map (Int.castRingHom R)) = Polynomial.aeval a P := by
  rw [Polynomial.eval_map, Polynomial.aeval_def,
    show algebraMap ℤ R = Int.castRingHom R from RingHom.ext_int _ _]

private lemma card_symmIcc_zmod_eq_le {M : ℕ} (t : ℝ) (b : ZMod M) :
    ((symmIcc t).filter fun u : ℤ ↦ (u : ZMod M) = b).card ≤ (2 * ⌊t⌋₊) / M + 1 := by
  set S := (symmIcc t).filter fun u : ℤ ↦ (u : ZMod M) = b
  by_cases hS : S.Nonempty
  · let u₀ := S.min' hS
    have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hu₀_mem).1 with ⟨hu₀_lo, _⟩
    have hu₀_mod : (u₀ : ZMod M) = b := (Finset.mem_filter.mp hu₀_mem).2
    rw [← Finset.card_range ((2 * ⌊t⌋₊) / M + 1)]
    refine Finset.card_le_card_of_injOn (fun u : ℤ ↦ (u - u₀).toNat / M) ?_ ?_
    · intro u hu
      have hu_S := Finset.mem_coe.mp hu
      have hu_ge : u₀ ≤ u := Finset.min'_le S u hu_S
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hu_S).1 with ⟨_, hu_hi⟩
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (u - u₀).toNat ≤ 2 * ⌊t⌋₊))
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hu₁_S := Finset.mem_coe.mp hu₁
      have hu₂_S := Finset.mem_coe.mp hu₂
      have hge₁ : u₀ ≤ u₁ := Finset.min'_le S u₁ hu₁_S
      have hge₂ : u₀ ≤ u₂ := Finset.min'_le S u₂ hu₂_S
      have hdvd_of_mem {u : ℤ} (huS : u ∈ S) (hge : u₀ ≤ u) : M ∣ (u - u₀).toNat := by
        have hmod : ((u - u₀ : ℤ) : ZMod M) = 0 := by
          push_cast
          rw [(Finset.mem_filter.mp huS).2, hu₀_mod, sub_self]
        have hdvdZ : (M : ℤ) ∣ (u - u₀).toNat := by
          rw [Int.toNat_of_nonneg (by omega)]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hmod
        exact Int.natCast_dvd_natCast.mp hdvdZ
      have hnat_eq : (u₁ - u₀).toNat = (u₂ - u₀).toNat := by
        rw [← Nat.mul_div_cancel' (hdvd_of_mem hu₁_S hge₁),
          ← Nat.mul_div_cancel' (hdvd_of_mem hu₂_S hge₂), heq]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_symmIcc_hensel_le {p k d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (rn : ℝ)
    {g : ℤ[X]} (hdeg : g.natDegree ≤ d) :
    (((symmIcc rn).filter fun u : ℤ ↦
      (p : ℤ) ^ k ∣ Polynomial.eval u g ∧
        ¬ ((p : ℤ) ∣ Polynomial.eval u g.derivative)).card : ℝ) /
      ((symmIcc rn).card : ℝ) ≤
      (d : ℝ) * (1 / (p : ℝ) ^ k + 1 / ((symmIcc rn).card : ℝ)) := by
  classical
  set F := (symmIcc rn).filter fun u : ℤ ↦
    (p : ℤ) ^ k ∣ Polynomial.eval u g ∧ ¬ ((p : ℤ) ∣ Polynomial.eval u g.derivative)
  have hseg_pos : (0 : ℝ) < ((symmIcc rn).card : ℝ) := Nat.cast_pos.mpr (card_symmIcc_pos rn)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  by_cases hF : F.Nonempty
  · obtain ⟨u_wit, hu_wit⟩ := hF
    have hndvd_wit : ¬ ((p : ℤ) ∣ Polynomial.eval u_wit g.derivative) :=
      (Finset.mem_filter.mp hu_wit).2.2
    let gp : (ZMod p)[X] := g.map (Int.castRingHom (ZMod p))
    have hgp_ne : gp ≠ 0 := by
      intro h0
      have hd0 : gp.derivative = 0 := by simp [h0]
      have hev : Polynomial.eval (u_wit : ZMod p) gp.derivative = 0 := by simp [hd0]
      rw [Polynomial.derivative_map, eval_map_intCast, aeval_intCast_eq_cast] at hev
      exact hndvd_wit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hev)
    let R₀ : Finset (ZMod p) :=
      gp.roots.toFinset.filter fun a₀ : ZMod p ↦ Polynomial.aeval a₀ g.derivative ≠ 0
    have hR₀_card : R₀.card ≤ d :=
      (Finset.card_filter_le _ _).trans
        ((Multiset.toFinset_card_le gp.roots).trans
          (gp.card_roots'.trans (Polynomial.natDegree_map_le.trans hdeg)))
    have hex_lift (a₀ : R₀) :
        ∃! b : ZMod (p ^ k),
          ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) b = a₀.1 ∧
            Polynomial.aeval b g = 0 := by
      have ha₀_root : Polynomial.aeval a₀.1 g = 0 := by
        rw [← eval_map_intCast]
        exact (Polynomial.mem_roots hgp_ne).mp
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp a₀.2).1)
      exact existsUnique_hensel_lift_univariate_int hk g a₀.1 ha₀_root
        (Finset.mem_filter.mp a₀.2).2
    let liftRoot (a₀ : R₀) : ZMod (p ^ k) := (hex_lift a₀).choose
    have hsub : F ⊆ R₀.attach.biUnion
        (fun a₀ ↦ (symmIcc rn).filter fun u : ℤ ↦ (u : ZMod (p ^ k)) = liftRoot a₀) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_seg, hpk_dvd, hndvd⟩
      have hp_dvd : (p : ℤ) ∣ Polynomial.eval u g :=
        (dvd_pow_self (p : ℤ) (by omega)).trans hpk_dvd
      have hu_gp : Polynomial.eval (u : ZMod p) gp = 0 := by
        rw [eval_map_intCast, aeval_intCast_eq_cast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      have hu_der : Polynomial.aeval (u : ZMod p) g.derivative ≠ 0 := by
        rw [aeval_intCast_eq_cast]
        exact fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
      have hu_R₀ : (u : ZMod p) ∈ R₀ :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgp_ne).mpr hu_gp),
          hu_der⟩
      have hu_eq : (u : ZMod (p ^ k)) = liftRoot ⟨(u : ZMod p), hu_R₀⟩ := by
        refine (hex_lift ⟨(u : ZMod p), hu_R₀⟩).choose_spec.2 (u : ZMod (p ^ k)) ⟨by simp, ?_⟩
        rw [aeval_intCast_eq_cast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr (by simpa using hpk_dvd)
      exact Finset.mem_biUnion.mpr ⟨⟨(u : ZMod p), hu_R₀⟩, Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨hu_seg, hu_eq⟩⟩
    have hcard_nat : F.card ≤ d * ((2 * ⌊rn⌋₊) / p ^ k + 1) :=
      calc F.card
          ≤ ∑ a₀ ∈ R₀.attach,
              ((symmIcc rn).filter fun u : ℤ ↦ (u : ZMod (p ^ k)) = liftRoot a₀).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _a₀ ∈ R₀.attach, ((2 * ⌊rn⌋₊) / p ^ k + 1) :=
            Finset.sum_le_sum fun a₀ _ ↦ card_symmIcc_zmod_eq_le rn (liftRoot a₀)
        _ = R₀.card * ((2 * ⌊rn⌋₊) / p ^ k + 1) := by simp
        _ ≤ d * ((2 * ⌊rn⌋₊) / p ^ k + 1) := Nat.mul_le_mul_right _ hR₀_card
    have hquot_le : (((2 * ⌊rn⌋₊) / p ^ k : ℕ) : ℝ) ≤ ((symmIcc rn).card : ℝ) / (p : ℝ) ^ k := by
      rw [le_div_iff₀ hpk_pos]
      have hmul_nat : ((2 * ⌊rn⌋₊) / p ^ k) * p ^ k ≤ (symmIcc rn).card := by
        rw [card_symmIcc]
        exact (Nat.div_mul_le_self (2 * ⌊rn⌋₊) (p ^ k)).trans (Nat.le_succ _)
      exact_mod_cast hmul_nat
    calc (F.card : ℝ) / ((symmIcc rn).card : ℝ)
        ≤ ((d * ((2 * ⌊rn⌋₊) / p ^ k + 1) : ℕ) : ℝ) / ((symmIcc rn).card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_nat) hseg_pos.le
      _ = (d : ℝ) * ((((2 * ⌊rn⌋₊) / p ^ k : ℕ) : ℝ) + 1) / ((symmIcc rn).card : ℝ) := by
          push_cast; ring
      _ ≤ (d : ℝ) * (((symmIcc rn).card : ℝ) / (p : ℝ) ^ k + 1) / ((symmIcc rn).card : ℝ) := by
          gcongr
      _ = (d : ℝ) * (1 / (p : ℝ) ^ k + 1 / ((symmIcc rn).card : ℝ)) := by
          field_simp [hseg_pos.ne', hpk_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private noncomputable def tailPrimePowSum (k : ℕ) (Z : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ k else 0

private lemma summable_primePow_ite {k : ℕ} (hk : 2 ≤ k) (Z : ℝ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ k else 0) := by
  have hsum : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ k) :=
    (Real.summable_one_div_nat_pow (p := k)).mpr (by omega)
  refine hsum.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) fun p ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

private lemma sum_primesLE_inv_pow_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (Z : ℝ) :
    (∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ ↦ Z < (p : ℝ)), 1 / (p : ℝ) ^ k) ≤
      tailPrimePowSum k Z := by
  have heq : (∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ ↦ Z < (p : ℝ)), 1 / (p : ℝ) ^ k) =
      ∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ ↦ Z < (p : ℝ)),
        if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ k else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_le, hpZ⟩
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp_le).2
    simp [hpr, hpZ]
  rw [heq]
  exact (summable_primePow_ite hk Z).sum_le_tsum _ fun p _ ↦ by split_ifs <;> positivity

private lemma tendsto_tailPrimePowSum {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (tailPrimePowSum k) Filter.atTop (𝓝 0) := by
  unfold tailPrimePowSum
  have hsum : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ k) :=
    (Real.summable_one_div_nat_pow (p := k)).mpr (by omega)
  have hlim : Tendsto
      (fun Z : ℝ ↦ ∑' p : ℕ, if p.Prime ∧ Z < (p : ℝ) then 1 / (p : ℝ) ^ k else 0)
      Filter.atTop (𝓝 (∑' _p : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun p ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (p : ℝ)] with Z hZ
      have hnot : ¬ (p.Prime ∧ Z < (p : ℝ)) := fun ⟨_, hlt⟩ ↦ not_lt_of_ge hZ hlt
      simp [hnot]
    · refine Eventually.of_forall fun Z p ↦ ?_
      split_ifs <;> simp
  simpa only [tsum_zero] using hlim

private lemma tendsto_card_primesLE_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ ((Nat.primesLE ⌊c * y⌋₊).card : ℝ) / y) Filter.atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) Filter.atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦ (Real.log 4 + 1) / Real.log x) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [Chebyshev.eventually_primeCounting_le zero_lt_one,
        Filter.eventually_ge_atTop (Real.exp 1)] with x hcheb hexp
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp
      calc (Nat.primeCounting ⌊x⌋₊ : ℝ) / x
          ≤ ((Real.log 4 + 1) * x / Real.log x) / x :=
            div_le_div_of_nonneg_right hcheb hx_pos.le
        _ = (Real.log 4 + 1) / Real.log x := by
            rw [div_right_comm, mul_div_cancel_right₀ _ hx_pos.ne']
  have hcomp : Tendsto
      (fun y : ℝ ↦ c * ((Nat.primeCounting ⌊c * y⌋₊ : ℝ) / (c * y))) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hbase.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)).const_mul c
  refine hcomp.congr fun y ↦ ?_
  rw [Nat.primesLE_card_eq_primeCounting, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

/-! ### 5. Unified single-box ratio bound for `resSmoothTailSet` -/

private noncomputable def hatFinset {N : ℕ} {i : Fin N} (rHat : {j : Fin N // j ≠ i} → ℝ) :
    Finset ({j : Fin N // j ≠ i} → ℤ) :=
  Fintype.piFinset fun j ↦ symmIcc (rHat j)

private lemma card_hatFinset_pos {N : ℕ} {i : Fin N} (rHat : {j : Fin N // j ≠ i} → ℝ) :
    0 < (hatFinset rHat).card := by
  rw [hatFinset, Fintype.card_piFinset]
  exact Finset.prod_pos fun j _ ↦ card_symmIcc_pos (rHat j)

private lemma card_filter_boxFinset_spliceVec {N : ℕ} (i : Fin N)
    (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ) (P : (Fin N → ℤ) → Prop) [DecidablePred P] :
    ((boxFinset (spliceVec i rHat rn)).filter P).card =
      ∑ Q ∈ hatFinset rHat, ((symmIcc rn).filter fun u ↦ P (spliceCoord i Q u)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun C _ ↦ ⟨fun j ↦ C j.1, C i⟩) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hC_box, hPC⟩
    rw [boxFinset, Fintype.mem_piFinset] at hC_box
    have hsplice : spliceCoord i (fun j ↦ C j.1) (C i) = C := by
      ext j; by_cases hj : j = i <;> simp [spliceCoord, hj]
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨?_, hsplice.symm ▸ hPC⟩⟩
    · rw [hatFinset, Fintype.mem_piFinset]
      intro j
      simpa [j.2] using hC_box j.1
    · simpa using hC_box i
  · intro C₁ _ C₂ _ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hQ, hu⟩
    have hu' : C₁ i = C₂ i := eq_of_heq hu
    ext j
    by_cases hj : j = i
    · exact hj ▸ hu'
    · exact congr_fun hQ ⟨j, hj⟩
  · rintro ⟨Q, u⟩ hQu
    rcases Finset.mem_sigma.mp hQu with ⟨hQ_box, hu_filt⟩
    rcases Finset.mem_filter.mp hu_filt with ⟨hu_seg, hP⟩
    rw [hatFinset, Fintype.mem_piFinset] at hQ_box
    refine ⟨spliceCoord i Q u, Finset.mem_filter.mpr ⟨?_, hP⟩, ?_⟩
    · rw [boxFinset, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [spliceCoord] using hu_seg
      · simpa [spliceCoord, hj] using hQ_box ⟨j, hj⟩
    · refine Sigma.ext (funext fun j ↦ ?_) (heq_of_eq (by simp [spliceCoord]))
      simp [spliceCoord, j.2]

private lemma card_boxFinset_spliceVec {N : ℕ} (i : Fin N)
    (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ) :
    (boxFinset (spliceVec i rHat rn)).card = (hatFinset rHat).card * (symmIcc rn).card := by
  have h := card_filter_boxFinset_spliceVec i rHat rn (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.sum_const, smul_eq_mul]

private lemma affineBoxRatio_resSmoothTailSet_le {d k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * d + 2))
    (Z : ℝ) {rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ} (hrHat : ∀ j, 0 ≤ rHat j)
    {rn B : ℝ} (hrn1 : 1 ≤ rn) (hB0 : 0 ≤ B)
    (heval_bd : ∀ Q : {j : Fin (2 * d + 2) // j ≠ i} → ℤ, (∀ j, |(Q j : ℝ)| ≤ rHat j) →
      ∀ u : ℤ, |(u : ℝ)| ≤ rn →
        |(MvPolynomial.eval (spliceCoord i Q u) (genericResultant d) : ℝ)| ≤ B ^ k) :
    affineBoxRatio d (resSmoothTailSet d k i Z) (spliceVec i rHat rn) ≤
      (d : ℝ) * tailPrimePowSum k Z +
        (d : ℝ) * (((Nat.primesLE ⌊B⌋₊).card : ℝ) / rn) := by
  classical
  have hrn_pos : 0 < rn := lt_of_lt_of_le zero_lt_one hrn1
  have hsplice_nn : ∀ j : Fin (2 * d + 2), 0 ≤ spliceVec i rHat rn j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hrn_pos.le
    · simpa [hj] using hrHat ⟨j, hj⟩
  let Pset : Finset ℕ := (Nat.primesLE ⌊B⌋₊).filter fun p : ℕ ↦ Z < (p : ℝ)
  let M : ℝ := (d : ℝ) * tailPrimePowSum k Z +
    (d : ℝ) * (((Nat.primesLE ⌊B⌋₊).card : ℝ) / rn)
  have hfiber_le : ∀ Q ∈ hatFinset rHat,
      (((symmIcc rn).filter fun u ↦
        spliceCoord i Q u ∈ resSmoothTailSet d k i Z).card : ℝ) /
        ((symmIcc rn).card : ℝ) ≤ M := by
    intro Q hQ
    rw [hatFinset, Fintype.mem_piFinset] at hQ
    have hQ_abs : ∀ j, |(Q j : ℝ)| ≤ rHat j :=
      fun j ↦ (mem_symmIcc_iff (hrHat j) (Q j)).mp (hQ j)
    let hQ_poly : ℤ[X] := specPoly (genericResultant d) i Q
    have hdeg_Q : hQ_poly.natDegree ≤ d :=
      (natDegree_specPoly_le (genericResultant d) i Q).trans (degreeOf_genericResultant_le d i)
    let F_p (p : ℕ) : Finset ℤ := (symmIcc rn).filter fun u : ℤ ↦
      (p : ℤ) ^ k ∣ Polynomial.eval u hQ_poly ∧
        ¬ ((p : ℤ) ∣ Polynomial.eval u hQ_poly.derivative)
    have hsub_union :
        ((symmIcc rn).filter fun u ↦ spliceCoord i Q u ∈ resSmoothTailSet d k i Z) ⊆
          Pset.biUnion F_p := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_seg, hne, p, hp, hpZ, hpk, hndvd⟩
      have hu_abs : |(u : ℝ)| ≤ rn := (mem_symmIcc_iff hrn_pos.le u).mp hu_seg
      have hdvd_nat : p ^ k ∣ (MvPolynomial.eval (spliceCoord i Q u) (genericResultant d)).natAbs :=
        Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using hpk)
      have hpk_le : ((p ^ k : ℕ) : ℝ) ≤
          |(MvPolynomial.eval (spliceCoord i Q u) (genericResultant d) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_nat
      have hpow_le : (p : ℝ) ^ k ≤ B ^ k := by
        simpa only [Nat.cast_pow] using hpk_le.trans (heval_bd Q hQ_abs u hu_abs)
      have hp_le_B : (p : ℝ) ≤ B :=
        (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) hB0 (by omega : k ≠ 0)).mp hpow_le
      have hp_mem : p ∈ Pset :=
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hp_le_B, hp⟩, hpZ⟩
      refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr ⟨hu_seg, ?_, ?_⟩⟩
      · rwa [eval_specPoly]
      · rwa [derivative_specPoly, eval_specPoly]
    have hseg_pos : (0 : ℝ) < ((symmIcc rn).card : ℝ) := Nat.cast_pos.mpr (card_symmIcc_pos rn)
    have hcard_union :
        (((symmIcc rn).filter fun u ↦
          spliceCoord i Q u ∈ resSmoothTailSet d k i Z).card : ℝ) ≤
          ∑ p ∈ Pset, ((F_p p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    have hp_term : ∀ p ∈ Pset,
        ((F_p p).card : ℝ) / ((symmIcc rn).card : ℝ) ≤
          (d : ℝ) * (1 / (p : ℝ) ^ k + 1 / rn) := by
      intro p hp_mem
      have : Fact p.Prime := ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp_mem).1).2⟩
      have hhens := card_symmIcc_hensel_le (p := p) (by omega : 1 ≤ k) rn hdeg_Q
      refine hhens.trans ?_
      gcongr
      exact le_card_symmIcc rn
    calc (((symmIcc rn).filter fun u ↦
            spliceCoord i Q u ∈ resSmoothTailSet d k i Z).card : ℝ) /
            ((symmIcc rn).card : ℝ)
        ≤ (∑ p ∈ Pset, ((F_p p).card : ℝ)) / ((symmIcc rn).card : ℝ) :=
          div_le_div_of_nonneg_right hcard_union hseg_pos.le
      _ = ∑ p ∈ Pset, ((F_p p).card : ℝ) / ((symmIcc rn).card : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ p ∈ Pset, (d : ℝ) * (1 / (p : ℝ) ^ k + 1 / rn) :=
          Finset.sum_le_sum hp_term
      _ = (d : ℝ) * (∑ p ∈ Pset, 1 / (p : ℝ) ^ k) +
            (d : ℝ) * ((Pset.card : ℝ) / rn) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, mul_one_div]
      _ ≤ M := by
          dsimp [M]
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_primesLE_inv_pow_le hk ⌊B⌋₊ Z)
            (Nat.cast_nonneg d)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
          refine div_le_div_of_nonneg_right ?_ hrn_pos.le
          exact_mod_cast Finset.card_filter_le (Nat.primesLE ⌊B⌋₊) _
  rw [affineBoxRatio_def, intBoxCount_eq_card_filter _ hsplice_nn,
    boxCount_eq_card_boxFinset hsplice_nn, card_filter_boxFinset_spliceVec,
    card_boxFinset_spliceVec]
  push_cast
  have hhat_pos : (0 : ℝ) < ((hatFinset rHat).card : ℝ) :=
    Nat.cast_pos.mpr (card_hatFinset_pos rHat)
  calc (∑ Q ∈ hatFinset rHat,
          (((symmIcc rn).filter fun u ↦
            spliceCoord i Q u ∈ resSmoothTailSet d k i Z).card : ℝ)) /
          (((hatFinset rHat).card : ℝ) * ((symmIcc rn).card : ℝ))
      = (∑ Q ∈ hatFinset rHat,
          (((symmIcc rn).filter fun u ↦
            spliceCoord i Q u ∈ resSmoothTailSet d k i Z).card : ℝ) /
            ((symmIcc rn).card : ℝ)) / ((hatFinset rHat).card : ℝ) := by
        rw [← Finset.sum_div, div_div, mul_comm ((hatFinset rHat).card : ℝ)]
    _ ≤ (∑ _Q ∈ hatFinset rHat, M) / ((hatFinset rHat).card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hfiber_le) hhat_pos.le
    _ = M := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hhat_pos.ne']

/-! ### 6. Polynomial height bounds and main tail-sieve theorems (Propositions 4.14 and 4.15) -/

private noncomputable def coeffSum {N : ℕ} (P : MvPolynomial (Fin N) ℤ) : ℝ :=
  1 + ∑ s ∈ P.support, ((P.coeff s).natAbs : ℝ)

private lemma one_le_coeffSum {N : ℕ} (P : MvPolynomial (Fin N) ℤ) : 1 ≤ coeffSum P := by
  unfold coeffSum
  have : (0 : ℝ) ≤ ∑ s ∈ P.support, ((P.coeff s).natAbs : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

private lemma abs_eval_genericResultant_ball_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx1 : 1 ≤ x)
    {C : Fin (2 * d + 2) → ℤ} (hC : ∀ j, |(C j : ℝ)| ≤ x) :
    |(MvPolynomial.eval C (genericResultant d) : ℝ)| ≤
      (coeffSum (genericResultant d) * x) ^ (2 * d) := by
  let P := genericResultant d
  have h1 : 1 ≤ coeffSum P := one_le_coeffSum P
  rw [MvPolynomial.eval_eq']
  push_cast
  calc |∑ s ∈ P.support, (P.coeff s : ℝ) * ∏ j : Fin (2 * d + 2), (C j : ℝ) ^ s j|
      ≤ ∑ s ∈ P.support, |(P.coeff s : ℝ) * ∏ j : Fin (2 * d + 2), (C j : ℝ) ^ s j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.support, ((P.coeff s).natAbs : ℝ) * x ^ (2 * d) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [abs_mul, Finset.abs_prod, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        simp only [abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ∏ j : Fin (2 * d + 2), |(C j : ℝ)| ^ s j
            ≤ ∏ j : Fin (2 * d + 2), x ^ s j := by gcongr with j; exact hC j
          _ = x ^ (∑ j : Fin (2 * d + 2), s j) := Finset.prod_pow_eq_pow_sum Finset.univ s x
          _ ≤ x ^ (2 * d) := by
              refine pow_le_pow_right₀ hx1 ?_
              have hle : (s.sum fun _ e ↦ e) ≤ P.totalDegree :=
                Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ.sum fun _ e ↦ e) hs
              have hle' : (∑ j : Fin (2 * d + 2), s j) ≤ P.totalDegree := by
                simpa [Finsupp.sum_fintype] using hle
              exact hle'.trans (totalDegree_genericResultant d).le
    _ ≤ coeffSum P * x ^ (2 * d) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold coeffSum
        linarith
    _ ≤ coeffSum P ^ (2 * d) * x ^ (2 * d) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by omega)) (by positivity)
    _ = (coeffSum P * x) ^ (2 * d) := (mul_pow _ _ _).symm

private noncomputable def hatBound (d : ℕ) {i : Fin (2 * d + 2)}
    (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) : ℝ :=
  coeffSum (genericResultant d) * (1 + ∑ j : {j : Fin (2 * d + 2) // j ≠ i}, |rHat j|) ^ (2 * d)

private lemma one_le_hatBound (d : ℕ) {i : Fin (2 * d + 2)}
    (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
    1 ≤ hatBound d rHat := by
  unfold hatBound
  have hM : 1 ≤ 1 + ∑ j : {j : Fin (2 * d + 2) // j ≠ i}, |rHat j| := by
    have : (0 : ℝ) ≤ ∑ j : {j : Fin (2 * d + 2) // j ≠ i}, |rHat j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_coeffSum _) (one_le_pow₀ hM)

private lemma abs_eval_genericResultant_splice_le {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2))
    {rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ} {rn : ℝ} (hrn1 : 1 ≤ rn)
    {Q : {j : Fin (2 * d + 2) // j ≠ i} → ℤ} (hQ : ∀ j, |(Q j : ℝ)| ≤ rHat j)
    {u : ℤ} (hu : |(u : ℝ)| ≤ rn) :
    |(MvPolynomial.eval (spliceCoord i Q u) (genericResultant d) : ℝ)| ≤
      (hatBound d rHat * rn) ^ d := by
  let P := genericResultant d
  let Mhat : ℝ := 1 + ∑ j : {j : Fin (2 * d + 2) // j ≠ i}, |rHat j|
  have hM1 : 1 ≤ Mhat := by
    have : (0 : ℝ) ≤ ∑ j : {j : Fin (2 * d + 2) // j ≠ i}, |rHat j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let C := spliceCoord i Q u
  rw [MvPolynomial.eval_eq']
  push_cast
  calc |∑ s ∈ P.support, (P.coeff s : ℝ) * ∏ j : Fin (2 * d + 2), (C j : ℝ) ^ s j|
      ≤ ∑ s ∈ P.support, |(P.coeff s : ℝ) * ∏ j : Fin (2 * d + 2), (C j : ℝ) ^ s j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.support, ((P.coeff s).natAbs : ℝ) * (Mhat ^ (2 * d) * rn ^ d) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [abs_mul, Finset.abs_prod, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        simp only [abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
        have hi_le : |(C i : ℝ)| ^ s i ≤ rn ^ d := by
          have hsi : s i ≤ d := by
            refine le_trans ?_ (degreeOf_genericResultant_le d i)
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ i) hs
          have hCi : |(C i : ℝ)| ≤ rn := by simpa [C, spliceCoord] using hu
          exact (pow_le_pow_left₀ (abs_nonneg _) hCi (s i)).trans (pow_le_pow_right₀ hrn1 hsi)
        have herase_le :
            (∏ j ∈ Finset.univ.erase i, |(C j : ℝ)| ^ s j) ≤ Mhat ^ (2 * d) := by
          have hcoord : ∀ j ∈ Finset.univ.erase i, |(C j : ℝ)| ≤ Mhat := by
            intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            have hQj : |(C j : ℝ)| ≤ |rHat ⟨j, hji⟩| := by
              simpa [C, spliceCoord, hji] using (hQ ⟨j, hji⟩).trans (le_abs_self _)
            have hle_sum : |rHat ⟨j, hji⟩| ≤ ∑ k : {k : Fin (2 * d + 2) // k ≠ i}, |rHat k| :=
              Finset.single_le_sum (f := fun k ↦ |rHat k|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ (⟨j, hji⟩ : {k : Fin (2 * d + 2) // k ≠ i}))
            dsimp [Mhat]
            linarith
          calc ∏ j ∈ Finset.univ.erase i, |(C j : ℝ)| ^ s j
              ≤ ∏ j ∈ Finset.univ.erase i, Mhat ^ s j := by
                gcongr with j hj
                exact hcoord j hj
            _ = Mhat ^ (∑ j ∈ Finset.univ.erase i, s j) :=
                Finset.prod_pow_eq_pow_sum _ s Mhat
            _ ≤ Mhat ^ (2 * d) := by
                refine pow_le_pow_right₀ hM1 ?_
                have hsub_sum : (∑ j ∈ Finset.univ.erase i, s j) ≤ ∑ j : Fin (2 * d + 2), s j :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                have hle : (s.sum fun _ e ↦ e) ≤ P.totalDegree :=
                  Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ.sum fun _ e ↦ e) hs
                have htot : (∑ j : Fin (2 * d + 2), s j) ≤ P.totalDegree := by
                  simpa [Finsupp.sum_fintype] using hle
                exact (hsub_sum.trans htot).trans (totalDegree_genericResultant d).le
        exact mul_le_mul herase_le hi_le (by positivity) (by positivity)
    _ ≤ hatBound d rHat * rn ^ d := by
        rw [← Finset.sum_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold hatBound
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold coeffSum
        linarith
    _ ≤ (hatBound d rHat) ^ d * rn ^ d :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_hatBound d rHat) (by omega))
          (by positivity)
    _ = (hatBound d rHat * rn) ^ d := (mul_pow _ _ _).symm

/-- Tail-sieve vanishing for affine height density (core analytical bound of Proposition 4.14,
`v5_Submitted.tex:912-944`): for `d ≥ 2`, the upper affine
height density of `divResTailSet d (2 * d) Z` tends to `0` as `Z → ∞`. -/
theorem tendsto_upperAffineHeightDensity_divResTailSet {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun Z : ℝ ↦ upperAffineHeightDensity d (divResTailSet d (2 * d) Z))
      Filter.atTop (𝓝 0) := by
  let i₀ : Fin (2 * d + 2) := 0
  have hd1 : 1 ≤ d := by omega
  have hS_lim : Tendsto (fun Z : ℝ ↦ upperAffineHeightDensity d (resPderivTailSet d i₀ Z))
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun Z ↦ upperAffineHeightDensity_nonneg d _)
      (fun Z ↦ (affineBoxDensity_le_affineHeightDensity_bounds d _).2.2)
      (tendsto_upperAffineBoxDensity_resPderivTailSet hd1 i₀)
  have hB_lim : Tendsto
      (fun Z : ℝ ↦ upperAffineHeightDensity d (resSmoothTailSet d (2 * d) i₀ Z))
      Filter.atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun Z : ℝ ↦ (d : ℝ) * tailPrimePowSum (2 * d) Z)
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_tailPrimePowSum (by omega : 2 ≤ 2 * d)).const_mul (d : ℝ)
    refine squeeze_zero (fun Z ↦ upperAffineHeightDensity_nonneg d _) (fun Z ↦ ?_) hpow_lim
    rw [(affineHeightDensity_eq_diag_affineBoxRatio d _).2]
    let γ := coeffSum (genericResultant d)
    have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (one_le_coeffSum _)
    have hrhs_lim : Tendsto
        (fun x : ℝ ↦ (d : ℝ) * tailPrimePowSum (2 * d) Z +
          (d : ℝ) * (((Nat.primesLE ⌊γ * x⌋₊).card : ℝ) / x))
        Filter.atTop (𝓝 ((d : ℝ) * tailPrimePowSum (2 * d) Z)) := by
      simpa only [add_zero, mul_zero] using
        tendsto_const_nhds.add ((tendsto_card_primesLE_div_atTop hγ_pos).const_mul (d : ℝ))
    refine limsup_le_of_eventually_le_tendsto
      (Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d _ (fun _ ↦ x)) ?_ hrhs_lim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hconst_eq : (fun _ : Fin (2 * d + 2) ↦ x) = spliceVec i₀ (fun _ ↦ x) x := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    rw [hconst_eq]
    refine affineBoxRatio_resSmoothTailSet_le (by omega : 2 ≤ 2 * d) i₀ Z
      (fun _ ↦ zero_le_one.trans hx1) hx1 (by positivity) fun Q hQ u hu ↦ ?_
    refine abs_eval_genericResultant_ball_le hd1 hx1 fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simpa [spliceCoord] using hu
    · simpa [spliceCoord, hj] using hQ ⟨j, hj⟩
  refine squeeze_zero (fun Z ↦ upperAffineHeightDensity_nonneg d _) (fun Z ↦ ?_)
    (by simpa only [add_zero] using hS_lim.add hB_lim)
  have h1 := upperAffineHeightDensity_subset_union_le d
    (divResTailSet_subset_partition (by omega : 1 ≤ 2 * d) i₀ Z)
  have h2 := upperAffineHeightDensity_subset_union_le d (Set.Subset.refl _)
    (A := resPderivTailSet d i₀ Z) (B := resZeroSet d)
  rw [upperAffineHeightDensity_resZeroSet d, add_zero] at h2
  linarith

/-- Tail-sieve vanishing for affine weak box density (core analytical bound of Proposition 4.15,
`v5_Submitted.tex:953-1006`): for `d ≥ 2` and every coordinate
`i : Fin (2 * d + 2)`, the `i`-th upper affine weak box density of `divResTailSet d d Z` tends to
`0` as `Z → ∞`. -/
theorem tendsto_upperAffineWeakBoxDensity_divResTailSet {d : ℕ} (hd : 2 ≤ d)
    (i : Fin (2 * d + 2)) :
    Filter.Tendsto
      (fun Z : ℝ ↦ upperAffineWeakBoxDensity d i (divResTailSet d d Z))
      Filter.atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hS_lim : Tendsto (fun Z : ℝ ↦ upperAffineWeakBoxDensity d i (resPderivTailSet d i Z))
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun Z ↦ upperAffineWeakBoxDensity_nonneg d i _)
      (fun Z ↦ (affineBoxDensity_le_affineWeakBoxDensity_bounds d i _).2.2)
      (tendsto_upperAffineBoxDensity_resPderivTailSet hd1 i)
  have hB_lim : Tendsto
      (fun Z : ℝ ↦ upperAffineWeakBoxDensity d i (resSmoothTailSet d d i Z))
      Filter.atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun Z : ℝ ↦ (d : ℝ) * tailPrimePowSum d Z)
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_tailPrimePowSum hd).const_mul (d : ℝ)
    refine squeeze_zero (fun Z ↦ upperAffineWeakBoxDensity_nonneg d i _) (fun Z ↦ ?_) hpow_lim
    rw [upperAffineWeakBoxDensity_def]
    refine limsup_le_of_eventually_le_tendsto
      (Eventually.of_forall (inner_weakBox_limsup_mem_Icc d i _)) ?_ tendsto_const_nhds
    rw [eventually_hatBoxFilter_iff (by omega) i]
    refine ⟨0, fun rHat hrHat ↦ ?_⟩
    let c := hatBound d rHat
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (one_le_hatBound d rHat)
    have hrhs_lim : Tendsto
        (fun rn : ℝ ↦ (d : ℝ) * tailPrimePowSum d Z +
          (d : ℝ) * (((Nat.primesLE ⌊c * rn⌋₊).card : ℝ) / rn))
        Filter.atTop (𝓝 ((d : ℝ) * tailPrimePowSum d Z)) := by
      simpa only [add_zero, mul_zero] using
        tendsto_const_nhds.add ((tendsto_card_primesLE_div_atTop hc_pos).const_mul (d : ℝ))
    refine limsup_le_of_eventually_le_tendsto
      (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d _ (spliceVec i rHat rn)) ?_ hrhs_lim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rn hrn1
    exact affineBoxRatio_resSmoothTailSet_le hd i Z hrHat hrn1 (by positivity)
      fun Q hQ u hu ↦ abs_eval_genericResultant_splice_le hd1 i hrn1 hQ hu
  refine squeeze_zero (fun Z ↦ upperAffineWeakBoxDensity_nonneg d i _) (fun Z ↦ ?_)
    (by simpa only [add_zero] using hS_lim.add hB_lim)
  have h1 := upperAffineWeakBoxDensity_subset_union_le d i
    (divResTailSet_subset_partition hd1 i Z)
  have h2 := upperAffineWeakBoxDensity_subset_union_le d i (Set.Subset.refl _)
    (A := resPderivTailSet d i Z) (B := resZeroSet d)
  rw [upperAffineWeakBoxDensity_resZeroSet d i, add_zero] at h2
  linarith

end Papers.arxiv_2408_15648
