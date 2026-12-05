module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.AngelescoDeterminant

import TauCeti.Topology.Circle.Arc

/-!
# Ordered Simplex Regions and Chord-Modulus Integrals for Angelesco Systems

Under standard Lean axioms, this module defines the permuted simplex integration domains
`angelescoSimplexRegion` associated with counterclockwise-ordered closed circle arcs, proves the
pointwise and integral reductions of the centered Vandermonde product to `i^{l_n}` times the
non-negative chord-modulus integrand `angelescoChordIntegrand`, and establishes product-measure
integrability of both the centered Vandermonde product and `angelescoChordIntegrand`.

## Main declarations

* Ordered simplex regions: `angelescoSimplexRegion`, `measurableSet_angelescoSimplexRegion`,
  `strictMono_perm_eq`, `pairwiseDisjoint_angelescoSimplexRegion`.
* Half-angle and simplex Vandermonde evaluation: `det_halfAngle_vandermonde_eq_norm`,
  `branchArg_mem_Icc_of_mem_circleExp_Icc_ne`, `branchArgIoc_mem_Icc_of_mem_circleExp_Icc`,
  `branchArg_mem_Icc_of_not_last`, `vandermonde_prod_eq_on_simplex`,
  `setIntegral_angelescoSimplexRegion_eq`.
* Product-measure integrability: `integrable_centeredVandermonde_prod`,
  `integrable_angelescoChordIntegrand`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section `\label{ss:Angelesco}`,
lines 915–938):
* Ordered simplex regions `\Gamma_{j, \sigma_j}` (lines 922–925): `angelescoSimplexRegion`,
  `measurableSet_angelescoSimplexRegion`, `pairwiseDisjoint_angelescoSimplexRegion`.
* `\label{eq:int}` and `\label{eq:ln}`: `vandermonde_prod_eq_on_simplex`,
  `setIntegral_angelescoSimplexRegion_eq`, `integrable_angelescoChordIntegrand`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Ordered Simplex Regions and Disjointness -/

/-- Ordered simplex region `∏_{j=1}^r Γ_{j, σ_j}` consisting of tuples `z` whose block `j`
points lie in `Γ j` (excluding `Circle.exp t₀` in the last block `j = r - 1`) and have strictly
increasing `[t₀, t₀ + 2π)` branch arguments after permutation `σ j`. -/
def angelescoSimplexRegion (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ} (Γ : Fin r → Set Circle)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) : Set (∀ j : Fin r, Fin (n j) → Circle) :=
  {z | (∀ (j : Fin r) (s : Fin (n j)), z j s ∈ Γ j ∧
      ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)) ∧
    ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ branchArg t₀ (z j (σ j s) : ℂ))}

theorem angelescoSimplexRegion_def (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ} (Γ : Fin r → Set Circle)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    angelescoSimplexRegion t₀ Γ σ =
      {z | (∀ (j : Fin r) (s : Fin (n j)), z j s ∈ Γ j ∧
          ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)) ∧
        ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ branchArg t₀ (z j (σ j s) : ℂ))} :=
  rfl

/-- Borel measurability of `angelescoSimplexRegion t₀ Γ σ` whenever each `Γ j` is measurable. -/
theorem measurableSet_angelescoSimplexRegion (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ}
    {Γ : Fin r → Set Circle} (hΓ : ∀ j : Fin r, MeasurableSet (Γ j))
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    MeasurableSet (angelescoSimplexRegion t₀ Γ σ) := by
  have h1 : MeasurableSet {z : ∀ j : Fin r, Fin (n j) → Circle |
      ∀ (j : Fin r) (s : Fin (n j)),
        z j s ∈ Γ j ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)} := by
    have hset : {z : ∀ j : Fin r, Fin (n j) → Circle |
        ∀ (j : Fin r) (s : Fin (n j)),
          z j s ∈ Γ j ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)} =
        ⋂ (j : Fin r), ⋂ (s : Fin (n j)),
          {z : ∀ l : Fin r, Fin (n l) → Circle |
            z j s ∈ Γ j ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)} := by
      ext z; simp
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun s ↦ ?_
    have hcomp : Measurable (fun z : ∀ l : Fin r, Fin (n l) → Circle ↦ z j s) :=
      (measurable_pi_apply (a := s)).comp (measurable_pi_apply (a := j))
    have h_eq : {z : ∀ l : Fin r, Fin (n l) → Circle |
          z j s ∈ Γ j ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀)} =
        ((fun z : ∀ l : Fin r, Fin (n l) → Circle ↦ z j s) ⁻¹' Γ j) ∩
        {z : ∀ l : Fin r, Fin (n l) → Circle | (j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀} := rfl
    rw [h_eq]
    refine ((hΓ j).preimage hcomp).inter ?_
    by_cases hj : (j : ℕ) + 1 = r
    · simp only [hj, true_implies]
      exact (MeasurableSet.singleton (Circle.exp t₀)).compl.preimage hcomp
    · simp [hj]
  have h2 : MeasurableSet {z : ∀ j : Fin r, Fin (n j) → Circle |
      ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ branchArg t₀ (z j (σ j s) : ℂ))} := by
    have hset : {z : ∀ j : Fin r, Fin (n j) → Circle |
        ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ branchArg t₀ (z j (σ j s) : ℂ))} =
        ⋂ (j : Fin r) (a : Fin (n j)) (b : Fin (n j)),
          {z | a < b → branchArg t₀ (z j (σ j a) : ℂ) < branchArg t₀ (z j (σ j b) : ℂ)} := by
      ext z; simp [StrictMono]
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ ?_
    by_cases hab : a < b
    · have hm : Measurable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
          branchArg t₀ (z j (σ j a) : ℂ) - branchArg t₀ (z j (σ j b) : ℂ)) :=
        ((measurable_branchArg t₀).comp (Circle.measurable_coe.comp
          ((measurable_pi_apply (σ j a)).comp (measurable_pi_apply j)))).sub
        ((measurable_branchArg t₀).comp (Circle.measurable_coe.comp
          ((measurable_pi_apply (σ j b)).comp (measurable_pi_apply j))))
      have hpre : {z : ∀ j : Fin r, Fin (n j) → Circle |
          a < b → branchArg t₀ (z j (σ j a) : ℂ) < branchArg t₀ (z j (σ j b) : ℂ)} =
          (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
            branchArg t₀ (z j (σ j a) : ℂ) - branchArg t₀ (z j (σ j b) : ℂ)) ⁻¹' Set.Iio 0 := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, sub_neg]
        exact ⟨fun h ↦ h hab, fun h _ ↦ h⟩
      rw [hpre]
      exact measurableSet_Iio.preimage hm
    · have hpre : {z : ∀ j : Fin r, Fin (n j) → Circle |
          a < b → branchArg t₀ (z j (σ j a) : ℂ) < branchArg t₀ (z j (σ j b) : ℂ)} = Set.univ := by
        ext z; simp [hab]
      rw [hpre]
      exact MeasurableSet.univ
  exact h1.inter h2

/-- At most one permutation `p : Equiv.Perm (Fin m)` makes `f ∘ p` strictly monotone. -/
theorem strictMono_perm_eq {m : ℕ} {f : Fin m → ℝ} {p q : Equiv.Perm (Fin m)}
    (hp : StrictMono (f ∘ p)) (hq : StrictMono (f ∘ q)) : p = q := by
  have hmem : ∀ (u : Equiv.Perm (Fin m)) (hu : StrictMono (f ∘ u)) (i : Fin m),
      Finset.univ.filter (fun s : Fin m ↦ f s < f (u i)) = Finset.image u (Finset.Iio i) := by
    intro u hu i
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
    constructor
    · intro hs
      refine ⟨u.symm s, ?_, u.apply_symm_apply s⟩
      by_contra hle
      have hle' : f (u i) ≤ f (u (u.symm s)) := hu.monotone (not_lt.1 hle)
      rw [u.apply_symm_apply] at hle'
      linarith
    · rintro ⟨a, ha, rfl⟩
      exact hu ha
  have hcard : ∀ (u : Equiv.Perm (Fin m)) (hu : StrictMono (f ∘ u)) (i : Fin m),
      (Finset.univ.filter (fun s : Fin m ↦ f s < f (u i))).card = i.1 := by
    intro u hu i
    rw [hmem u hu i, Finset.card_image_of_injective _ u.injective]
    simp
  have hval : ∀ i : Fin m, f (p i) = f (q i) := by
    intro i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.univ.filter (fun s : Fin m ↦ f s < f (p i)) ⊂
          Finset.univ.filter (fun s : Fin m ↦ f s < f (q i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
          · simp
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs.trans hlt
      have hlt_card := Finset.card_lt_card hsub
      rw [hcard p hp i, hcard q hq i] at hlt_card
      exact lt_irrefl _ hlt_card
    · have hsub : Finset.univ.filter (fun s : Fin m ↦ f s < f (q i)) ⊂
          Finset.univ.filter (fun s : Fin m ↦ f s < f (p i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨q i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hgt
          · simp
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs.trans hgt
      have hlt_card := Finset.card_lt_card hsub
      rw [hcard p hp i, hcard q hq i] at hlt_card
      exact lt_irrefl _ hlt_card
  have hinj_f : Function.Injective f := by
    intro x y hxy
    have hx : p.symm x = p.symm y := by
      apply hp.injective
      change f (p (p.symm x)) = f (p (p.symm y))
      simp [hxy]
    exact p.symm.injective hx
  ext i
  exact congrArg Fin.val (hinj_f (hval i))

/-- Distinct block-permutation tuples `σ₁ ≠ σ₂` determine disjoint simplex regions. -/
theorem pairwiseDisjoint_angelescoSimplexRegion (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ}
    (Γ : Fin r → Set Circle) :
    Pairwise (fun σ₁ σ₂ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) ↦
      Disjoint (angelescoSimplexRegion t₀ Γ σ₁) (angelescoSimplexRegion t₀ Γ σ₂)) := by
  intro σ₁ σ₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  funext j
  exact strictMono_perm_eq (f := fun s : Fin (n j) ↦ branchArg t₀ (z j s : ℂ))
    (hz₁.2 j) (hz₂.2 j)

/-! ### Section 2: Half-Angle and Simplex Vandermonde Evaluation -/

/-- Half-angle Vandermonde modulus evaluation for arbitrary monotone angle tuples `θ` of span at
most `2π` (covering both injective and colliding unit-circle nodes). -/
theorem det_halfAngle_vandermonde_eq_norm {N : ℕ} (θ : Fin N → ℝ)
    (hmono : Monotone θ) (hspan : ∀ j k : Fin N, j < k → θ k - θ j ≤ 2 * π) :
    (Matrix.of fun j k : Fin N ↦
        (Complex.exp (Complex.I * (θ j : ℂ) / 2)) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ))).det =
      Complex.I ^ (N * (N - 1) / 2) *
        (‖vandermondeDiffProd (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))‖ : ℂ) := by
  let w : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (θ j : ℂ) / 2)
  let z : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
  have hw_sq (j : Fin N) : w j ^ 2 = z j := by
    dsimp only [w, z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hw_ne (j : Fin N) : w j ≠ 0 := Complex.exp_ne_zero _
  by_cases hinj : Function.Injective z
  · classical
    let s : ℂ → ℂ := fun c ↦ if h : ∃ j : Fin N, z j = c then w h.choose else 0
    have hs (j : Fin N) : s (z j) = w j := by
      have hex : ∃ i : Fin N, z i = z j := ⟨j, rfl⟩
      dsimp only [s]
      by_cases h : ∃ i : Fin N, z i = z j
      · simp only [h, ↓reduceDIte]
        exact congrArg w (hinj h.choose_spec)
      · exact (h hex).elim
    have hmat : (Matrix.of fun j k : Fin N ↦ (w j) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ))) =
        centeredVandermondeMatrix s N z := by
      ext j k; simp [centeredVandermondeMatrix_apply, hs]
    rw [hmat, ← centeredVandermonde_def,
      centeredVandermonde_eq_norm_sub_prod s N z θ (fun _ ↦ rfl) hs hmono hspan]
    congr 1
    rw [vandermondeDiffProd_def, norm_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_prod, Complex.ofReal_prod]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨j₁, j₂, hzj, hj_ne⟩ := hinj
    have hvan0 : vandermondeDiffProd z = 0 := by
      rw [vandermondeDiffProd_eq_det_vandermonde]
      exact Matrix.det_zero_of_row_eq hj_ne (funext fun k ↦ by simp [Matrix.vandermonde_apply, hzj])
    rw [hvan0, norm_zero, Complex.ofReal_zero, mul_zero]
    let M : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun j k : Fin N ↦ (w j) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ))
    change M.det = 0
    have hratio_sq : (w j₁ / w j₂) ^ 2 = 1 := by
      rw [div_pow, hw_sq, hw_sq, hzj, div_self (by dsimp [z]; exact Complex.exp_ne_zero _)]
    have hq_sq : ((w j₁ / w j₂) ^ (-((N : ℤ) - 1))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hratio_sq, one_zpow]
    set q : ℂ := (w j₁ / w j₂) ^ (-((N : ℤ) - 1))
    have hrow (k : Fin N) : M j₁ k = q * M j₂ k := by
      dsimp only [M]
      rw [Matrix.of_apply, Matrix.of_apply]
      have hk1 : w j₁ ^ (-((N : ℤ) - 1) + 2 * (k : ℤ)) =
          w j₁ ^ (-((N : ℤ) - 1)) * (z j₁) ^ (k : ℕ) := by
        rw [zpow_add₀ (hw_ne j₁), show (2 * (k : ℤ)) = ((2 * (k : ℕ) : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, pow_mul, hw_sq]
      have hk2 : w j₂ ^ (-((N : ℤ) - 1) + 2 * (k : ℤ)) =
          w j₂ ^ (-((N : ℤ) - 1)) * (z j₂) ^ (k : ℕ) := by
        rw [zpow_add₀ (hw_ne j₂), show (2 * (k : ℤ)) = ((2 * (k : ℕ) : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, pow_mul, hw_sq]
      rw [hk1, hk2, hzj, ← mul_assoc]
      congr 1
      dsimp only [q]
      rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ (hw_ne j₂))]
    rcases sq_eq_one_iff.1 hq_sq with hq1 | hq_neg1
    · exact Matrix.det_zero_of_row_eq hj_ne (funext fun k ↦ by rw [hrow k, hq1, one_mul])
    · have hupd := Matrix.det_updateRow_smul M j₁ (-1 : ℂ) (M j₁)
      have hupd_eq : M.updateRow j₁ ((-1 : ℂ) • M j₁) =
          M.updateRow j₁ (fun k ↦ (-1 : ℂ) * M j₁ k) := by
        ext i k
        by_cases hi : i = j₁
        · subst hi; simp [Matrix.updateRow_self]
        · simp [Matrix.updateRow_ne hi]
      have hzero_upd : (M.updateRow j₁ ((-1 : ℂ) • M j₁)).det = 0 := by
        rw [hupd_eq]
        refine Matrix.det_zero_of_row_eq hj_ne (funext fun k ↦ ?_)
        rw [Matrix.updateRow_self, Matrix.updateRow_ne (fun h ↦ hj_ne h.symm), hrow k, hq_neg1]
        ring
      rw [hzero_upd, Matrix.updateRow_eq_self] at hupd
      have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.1 hupd.symm).resolve_left hneg1

private lemma angelescoPhase_integrand_eq_of_ordered_angles {t₀ : ℝ} {r : ℕ} {n : Fin r → ℕ}
    (s : Fin r → ℂ → ℂ) (z : ∀ j : Fin r, Fin (n j) → Circle)
    (θ : ∀ j : Fin r, Fin (n j) → ℝ)
    (hz : ∀ j a, (z j a : ℂ) = Complex.exp (Complex.I * (θ j a : ℂ)))
    (hs : ∀ j a, s j (z j a : ℂ) = Complex.exp (Complex.I * (θ j a : ℂ) / 2))
    (hbounds : ∀ j a, t₀ ≤ θ j a ∧ θ j a ≤ t₀ + 2 * π)
    (hmono_block : ∀ j, Monotone (θ j))
    (hcross : ∀ {j k : Fin r}, j < k → ∀ a b, θ j a ≤ θ k b) :
    (multiBlockMatrix fun l ↦
        Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))).det *
      (∏ l : Fin r,
        centeredVandermonde (s l) (n l) (fun a ↦ (z l a : ℂ))) =
    Complex.I ^ angelescoPhaseExp n * (angelescoChordIntegrand z : ℂ) := by
  let Θ : Fin (∑ l : Fin r, n l) → ℝ :=
    fun p ↦ θ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
  have hΘ_mono : Monotone Θ := by
    intro p₁ p₂ hp
    rcases lt_or_eq_of_le hp with hlt | rfl
    · have hlt' := (finSigmaFinEquiv_lt_iff (finSigmaFinEquiv.symm p₁)
        (finSigmaFinEquiv.symm p₂)).1 (by simpa using hlt)
      rcases hlt' with hbl | ⟨hbl, hidx⟩
      · exact hcross hbl _ _
      · dsimp only [Θ]
        have h1 : (finSigmaFinEquiv.symm p₁).1 = (finSigmaFinEquiv.symm p₂).1 := hbl
        have hidx_le : (finSigmaFinEquiv.symm p₁).2.1 ≤ (finSigmaFinEquiv.symm p₂).2.1 := hidx.le
        have hle_cast :
            θ (finSigmaFinEquiv.symm p₂).1
              (Fin.cast (congrArg n h1) (finSigmaFinEquiv.symm p₁).2) ≤
            θ (finSigmaFinEquiv.symm p₂).1 (finSigmaFinEquiv.symm p₂).2 :=
          hmono_block (finSigmaFinEquiv.symm p₂).1 (Fin.le_def.2 hidx_le)
        have heq_cast :
            θ (finSigmaFinEquiv.symm p₁).1 (finSigmaFinEquiv.symm p₁).2 =
            θ (finSigmaFinEquiv.symm p₂).1
              (Fin.cast (congrArg n h1) (finSigmaFinEquiv.symm p₁).2) := by
          have hsnd : HEq (finSigmaFinEquiv.symm p₁).2
              (Fin.cast (congrArg n h1) (finSigmaFinEquiv.symm p₁).2) :=
            (Fin.heq_ext_iff (by rw [h1])).2 rfl
          have hfn : ∀ {j₁ j₂ : Fin r} (hj : j₁ = j₂) (a₁ : Fin (n j₁)) (a₂ : Fin (n j₂)),
              HEq a₁ a₂ → θ j₁ a₁ = θ j₂ a₂ := by
            rintro j₁ _ rfl a₁ _ rfl; rfl
          exact hfn h1 _ _ hsnd
        exact heq_cast ▸ hle_cast
    · exact le_rfl
  have hΘ_span : ∀ p₁ p₂ : Fin (∑ l : Fin r, n l), p₁ < p₂ → Θ p₂ - Θ p₁ ≤ 2 * π := by
    intro p₁ p₂ _
    have h1 := hbounds (finSigmaFinEquiv.symm p₁).1 (finSigmaFinEquiv.symm p₁).2
    have h2 := hbounds (finSigmaFinEquiv.symm p₂).1 (finSigmaFinEquiv.symm p₂).2
    linarith [h1.1, h2.2]
  have hbig :
      (multiBlockMatrix fun l ↦
          Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))) =
        Matrix.of fun p k : Fin (∑ l : Fin r, n l) ↦
          (Complex.exp (Complex.I * (Θ p : ℂ) / 2)) ^
            (-(((∑ l : Fin r, n l : ℕ) : ℤ) - 1) + 2 * (k : ℤ)) := by
    ext p k
    rw [multiBlockMatrix_apply, Matrix.of_apply, Matrix.of_apply, hs]
    rfl
  have hsmall (l : Fin r) :
      centeredVandermonde (s l) (n l) (fun a ↦ (z l a : ℂ)) =
        (Matrix.of fun a k : Fin (n l) ↦
          (Complex.exp (Complex.I * (θ l a : ℂ) / 2)) ^ (-((n l : ℤ) - 1) + 2 * (k : ℤ))).det := by
    rw [centeredVandermonde_def]
    congr 1; ext a k
    rw [centeredVandermondeMatrix_apply, Matrix.of_apply, hs]
  have hbig_det := det_halfAngle_vandermonde_eq_norm Θ hΘ_mono hΘ_span
  have hsmall_det (l : Fin r) := det_halfAngle_vandermonde_eq_norm (θ l) (hmono_block l)
    (fun a b _ ↦ by linarith [(hbounds l a).1, (hbounds l b).2])
  rw [hbig]
  change (Matrix.of fun j k : Fin (∑ l : Fin r, n l) ↦
      (Complex.exp (Complex.I * (Θ j : ℂ) / 2)) ^
        (-(((∑ l : Fin r, n l : ℕ) : ℤ) - 1) + 2 * (k : ℤ))).det *
    (∏ l : Fin r, centeredVandermonde (s l) (n l) (fun a ↦ (z l a : ℂ))) = _
  rw [hbig_det]
  simp_rw [hsmall, hsmall_det]
  have hZ : (fun p : Fin (∑ l : Fin r, n l) ↦ Complex.exp (Complex.I * (Θ p : ℂ))) =
      fun p ↦ (z (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 : ℂ) := by
    ext p; exact (hz _ _).symm
  have hZl (l : Fin r) : (fun a : Fin (n l) ↦ Complex.exp (Complex.I * (θ l a : ℂ))) =
      fun a ↦ (z l a : ℂ) := by
    ext a; exact (hz _ _).symm
  rw [hZ, vandermondeDiffProd_blockStack (fun j a ↦ (z j a : ℂ)), norm_mul, Complex.ofReal_mul]
  simp_rw [hZl, norm_prod, Complex.ofReal_prod]
  have hpow_I :
      Complex.I ^ (multiIndexNorm n * (multiIndexNorm n - 1) / 2) *
          ∏ l : Fin r, Complex.I ^ (n l * (n l - 1) / 2) =
        Complex.I ^ angelescoPhaseExp n := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    rfl
  rw [angelescoChordIntegrand_def, ← hpow_I]
  push_cast
  have hsq_prod : (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ : ℂ) ^ 2) =
      (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ : ℂ)) *
        (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ sq _
  have hbip_eq : (∏ x : Fin r, ∏ i ∈ Finset.Ioi x,
        (‖bipartiteDiffProd (fun a ↦ (z i a : ℂ)) (fun a ↦ (z x a : ℂ))‖ : ℂ)) =
      ∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
        (‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖ : ℂ) := rfl
  rw [hsq_prod, Finset.prod_mul_distrib,
    show multiIndexNorm n = ∑ l : Fin r, n l from rfl, hbip_eq]
  ring

/-- For `z ∈ Circle.exp '' Set.Icc a b` with `t₀ ≤ a`, `b ≤ t₀ + 2π`, and `z ≠ Circle.exp t₀`,
`branchArg t₀ z` lies in `[a, b]` and strictly below `t₀ + 2π`. -/
theorem branchArg_mem_Icc_of_mem_circleExp_Icc_ne {t₀ a b : ℝ} (hta : t₀ ≤ a)
    (hb : b ≤ t₀ + 2 * π) {z : Circle} (hz : z ∈ Circle.exp '' Set.Icc a b)
    (hne : z ≠ Circle.exp t₀) :
    branchArg t₀ (z : ℂ) ∈ Set.Icc a b ∧ branchArg t₀ (z : ℂ) < t₀ + 2 * π := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hlt : θ < t₀ + 2 * π := by
    rcases lt_or_eq_of_le (hθ.2.trans hb) with h | heq
    · exact h
    · exfalso
      apply hne
      rw [heq, Circle.exp_add_two_pi]
  rw [branchArg_circleExp ⟨hta.trans hθ.1, hlt⟩]
  exact ⟨hθ, hlt⟩

/-- For `z ∈ Circle.exp '' Set.Icc a b` with `t₀ < a` and `b ≤ t₀ + 2π`, `branchArgIoc t₀ z` lies
in `[a, b]` and `(t₀, t₀ + 2π]`. -/
theorem branchArgIoc_mem_Icc_of_mem_circleExp_Icc {t₀ a b : ℝ} (hta : t₀ < a)
    (hb : b ≤ t₀ + 2 * π) {z : Circle} (hz : z ∈ Circle.exp '' Set.Icc a b) :
    branchArgIoc t₀ (z : ℂ) ∈ Set.Icc a b ∧
      t₀ < branchArgIoc t₀ (z : ℂ) ∧ branchArgIoc t₀ (z : ℂ) ≤ t₀ + 2 * π := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hlt : t₀ < θ := hta.trans_le hθ.1
  have hle : θ ≤ t₀ + 2 * π := hθ.2.trans hb
  rw [branchArgIoc_circleExp ⟨hlt, hle⟩]
  exact ⟨hθ, hlt, hle⟩

/-- In a counterclockwise chain of positive-length intervals `[a j, b j] ⊆ [t₀, t₀ + 2π]`, every
point `z` on a non-final arc `(j : ℕ) + 1 ≠ r` has `branchArg t₀ z ∈ [a j, b j]` and
`branchArg t₀ z < t₀ + 2π`. -/
theorem branchArg_mem_Icc_of_not_last {t₀ : ℝ} {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hinf_len : ∀ j : Fin r, a j < b j)
    {j : Fin r} (hj_not_last : (j : ℕ) + 1 ≠ r)
    {z : Circle} (hz : z ∈ Circle.exp '' Set.Icc (a j) (b j)) :
    branchArg t₀ (z : ℂ) ∈ Set.Icc (a j) (b j) ∧ branchArg t₀ (z : ℂ) < t₀ + 2 * π := by
  have hj_lt : (j : ℕ) + 1 < r := lt_of_le_of_ne j.isLt hj_not_last
  let k : Fin r := ⟨(j : ℕ) + 1, hj_lt⟩
  have hjk : j < k := Fin.lt_def.2 (Nat.lt_succ_self _)
  have hbk : b j ≤ a k := hchain j k hjk
  have hlt : b j < t₀ + 2 * π :=
    lt_of_le_of_lt hbk (lt_of_lt_of_le (hinf_len k) (hab k).2.2)
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hθ_lt : θ < t₀ + 2 * π := hθ.2.trans_lt hlt
  rw [branchArg_circleExp ⟨(hab j).1.trans hθ.1, hθ_lt⟩]
  exact ⟨hθ, hθ_lt⟩

/-- On an ordered Angelesco simplex region `angelescoSimplexRegion t₀ Γ σ`, the product of the
centered Vandermonde determinants reduces to `i^{l_n} * angelescoChordIntegrand z`. -/
theorem vandermonde_prod_eq_on_simplex {t₀ : ℝ} {r : ℕ} {n : Fin r → ℕ}
    {a b : Fin r → ℝ} {Γ : Fin r → Set Circle}
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hinf_len : ∀ j : Fin r, a j < b j)
    (hΓ : ∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)))
    {z : ∀ j : Fin r, Fin (n j) → Circle}
    (hz : z ∈ angelescoSimplexRegion t₀ Γ σ) :
    centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
        (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
      (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ))) =
    Complex.I ^ angelescoPhaseExp n * (angelescoChordIntegrand z : ℂ) := by
  let zs : ∀ j : Fin r, Fin (n j) → Circle := fun j s ↦ z j (σ j s)
  let θs : ∀ j : Fin r, Fin (n j) → ℝ := fun j s ↦ branchArg t₀ (zs j s : ℂ)
  have hperm_eq := angelescoVandermondeIntegrand_comp_perm (branchSqrt t₀)
    (fun j s ↦ (z j s : ℂ)) σ
  have hnorm_eq : angelescoChordIntegrand zs = angelescoChordIntegrand z :=
    angelescoChordIntegrand_comp_block_perm z σ
  rw [← hperm_eq, ← hnorm_eq]
  have hzs_exp (j : Fin r) (s : Fin (n j)) :
      (zs j s : ℂ) = Complex.exp (Complex.I * (θs j s : ℂ)) := by
    dsimp only [θs]
    have hc := circleExp_branchArg t₀ (zs j s)
    have hcoe := congrArg (fun u : Circle ↦ (u : ℂ)) hc
    rw [Circle.coe_exp, mul_comm] at hcoe
    exact hcoe.symm
  have hs_exp (j : Fin r) (s : Fin (n j)) :
      branchSqrt t₀ (zs j s : ℂ) = Complex.exp (Complex.I * (θs j s : ℂ) / 2) := by
    dsimp only [θs]
    have hmem : branchArg t₀ (zs j s : ℂ) ∈ Set.Ico t₀ (t₀ + 2 * π) :=
      branchArg_mem_Ico t₀ (zs j s : ℂ)
    conv_lhs => rw [← circleExp_branchArg t₀ (zs j s)]
    exact branchSqrt_circleExp hmem
  have hθs_Icc (j : Fin r) (s : Fin (n j)) :
      θs j s ∈ Set.Icc (a j) (b j) := by
    have hmem_z := (hz.1 j (σ j s)).1
    rw [hΓ j] at hmem_z
    by_cases hj : (j : ℕ) + 1 = r
    · exact (branchArg_mem_Icc_of_mem_circleExp_Icc_ne (hab j).1 (hab j).2.2 hmem_z
        ((hz.1 j (σ j s)).2 hj)).1
    · exact (branchArg_mem_Icc_of_not_last hab hchain hinf_len hj hmem_z).1
  have hbounds (j : Fin r) (s : Fin (n j)) : t₀ ≤ θs j s ∧ θs j s ≤ t₀ + 2 * π :=
    ⟨(hab j).1.trans (hθs_Icc j s).1, (hθs_Icc j s).2.trans (hab j).2.2⟩
  have hmono_block (j : Fin r) : Monotone (θs j) := (hz.2 j).monotone
  have hcross {j k : Fin r} (hjk : j < k) (s₁ : Fin (n j)) (s₂ : Fin (n k)) :
      θs j s₁ ≤ θs k s₂ :=
    (hθs_Icc j s₁).2.trans ((hchain j k hjk).trans (hθs_Icc k s₂).1)
  have hlhs_eq := angelescoPhase_integrand_eq_of_ordered_angles (fun _ ↦ branchSqrt t₀)
    zs θs hzs_exp hs_exp hbounds hmono_block hcross
  rw [← hlhs_eq]
  refine congrArg
    (· * ∏ l : Fin r, centeredVandermonde (branchSqrt t₀) (n l) (fun a ↦ (zs l a : ℂ))) ?_
  rw [centeredVandermonde_def]
  exact congrArg Matrix.det rfl

/-- Integral of the Vandermonde integrand over each simplex region `angelescoSimplexRegion t₀ Γ σ`
equals `i^{l_n}` times the non-negative chord-modulus integral. -/
theorem setIntegral_angelescoSimplexRegion_eq {t₀ : ℝ} {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ)
    {a b : Fin r → ℝ} {Γ : Fin r → Set Circle}
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hinf_len : ∀ j : Fin r, a j < b j)
    (hΓ : ∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    ∫ z in angelescoSimplexRegion t₀ Γ σ,
        centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
            (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
          (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ)))
        ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) =
      Complex.I ^ angelescoPhaseExp n *
        (∫ z in angelescoSimplexRegion t₀ Γ σ, (angelescoChordIntegrand z : ℂ)
          ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j)) := by
  have hm : MeasurableSet (angelescoSimplexRegion t₀ Γ σ) := by
    refine measurableSet_angelescoSimplexRegion t₀ (fun j ↦ ?_) σ
    rw [hΓ j]
    exact (TauCeti.isClosed_circleExp_image_Icc (a j) (b j)).measurableSet
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hm fun z hz ↦ ?_
  exact vandermonde_prod_eq_on_simplex hab hchain hinf_len hΓ σ hz

/-! ### Section 3: Product-Measure Integrability -/

/-- Product-measure integrability of the multi-block centered Vandermonde product for any family
of unit-norm measurable square-root branches `s j : ℂ → ℂ`. -/
theorem integrable_centeredVandermonde_prod {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) (s : Fin r → ℂ → ℂ)
    (hs_meas : ∀ j, Measurable (s j))
    (hs_bound : ∀ j (z : Circle), ‖s j (z : ℂ)‖ = 1) :
    Integrable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
      (multiBlockMatrix fun l ↦
          Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))).det *
        (∏ j : Fin r, centeredVandermonde (s j) (n j) (fun a ↦ (z j a : ℂ))))
      (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) := by
  have hmeas_entry (j : Fin r) (a : Fin (n j)) (m : ℤ) :
      Measurable (fun z : ∀ l : Fin r, Fin (n l) → Circle ↦ (s j (z j a : ℂ)) ^ m) :=
    ((hs_meas j).comp (Circle.measurable_coe.comp
      ((measurable_pi_apply a).comp (measurable_pi_apply j)))).pow_const m
  have hmeas_big : Measurable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
      (multiBlockMatrix fun l ↦
          Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))).det) := by
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun k _ ↦ hmeas_entry _ _ _).const_mul _
  have hmeas_small (j : Fin r) : Measurable (fun z : ∀ l : Fin r, Fin (n l) → Circle ↦
      centeredVandermonde (s j) (n j) (fun a ↦ (z j a : ℂ))) := by
    simp_rw [centeredVandermonde_def, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun k _ ↦ hmeas_entry j _ _).const_mul _
  have hmeas : Measurable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
      (multiBlockMatrix fun l ↦
          Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))).det *
        (∏ j : Fin r, centeredVandermonde (s j) (n j) (fun a ↦ (z j a : ℂ)))) :=
    hmeas_big.mul (Finset.measurable_prod Finset.univ fun j _ ↦ hmeas_small j)
  let B : ℝ := ((multiIndexNorm n).factorial : ℝ) * ∏ j : Fin r, ((n j).factorial : ℝ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun z ↦ ?_)
  have hbound_big :
      ‖(multiBlockMatrix fun l ↦
          Matrix.of fun (a : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))).det‖ ≤
        ((multiIndexNorm n).factorial : ℝ) := by
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin (∑ l : Fin r, n l)),
          ‖(Equiv.Perm.sign σ) • ∏ k : Fin (∑ l : Fin r, n l),
            (multiBlockMatrix fun l ↦
              Matrix.of fun (a : Fin (n l)) (col : Fin (∑ l : Fin r, n l)) ↦
                (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (col : ℤ)))
              (σ k) k‖
        = ∑ _ : Equiv.Perm (Fin (∑ l : Fin r, n l)), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul, norm_mul]
          have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hprod : ‖∏ k : Fin (∑ l : Fin r, n l),
              (multiBlockMatrix fun l ↦
                Matrix.of fun (a : Fin (n l)) (col : Fin (∑ l : Fin r, n l)) ↦
                  (s l (z l a : ℂ)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (col : ℤ)))
                (σ k) k‖ = 1 := by
            rw [norm_prod]
            refine Finset.prod_eq_one fun k _ ↦ ?_
            rw [multiBlockMatrix_apply, Matrix.of_apply, norm_zpow, hs_bound, one_zpow]
          rw [hsgn, hprod, mul_one]
      _ = ((multiIndexNorm n).factorial : ℝ) := by
          simp [Fintype.card_perm, Fintype.card_fin, multiIndexNorm_def]
      _ ≤ ((multiIndexNorm n).factorial : ℝ) := le_rfl
  have hbound_small (j : Fin r) :
      ‖centeredVandermonde (s j) (n j) (fun a ↦ (z j a : ℂ))‖ ≤ ((n j).factorial : ℝ) := by
    rw [centeredVandermonde_def, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin (n j)),
          ‖(Equiv.Perm.sign σ) • ∏ k : Fin (n j),
            centeredVandermondeMatrix (s j) (n j) (fun a ↦ (z j a : ℂ)) (σ k) k‖
        = ∑ _ : Equiv.Perm (Fin (n j)), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul, norm_mul]
          have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hprod : ‖∏ k : Fin (n j),
              centeredVandermondeMatrix (s j) (n j) (fun a ↦ (z j a : ℂ)) (σ k) k‖ = 1 := by
            rw [norm_prod]
            refine Finset.prod_eq_one fun k _ ↦ ?_
            rw [centeredVandermondeMatrix_apply, norm_zpow, hs_bound, one_zpow]
          rw [hsgn, hprod, mul_one]
      _ = ((n j).factorial : ℝ) := by simp [Fintype.card_perm, Fintype.card_fin]
      _ ≤ ((n j).factorial : ℝ) := le_rfl
  rw [norm_mul, norm_prod]
  refine mul_le_mul hbound_big ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hbound_small j

/-- Product-measure integrability of `(angelescoChordIntegrand z : ℂ)` for any tuple of finite
Borel measures on `Circle`. -/
theorem integrable_angelescoChordIntegrand {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    Integrable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦ (angelescoChordIntegrand z : ℂ))
      (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) := by
  have hmeas : Measurable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
      (angelescoChordIntegrand z : ℂ)) :=
    Complex.measurable_ofReal.comp continuous_angelescoChordIntegrand.measurable
  let B : ℝ :=
    (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (2 : ℝ) ^ (n j * n k)) *
      (∏ j : Fin r, ((2 : ℝ) ^ (n j * (n j - 1) / 2)) ^ 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (angelescoChordIntegrand_nonneg z),
    angelescoChordIntegrand_def]
  have hchord_le (u v : Circle) : ‖(u : ℂ) - (v : ℂ)‖ ≤ 2 := by
    calc ‖(u : ℂ) - (v : ℂ)‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [Circle.norm_coe]
      _ = 2 := by norm_num
  have hb_le (j k : Fin r) :
      ‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖ ≤
        (2 : ℝ) ^ (n j * n k) := by
    rw [bipartiteDiffProd_def, norm_prod]
    calc ∏ a : Fin (n j), ‖∏ b : Fin (n k), ((z k b : ℂ) - (z j a : ℂ))‖
        = ∏ a : Fin (n j), ∏ b : Fin (n k), ‖(z k b : ℂ) - (z j a : ℂ)‖ :=
          Finset.prod_congr rfl fun a _ ↦ norm_prod _ _
      _ ≤ ∏ _ : Fin (n j), ∏ _ : Fin (n k), (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun _ _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hchord_le _ _
      _ = (2 : ℝ) ^ (n j * n k) := by simp [Finset.prod_const, ← pow_mul, mul_comm]
  have hv_le (j : Fin r) :
      ‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ ≤ (2 : ℝ) ^ (n j * (n j - 1) / 2) := by
    rw [vandermondeDiffProd_def, norm_prod]
    calc ∏ a : Fin (n j), ‖∏ b ∈ Finset.Ioi a, ((z j b : ℂ) - (z j a : ℂ))‖
        = ∏ a : Fin (n j), ∏ b ∈ Finset.Ioi a, ‖(z j b : ℂ) - (z j a : ℂ)‖ :=
          Finset.prod_congr rfl fun a _ ↦ norm_prod _ _
      _ ≤ ∏ a : Fin (n j), ∏ _ ∈ Finset.Ioi a, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun _ _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hchord_le _ _
      _ = (2 : ℝ) ^ (n j * (n j - 1) / 2) := by
          simp_rw [Finset.prod_const]
          rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
  have h1 : (∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
        ‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖) ≤
      ∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (2 : ℝ) ^ (n j * n k) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun j _ ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hb_le j k
  have h2 : (∏ j : Fin r, ‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ ^ 2) ≤
      ∏ j : Fin r, ((2 : ℝ) ^ (n j * (n j - 1) / 2)) ^ 2 :=
    Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hv_le j) 2
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

end Papers.arxiv_2410_12094
