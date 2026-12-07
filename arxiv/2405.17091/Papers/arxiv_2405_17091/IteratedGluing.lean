module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17091.MultiLeafFan
public import Papers.arxiv_2405_17091.OrbifoldEquivalence

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Iterated $(\mathbb{Z}/2\mathbb{Z})^k$ Gluing Equivalence and Example L865

Formalization of Remark 31 (Section 7, lines 966–968) and Example 27 (Section 6.2, lines 865–886)
of Anton Rarovskii, *Non-invertible quasihomogeneous singularities and their Landau--Ginzburg
orbifolds* (`arXiv:2405.17091v2`, updated 2025-07-18).

## Main declarations and source correspondence

- Section 7 iterated gluing (Remark 31, lines 966–968): `multiDoubleExponents`,
  `multiHalveCoord`, `iteratedIsolatedQuadPoly`, `iteratedGluedPoly`, `iteratedStepPoly`,
  `iterated_gluing_orbifold_equivalence`.
- Section 6.2 Example (lines 865–886) and erratum check: `example865Map`, `example865Exponents`,
  `example865Add`, `example865PreGlued`, `example865Glued`, `example865PreGlued_eq`,
  `example865Glued_eq`, `example865_orbifold_equivalence`,
  `example865_paper_typo_not_weightedHomogeneous`.

## Axioms and external dependencies

`iterated_gluing_orbifold_equivalence` and `example865_orbifold_equivalence` invoke
`crepant_orbifold_equivalence`, `a1_crepant_orbifold_equivalence`, and
`orbifold_equivalence_gluedPoly` (which use the allowlisted published theorem
`RingTheory.MatrixFactorization.baranovskyPecharich_ionov_crepant_orbifold_equivalence`). The
weights, origin non-degeneracy proofs, and the erratum verification are proved under standard Lean
axioms.

## Formalization Notes

In Example L865–886 (`arXiv:2405.17091v2`), the printed glued polynomial writes $+ x_4^2 x_3$
(and $\bar{f}_{\mathrm{add}} = x_2^2 x_4^4$) whereas gluing vertex $4$ to leaf $2$ yields
$+ x_4^2 x_2$ and $\bar{f}_{\mathrm{add}} = x_2^2 x_3^4$; see
`example865_paper_typo_not_weightedHomogeneous`.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial RingTheory.MatrixFactorization CategoryTheory CategoryTheory.Idempotents

/-! ### 1. Section 7 (Remark 31, lines 966–968): Iterated $(\mathbb{Z}/2\mathbb{Z})^k$ Gluing -/

section IteratedGluing

/-- Multi-leaf doubled exponents: doubles `a₀ (t r)` for every `r : Fin k`. -/
def multiDoubleExponents {n k : ℕ} (a₀ : Fin n → ℕ) (t : Fin k → Fin n) : Fin n → ℕ :=
  fun j ↦ if j ∈ Finset.univ.image t then 2 * a₀ j else a₀ j

/-- Iterated pre-glued potential on `Fin (n + k)` with $k$ isolated quadratic variables. -/
noncomputable def iteratedIsolatedQuadPoly {n k : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ)
    (t : Fin k → Fin n) (fAdd₀ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + k)) ℂ :=
  rename (Fin.castAdd k) (unitChoicePoly ℂ κ₀ (multiDoubleExponents a₀ t) + fAdd₀) +
    ∑ r : Fin k, X (Fin.natAdd n r) ^ 2

/-- Iterated glued potential on `Fin (n + k)` with graph `gluePoints κ₀ t` and multi-halved
remainder `multiHalveCoord t fAdd₀`. -/
noncomputable def iteratedGluedPoly {n k : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ)
    (t : Fin k → Fin n) (fAdd₀ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + k)) ℂ :=
  unitChoicePoly ℂ (gluePoints κ₀ t) (Fin.addCases a₀ (fun _ : Fin k ↦ 2)) +
    rename (Fin.castAdd k) (multiHalveCoord t fAdd₀)

private noncomputable def partialHalve {R : Type*} [CommSemiring R] {n k : ℕ}
    (t : Fin k → Fin n) (p : MvPolynomial (Fin n) R) : ∀ m : ℕ, m ≤ k → MvPolynomial (Fin n) R
  | 0, _ => p
  | m + 1, hm => halveCoord (t ⟨m, hm⟩) (partialHalve t p m (Nat.le_of_succ_le hm))

/-- Intermediate potential at step `m ≤ k` of the sequential $\mathbb{Z}/2\mathbb{Z}$ gluing
chain on `Fin (n + k)`. -/
noncomputable def iteratedStepPoly {n k : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ)
    (t : Fin k → Fin n) (fAdd₀ : MvPolynomial (Fin n) ℂ) (m : ℕ) (hm : m ≤ k) :
    MvPolynomial (Fin (n + k)) ℂ :=
  rename (Fin.castAdd k)
    (unitChoicePoly ℂ κ₀
      (fun j ↦ if ∃ s : Fin k, m ≤ s.val ∧ t s = j then 2 * a₀ j else a₀ j) +
      partialHalve t fAdd₀ m hm) +
    ∑ r : Fin k, if r.val < m
      then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 * X (Fin.castAdd k (t r))
      else X (Fin.natAdd n r) ^ 2

private lemma rename_equiv_isNonDegenerateAtOrigin_iff {ι₁ ι₂ K : Type*} [CommSemiring K]
    (e : ι₁ ≃ ι₂) (f : MvPolynomial ι₁ K) :
    (rename e f).IsNonDegenerateAtOrigin ↔ f.IsNonDegenerateAtOrigin := by
  have hiff : ∀ y : ι₂ → K,
      (∀ i : ι₂, eval y (pderiv i (rename e f)) = 0) ↔
        (∀ j : ι₁, eval (y ∘ e) (pderiv j f) = 0) := fun y ↦
    ⟨fun H j ↦ by rw [← eval_rename, ← pderiv_rename e.injective]; exact H (e j),
     fun H i ↦ by
       rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm,
         pderiv_rename e.injective, eval_rename]; exact H (e.symm i)⟩
  rw [isNonDegenerateAtOrigin_iff, isNonDegenerateAtOrigin_iff]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (x ∘ e.symm); rw [hiff] at hx
    rw [show (x ∘ e.symm) ∘ e = x from funext fun j ↦ by simp] at hx; rw [hx]
    exact ⟨fun h0 ↦ funext fun j ↦ by simpa using congrFun h0 (e j),
      fun h0 ↦ funext fun i ↦ by simp [h0]⟩
  · rw [hiff, h (y ∘ e)]
    exact ⟨fun h0 ↦ funext fun i ↦ by simpa using congrFun h0 (e.symm i),
      fun h0 ↦ funext fun j ↦ by simp [h0]⟩

private lemma chartPullback_a1_rename_even {a b : ℕ} (hab : a = b) (e : Fin b ≃ Fin a)
    {i₀ i₁ : Fin b} {j₀ j₁ : Fin a} (hne : i₀ ≠ i₁) (hne' : j₀ ≠ j₁)
    (he₀ : e i₀ = j₀) (he₁ : e i₁ = j₁) (f : MvPolynomial (Fin b) ℂ)
    (heven : ∀ d ∈ f.support, Even (d i₀) ∧ Even (d i₁)) :
    rename e ((a1CrepantToricFan hne).chartPullback 0 f) =
      (a1CrepantToricFan hne').chartPullback 0 (rename e f) ∧
    rename e ((a1CrepantToricFan hne).chartPullback 1 f) =
      (a1CrepantToricFan hne').chartPullback 1 (rename e f) := by
  subst hab
  have hinv_u : ∀ (p q c : Fin a) (k : ℕ) (_hc : (c ≠ p ∧ c ≠ q) ∨ Even k)
      (g : Multiplicative (ZMod 2)),
      rescale (fun i ↦ (a1SignAction p q g i : ℂ)) (X c ^ k) = X c ^ k := by
    intro p q c k hc; rw [forall_rescale_a1SignAction_eq_iff, map_pow, rescale_X]
    rcases hc with ⟨hcp, hcq⟩ | ⟨r, hr⟩
    · simp [hcp, hcq]
    · by_cases hmem : c = p ∨ c = q
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim), mul_pow, show k = 2 * r by omega,
          ← map_pow, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, map_one, one_mul]
      · simp [hmem]
  have hgen : ∀ (α₀ : Fin (a1CrepantToricFan hne).numCharts)
      (α₁ : Fin (a1CrepantToricFan hne').numCharts),
      (∀ k : ℕ, rename e ((a1CrepantToricFan hne).chartPullback α₀ (X i₀ ^ (2 * k))) =
        (a1CrepantToricFan hne').chartPullback α₁ (X j₀ ^ (2 * k))) →
      (∀ k : ℕ, rename e ((a1CrepantToricFan hne).chartPullback α₀ (X i₁ ^ (2 * k))) =
        (a1CrepantToricFan hne').chartPullback α₁ (X j₁ ^ (2 * k))) →
      (∀ u : Fin a, u ≠ i₀ → u ≠ i₁ →
        rename e ((a1CrepantToricFan hne).chartPullback α₀ (X u)) =
          (a1CrepantToricFan hne').chartPullback α₁ (X (e u))) →
      rename e ((a1CrepantToricFan hne).chartPullback α₀ f) =
        (a1CrepantToricFan hne').chartPullback α₁ (rename e f) := by
    intro α₀ α₁ hL hR hO
    conv_lhs => rw [f.as_sum, chartPullback_sum_general, map_sum]
    conv_rhs => rw [f.as_sum, map_sum, chartPullback_sum_general]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hfactor : ∀ u : Fin a,
        rename e ((a1CrepantToricFan hne).chartPullback α₀ (X u ^ d u)) =
          (a1CrepantToricFan hne').chartPullback α₁ (X (e u) ^ d u) := fun u ↦ by
      by_cases hu0 : u = i₀
      · subst hu0; obtain ⟨k, hk⟩ := (heven d hd).1
        rw [show d u = 2 * k by omega, he₀, hL k]
      · by_cases hu1 : u = i₁
        · subst hu1; obtain ⟨k, hk⟩ := (heven d hd).2
          rw [show d u = 2 * k by omega, he₁, hR k]
        · have he0' : e u ≠ j₀ := he₀ ▸ e.injective.ne hu0
          have he1' : e u ≠ j₁ := he₁ ▸ e.injective.ne hu1
          have h1 : ∀ g, rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) (X u) = X u :=
            fun g ↦ by simpa using hinv_u i₀ i₁ u 1 (Or.inl ⟨hu0, hu1⟩) g
          have h2 : ∀ g, rescale (fun i ↦ (a1SignAction j₀ j₁ g i : ℂ)) (X (e u)) = X (e u) :=
            fun g ↦ by simpa using hinv_u j₀ j₁ (e u) 1 (Or.inl ⟨he0', he1'⟩) g
          rw [(a1CrepantToricFan hne).chartPullback_pow_of_invariant α₀ h1,
            (a1CrepantToricFan hne').chartPullback_pow_of_invariant α₁ h2,
            map_pow, hO u hu0 hu1]
    have hinv_d : ∀ u : Fin a, ∀ g : Multiplicative (ZMod 2),
        rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) (X u ^ d u) = X u ^ d u := fun u ↦
      hinv_u i₀ i₁ u (d u) (if hu0 : u = i₀ then Or.inr (hu0 ▸ (heven d hd).1)
        else if hu1 : u = i₁ then Or.inr (hu1 ▸ (heven d hd).2) else Or.inl ⟨hu0, hu1⟩)
    have hinv_d' : ∀ u : Fin a, ∀ g : Multiplicative (ZMod 2),
        rescale (fun i ↦ (a1SignAction j₀ j₁ g i : ℂ)) (X (e u) ^ d u) = X (e u) ^ d u := fun u ↦
      hinv_u j₀ j₁ (e u) (d u) (if hu0 : u = i₀ then Or.inr (hu0 ▸ (heven d hd).1)
        else if hu1 : u = i₁ then Or.inr (hu1 ▸ (heven d hd).2)
        else Or.inl ⟨he₀ ▸ e.injective.ne hu0, he₁ ▸ e.injective.ne hu1⟩)
    have hprod : ∀ s : Finset (Fin a),
        rename e ((a1CrepantToricFan hne).chartPullback α₀ (∏ u ∈ s, X u ^ d u)) =
          (a1CrepantToricFan hne').chartPullback α₁ (∏ u ∈ s, X (e u) ^ d u) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, ← C_1, CrepantToricFan.chartPullback_C, rename_C]
      | insert u s hu ih =>
        rw [Finset.prod_insert hu, Finset.prod_insert hu,
          (a1CrepantToricFan hne).chartPullback_mul_of_invariant α₀ (hinv_d u)
            (fun g ↦ by rw [map_prod]; exact Finset.prod_congr rfl fun v _ ↦ hinv_d v g),
          (a1CrepantToricFan hne').chartPullback_mul_of_invariant α₁ (hinv_d' u)
            (fun g ↦ by rw [map_prod]; exact Finset.prod_congr rfl fun v _ ↦ hinv_d' v g),
          map_mul, hfactor u, ih]
    have hmon : monomial d (f.coeff d) =
        f.coeff d • ∏ u : Fin a, (X u : MvPolynomial (Fin a) ℂ) ^ d u := by
      rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_of_support_subset d (Finset.subset_univ _) _
        (fun _ _ ↦ pow_zero _)]
    have hren_mon : rename e (monomial d (f.coeff d)) =
        f.coeff d • ∏ u : Fin a, (X (e u) : MvPolynomial (Fin a) ℂ) ^ d u := by
      rw [hmon, map_smul, map_prod]; congr 1
      exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, rename_X]
    rw [hren_mon, hmon, (a1CrepantToricFan hne).chartPullback_smul, map_smul,
      (a1CrepantToricFan hne').chartPullback_smul, hprod Finset.univ]
  exact ⟨hgen 0 0 (fun k ↦ by simp [he₀]) (fun k ↦ by simp [he₀, he₁])
      (fun u hu0 hu1 ↦ by simp [a1CrepantToricFan_chartPullback_zero_X_other, hu0, hu1,
        he₀ ▸ e.injective.ne hu0, he₁ ▸ e.injective.ne hu1]),
    hgen 1 1 (fun k ↦ by simp [he₀, he₁]) (fun k ↦ by simp [he₁])
      (fun u hu0 hu1 ↦ by simp [a1CrepantToricFan_chartPullback_one_X_other, hu0, hu1,
        he₀ ▸ e.injective.ne hu0, he₁ ▸ e.injective.ne hu1])⟩

private lemma partialHalve_eq_multiHalveCoord {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} (t : Fin k → Fin n) (p : MvPolynomial (Fin n) R),
      partialHalve t p k le_rfl = multiHalveCoord t p
  | 0, t, p => (multiHalveCoord_zero t p).symm
  | k + 1, t, p => by
    rw [partialHalve, multiHalveCoord_succ]; congr 1
    have haux : ∀ (m : ℕ) (hm : m ≤ k),
        partialHalve t p m (Nat.le_succ_of_le hm) = partialHalve (t ∘ Fin.castSucc) p m hm := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; simp only [partialHalve, Function.comp_apply]; rw [ih _]; rfl
    rw [haux k le_rfl, partialHalve_eq_multiHalveCoord (t ∘ Fin.castSucc) p]

private lemma partialDoubleExponents_succ {n k : ℕ} (a₀ : Fin n → ℕ) (t : Fin k → Fin n)
    (ht_inj : Function.Injective t) (m : ℕ) (hm : m < k) :
    let expAt : ℕ → Fin n → ℕ :=
      fun r j ↦ if ∃ s : Fin k, r ≤ s.val ∧ t s = j then 2 * a₀ j else a₀ j
    expAt m = Function.update (expAt (m + 1)) (t ⟨m, hm⟩) (2 * expAt (m + 1) (t ⟨m, hm⟩)) := by
  intro expAt; funext j
  by_cases hj : j = t ⟨m, hm⟩
  · subst hj
    have hnot : ¬ ∃ s : Fin k, m + 1 ≤ s.val ∧ t s = t ⟨m, hm⟩ := by
      rintro ⟨s, hs, heq⟩; have := ht_inj heq; subst this; simp at hs
    simp only [expAt, Function.update_self, hnot, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨⟨m, hm⟩, le_rfl, rfl⟩).elim
  · rw [Function.update_of_ne hj]; dsimp only [expAt]
    have hiff : (∃ s : Fin k, m ≤ s.val ∧ t s = j) ↔ (∃ s : Fin k, m + 1 ≤ s.val ∧ t s = j) :=
      ⟨fun ⟨s, hs, hts⟩ ↦ ⟨s, by
          by_contra hlt
          have hsm : s = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          exact hj (hsm ▸ hts.symm), hts⟩,
       fun ⟨s, hs, hts⟩ ↦ ⟨s, by omega, hts⟩⟩
    simp only [hiff]

private lemma even_support_partialHalve {R : Type*} [CommSemiring R] {n k : ℕ}
    {t : Fin k → Fin n} (ht_inj : Function.Injective t) {p : MvPolynomial (Fin n) R}
    (heven : ∀ r : Fin k, ∀ d ∈ p.support, Even (d (t r))) :
    ∀ (m : ℕ) (hm : m ≤ k) (r : Fin k), m ≤ r.val →
      ∀ d ∈ (partialHalve t p m hm).support, Even (d (t r)) := by
  intro m; induction m with
  | zero => intro _ r _ d hd; exact heven r d hd
  | succ m ih =>
    intro hm r hr d hd
    have hne : t ⟨m, hm⟩ ≠ t r := fun h ↦ by
      have := congrArg Fin.val (ht_inj h); dsimp at this; omega
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp (support_halveCoord_subset (t ⟨m, hm⟩) _ hd)
    rw [Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim)]
    exact ih (Nat.le_of_succ_le hm) r (by omega) d₀ hd₀

private lemma partialGlued_step_aux {n k : ℕ} {κ₀ : Fin n → Fin n}
    {t : Fin k → Fin n} (ht_inj : Function.Injective t) (ht_leaves : ∀ r, t r ∈ leaves κ₀)
    {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀)
    {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ r : Fin k, ∀ d ∈ fAdd₀.support, Even (d (t r)))
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (multiDoubleExponents a₀ t))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1)
    (hnd : (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin) :
    let q₀ := Matrix.rationalWeight (choiceExponentMatrix κ₀ (multiDoubleExponents a₀ t))
    let qAt : ℕ → Fin n → ℚ :=
      fun m j ↦ if ∃ s : Fin k, s.val < m ∧ t s = j then 2 * q₀ j else q₀ j
    ∀ (m : ℕ) (hm : m ≤ k),
      (iteratedStepPoly κ₀ a₀ t fAdd₀ m hm).IsNonDegenerateAtOrigin ∧
      (∀ d ∈ (partialHalve t fAdd₀ m hm).support, ∑ j : Fin n, (d j : ℚ) * qAt m j = 1) ∧
      (∀ (r : Fin k) (_hr : r.val < m),
        Nonempty (CategoryTheory.Equivalence
          (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
            (S := MvPolynomial (Fin (n + k)) ℂ)
            (w := iteratedStepPoly κ₀ a₀ t fAdd₀ (r.val + 1) r.isLt)))
          (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
            (diagRescaleAction (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r)))
            (iteratedStepPoly κ₀ a₀ t fAdd₀ r.val (Nat.le_of_lt r.isLt)))))) := by
  intro q₀ qAt m; induction m with
  | zero =>
    intro hm
    have h0_eq : iteratedStepPoly κ₀ a₀ t fAdd₀ 0 hm = iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀ := by
      have hexp0 : (fun j ↦ if ∃ s : Fin k, t s = j then 2 * a₀ j else a₀ j) =
          multiDoubleExponents a₀ t := funext fun j ↦ by simp [multiDoubleExponents]
      simp [iteratedStepPoly, iteratedIsolatedQuadPoly, partialHalve, hexp0]
    refine ⟨h0_eq ▸ hnd, fun d hd ↦ ?_, fun r hr ↦ by omega⟩
    have hq0 : qAt 0 = q₀ := funext fun j ↦ by simp [qAt]
    rw [hq0]; exact hAdd_wt d hd
  | succ m ih =>
    intro hm
    have hm_lt : m < k := hm
    let r₀ : Fin k := ⟨m, hm_lt⟩
    obtain ⟨hnd_m, hwt_m, hequiv_m⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin (n + k) := Fin.castAdd k (t r₀)
    let i₁ : Fin (n + k) := Fin.natAdd n r₀
    have hne : i₀ ≠ i₁ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [i₀, i₁] at hv; have := (t r₀).isLt; omega
    let N := n + (k - 1)
    have hN : N + 1 = n + k := by omega
    let e : Fin (n + k) ≃ Fin (N + 1) :=
      (finCongr hN.symm).trans (Equiv.swap (finCongr hN.symm i₁) (Fin.last N))
    have he_i₁ : e i₁ = Fin.last N := by simp [e]
    have he_cast : ∀ j : Fin n, ∃ j' : Fin N, e (Fin.castAdd k j) = j'.castSucc := fun j ↦
      (Fin.exists_castSucc_eq.mpr (by
        rw [← he_i₁]; exact e.injective.ne fun h ↦ by
          have hv : (Fin.castAdd k j).val = i₁.val := congrArg Fin.val h
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv; have := j.isLt; omega)).imp
        fun _ h ↦ h.symm
    choose emb hemb using he_cast
    have hemb_inj : Function.Injective emb := fun j₁ j₂ hj ↦
      Fin.castAdd_injective n k (e.injective (by rw [hemb j₁, hemb j₂, hj]))
    let t' : Fin N := emb (t r₀)
    have he_i₀ : e i₀ = t'.castSucc := hemb (t r₀)
    have hr_cast : ∀ r : Fin k, r ≠ r₀ → ∃ u : Fin N, e (Fin.natAdd n r) = u.castSucc :=
      fun r hr ↦ (Fin.exists_castSucc_eq.mpr (by
        rw [← he_i₁]; exact e.injective.ne fun h ↦ hr (Fin.ext (by
          have hv := congrArg Fin.val h
          rw [Fin.val_natAdd, Fin.val_natAdd] at hv; omega)))).imp
        fun _ h ↦ h.symm
    let expAt : ℕ → Fin n → ℕ :=
      fun s j ↦ if ∃ u : Fin k, s ≤ u.val ∧ t u = j then 2 * a₀ j else a₀ j
    let base_m : MvPolynomial (Fin n) ℂ :=
      unitChoicePoly ℂ κ₀ (expAt m) + partialHalve t fAdd₀ m (Nat.le_of_succ_le hm)
    let qTerm : ∀ r : Fin k, r ≠ r₀ → MvPolynomial (Fin N) ℂ := fun r hr ↦
      let u := Classical.choose (hr_cast r hr)
      if r.val < m then X u ^ 2 * X (emb (t r)) else X u ^ 2
    let g₀ : MvPolynomial (Fin N) ℂ :=
      rename emb base_m + ∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0
    have hren_fm : rename e (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) =
        rename Fin.castSucc g₀ + X (Fin.last N) ^ 2 := by
      rw [iteratedStepPoly, map_add, map_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), map_pow, rename_X, he_i₁]
      have h1 : rename e (rename (Fin.castAdd k) base_m) =
          rename Fin.castSucc (rename emb base_m) := by
        rw [rename_rename, rename_rename]
        exact congrArg (fun φ ↦ rename φ base_m) (funext hemb)
      have h2 : (∑ r ∈ Finset.univ.erase r₀, rename e (if r.val < m
            then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 * X (Fin.castAdd k (t r))
            else X (Fin.natAdd n r) ^ 2)) =
          rename Fin.castSucc
            (∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hite : (if hr : r ≠ r₀ then qTerm r hr else 0) = qTerm r hr' := by
          split_ifs
          rfl
        rw [hite]
        dsimp only [qTerm]
        by_cases hlt : r.val < m
        · have hemb1 := hemb (t r)
          have hchoose := Classical.choose_spec (hr_cast r hr')
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
            map_mul, map_pow, map_mul, map_pow, rename_X, rename_X, rename_X, rename_X,
            hemb1]
          exact congrArg (fun x ↦ (X x : MvPolynomial (Fin (N + 1)) ℂ) ^ 2 * X (emb (t r)).castSucc)
            hchoose
        · have hchoose := Classical.choose_spec (hr_cast r hr')
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), map_pow, map_pow, rename_X, rename_X]
          exact congrArg (fun x ↦ (X x : MvPolynomial (Fin (N + 1)) ℂ) ^ 2) hchoose
      change rename e (rename (Fin.castAdd k) base_m) + _ = _
      dsimp only [g₀]
      rw [h1, h2, map_add (rename Fin.castSucc) ((rename emb) base_m)]; ac_rfl
    have heven_base : ∀ d ∈ base_m.support, Even (d (t r₀)) := fun d hd ↦ by
      rcases Finset.mem_union.mp (support_add hd) with h1 | h2
      · change d ∈ (unitChoicePoly ℂ κ₀ (expAt m)).support at h1
        dsimp only [expAt] at h1
        have hExp := partialDoubleExponents_succ a₀ t ht_inj m hm_lt
        dsimp only at hExp
        rw [hExp] at h1
        exact even_leaf_support_unitChoicePoly (ht_leaves r₀) _ h1
      · exact even_support_partialHalve ht_inj hAdd_even m (Nat.le_of_succ_le hm) r₀ le_rfl d h2
    have hnot_t'_qTerm : ∀ (r : Fin k) (hr : r ≠ r₀) (d : Fin N →₀ ℕ),
        d ∈ (qTerm r hr).support → d t' = 0 := fun r hr d hd ↦ by
      dsimp only [qTerm] at hd
      have hu_ne : Classical.choose (hr_cast r hr) ≠ t' := fun h ↦ by
        have h1 := Classical.choose_spec (hr_cast r hr); rw [h, ← he_i₀] at h1
        have hv : (Fin.natAdd n r).val = i₀.val := congrArg Fin.val (e.injective h1)
        rw [Fin.val_natAdd, Fin.val_castAdd] at hv; have := (t r₀).isLt; omega
      have htr_ne : emb (t r) ≠ t' := fun h ↦ hr (ht_inj (hemb_inj h))
      split_ifs at hd
      · have hmon : (X (Classical.choose (hr_cast r hr)) : MvPolynomial (Fin N) ℂ) ^ 2 *
            X (emb (t r)) =
            monomial (Finsupp.single (Classical.choose (hr_cast r hr)) 2 +
              Finsupp.single (emb (t r)) 1) 1 := by
          rw [monomial_add_single, ← X_pow_eq_monomial, pow_one]
        rw [hmon] at hd; rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
        simp [Finsupp.single_eq_of_ne hu_ne.symm, Finsupp.single_eq_of_ne htr_ne.symm]
      · rw [X_pow_eq_monomial] at hd; rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
        simp [Finsupp.single_eq_of_ne hu_ne.symm]
    have heven_g₀ : ∀ d ∈ g₀.support, Even (d t') := fun d hd ↦ by
      rcases Finset.mem_union.mp (support_add hd) with h1 | h2
      · rw [support_rename_of_injective hemb_inj, Finset.mem_image] at h1
        obtain ⟨d₀, hd₀, rfl⟩ := h1
        rw [Finsupp.mapDomain_apply_of_injective hemb_inj]
        exact heven_base d₀ hd₀
      · obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp (support_sum h2)
        have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        split_ifs at hdr
        rw [hnot_t'_qTerm r hr' d hdr]; exact Even.zero
    have ha_dbl : ValidChoiceExponents κ₀ (multiDoubleExponents a₀ t) :=
      validChoiceExponents_iff.mpr fun j ↦ by
        dsimp only [multiDoubleExponents]; split_ifs
        · have := ha₀.one_le j; omega
        · exact validChoiceExponents_iff.mp ha₀ j
    have hq₀_lt_half : q₀ (t r₀) < 1 / 2 :=
      rationalWeight_choiceExponentMatrix_lt_half κ₀ ha_dbl (by
        dsimp only [multiDoubleExponents]
        rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_image_of_mem t (Finset.mem_univ r₀))).elim]
        have := ha₀.one_le (t r₀); omega)
    have hqAt_r₀ : qAt m (t r₀) = q₀ (t r₀) := by
      dsimp only [qAt]; refine ite_eq_right_iff.mpr fun ⟨s, hs, hts⟩ ↦ ?_
      have := congrArg Fin.val (ht_inj hts); dsimp [r₀] at this; omega
    have hwt_base : ∀ d ∈ base_m.support, ∑ j : Fin n, (d j : ℚ) * qAt m j = 1 := fun d hd ↦ by
      rcases Finset.mem_union.mp (support_add hd) with h1 | h2
      · rw [unitChoicePoly_def] at h1
        obtain ⟨i, rfl⟩ := (mem_choiceSupport_iff _ _ _).mp
          (support_choicePoly_subset κ₀ (expAt m) (fun _ : Fin n ↦ (1 : ℂ)) h1)
        have hq_ki : qAt m (κ₀ i) = q₀ (κ₀ i) := by
          dsimp only [qAt]; refine ite_eq_right_iff.mpr fun ⟨s, _, hts⟩ ↦ ?_
          exact ((mem_leaves_iff κ₀ (t s)).mp (ht_leaves s) i hts.symm).elim
        have hprod_i : (expAt m i : ℚ) * qAt m i = (multiDoubleExponents a₀ t i : ℚ) * q₀ i := by
          dsimp only [expAt, qAt, multiDoubleExponents]
          by_cases him : ∃ s : Fin k, t s = i
          · obtain ⟨s, rfl⟩ := him
            rw [ite_eq_left_iff.mpr
              fun h ↦ (h (Finset.mem_image_of_mem t (Finset.mem_univ s))).elim]
            by_cases hsm : s.val < m
            · have hn : ¬ ∃ s' : Fin k, m ≤ s'.val ∧ t s' = t s := fun ⟨s', hs', h⟩ ↦ by
                have := ht_inj h; subst this; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h ⟨s, hsm, rfl⟩).elim)]; push_cast; ring
            · have hp : ∃ s' : Fin k, m ≤ s'.val ∧ t s' = t s := ⟨s, by omega, rfl⟩
              have hn : ¬ ∃ s' : Fin k, s'.val < m ∧ t s' = t s := fun ⟨s', hs', h⟩ ↦ by
                have := ht_inj h; subst this; omega
              rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim),
                ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
          · have h1' : ¬ ∃ s : Fin k, m ≤ s.val ∧ t s = i := fun ⟨s, _, h⟩ ↦ him ⟨s, h⟩
            have h2' : ¬ ∃ s : Fin k, s.val < m ∧ t s = i := fun ⟨s, _, h⟩ ↦ him ⟨s, h⟩
            have h3' : i ∉ Finset.univ.image t := by
              rw [Finset.mem_image]; rintro ⟨s, _, h⟩; exact him ⟨s, h⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ (h1' h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2' h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h3' h).elim)]
        have hsum_eq : ∑ j : Fin n, ((choiceExponent κ₀ (expAt m) i j : ℕ) : ℚ) * qAt m j =
            (expAt m i : ℚ) * qAt m i + qAt m (κ₀ i) := by
          simpa only [choiceExponentMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] using
            choiceExponentMatrix_mulVec_apply (R := ℚ) κ₀ (expAt m) (qAt m) i
        rw [hsum_eq, hprod_i, hq_ki]; exact rationalWeight_choiceExponentMatrix_eq κ₀ ha_dbl i
      · exact hwt_m d h2
    have hno_sq_g₀ : g₀.coeff (Finsupp.single t' 2) = 0 := by
      dsimp only [g₀]
      rw [show (rename emb base_m + _).coeff _ = (rename emb base_m).coeff _ +
          (∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0).coeff _ from rfl,
        coeff_sum]
      have hsum0 : (∑ r ∈ Finset.univ.erase r₀,
          (if hr : r ≠ r₀ then qTerm r hr else 0).coeff (Finsupp.single t' 2)) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          split_ifs
          by_contra hne0
          have h0 := hnot_t'_qTerm r hr' (Finsupp.single t' 2) (mem_support_iff.mpr hne0)
          simp at h0
      have hbase0 : (rename emb base_m).coeff (Finsupp.single t' 2) = 0 := by
        rw [show Finsupp.single t' 2 = Finsupp.mapDomain emb (Finsupp.single (t r₀) 2) by simp [t'],
          coeff_rename_mapDomain emb hemb_inj]
        exact coeff_single_two_eq_zero_of_weighted_sum_eq_one hwt_base (hqAt_r₀ ▸ hq₀_lt_half)
      rw [hbase0, hsum0, zero_add]
    have hev0_g₀ : eval 0 g₀ = 0 := by
      dsimp only [g₀]
      rw [map_add, eval_rename, show ((0 : Fin N → ℂ) ∘ emb) = 0 from rfl,
        eval_zero_eq_zero_of_weighted_sum_eq_one hwt_base, zero_add, eval_sum]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        split_ifs
        dsimp only [qTerm]; split_ifs <;> simp
    have heven_fm : ∀ d ∈ (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)).support,
        Even (d i₀) ∧ Even (d i₁) := fun d hd ↦ by
      have hd' : Finsupp.mapDomain e d ∈ (rename Fin.castSucc g₀ + X (Fin.last N) ^ 2).support := by
        rw [← hren_fm, support_rename_of_injective e.injective]
        exact Finset.mem_image_of_mem _ hd
      rw [show d i₀ = Finsupp.mapDomain e d t'.castSucc by
          rw [← he_i₀, Finsupp.mapDomain_apply_of_injective e.injective],
        show d i₁ = Finsupp.mapDomain e d (Fin.last N) by
          rw [← he_i₁, Finsupp.mapDomain_apply_of_injective e.injective]]
      rcases Finset.mem_union.mp (support_add hd') with h1 | h2
      · rw [support_rename_of_injective (Fin.castSucc_injective N), Finset.mem_image] at h1
        obtain ⟨d₀, hd₀, heq⟩ := h1
        rw [← heq, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N)]
        refine ⟨heven_g₀ d₀ hd₀, ?_⟩
        rw [Finsupp.mapDomain_of_notMem_range]; · exact Even.zero
        rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
      · rw [X_pow_eq_monomial] at h2
        rw [Finset.mem_singleton.mp (support_monomial_subset h2)]
        simp [Fin.castSucc_ne_last t']
    have htrans := chartPullback_a1_rename_even hN e hne (Fin.castSucc_ne_last t') he_i₀ he_i₁
      (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) heven_fm
    have hhalve_g₀ : halveCoord t' g₀ =
        rename emb (unitChoicePoly ℂ κ₀ (expAt (m + 1)) + partialHalve t fAdd₀ (m + 1) hm) +
          ∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0 := by
      dsimp only [g₀]; rw [halveCoord_add, halveCoord_sum]
      have h1 : halveCoord t' (rename emb base_m) = rename emb (halveCoord (t r₀) base_m) := by
        rw [halveCoord_def, halveCoord_def, support_rename_of_injective hemb_inj,
          Finset.sum_image (Finsupp.mapDomain_injective hemb_inj).injOn, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [coeff_rename_mapDomain emb hemb_inj, rename_monomial]
        refine congrArg (fun x ↦ monomial x _) (Finsupp.ext fun u ↦ ?_)
        rw [Finsupp.update_apply]
        by_cases hu : u = t'
        · subst hu; simp only [↓reduceIte, t', Finsupp.mapDomain_apply_of_injective hemb_inj,
            Finsupp.update_apply]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
          by_cases hmem : ∃ j : Fin n, emb j = u
          · obtain ⟨j, rfl⟩ := hmem
            have hjt : j ≠ t r₀ := fun h ↦ hu (by simp [t', h])
            rw [Finsupp.mapDomain_apply_of_injective hemb_inj,
              Finsupp.mapDomain_apply_of_injective hemb_inj,
              Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim)]
          · rw [Finsupp.mapDomain_of_notMem_range _ _ hmem,
              Finsupp.mapDomain_of_notMem_range _ _ hmem]
      have h2 : halveCoord (t r₀) base_m =
          unitChoicePoly ℂ κ₀ (expAt (m + 1)) + partialHalve t fAdd₀ (m + 1) hm := by
        dsimp only [base_m, expAt]
        have hExp := partialDoubleExponents_succ a₀ t ht_inj m hm_lt
        dsimp only at hExp
        rw [halveCoord_add, hExp, halveCoord_unitChoicePoly_leaf (ht_leaves r₀), partialHalve]
      have h3 : (∑ r ∈ Finset.univ.erase r₀,
            halveCoord t' (if hr : r ≠ r₀ then qTerm r hr else 0)) =
          ∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0 :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          split_ifs
          rw [halveCoord_def]; conv_rhs => rw [(qTerm r hr').as_sum]
          refine Finset.sum_congr rfl fun d hd ↦
            congrArg (fun x ↦ monomial x _) (Finsupp.ext fun u ↦ ?_)
          rw [Finsupp.update_apply]; by_cases hu : u = t'
          · subst hu; simp [hnot_t'_qTerm r hr' d hd]
          · simp [hu]
      rw [h1, h2, h3]
    have hstep_pullback :
        (a1CrepantToricFan hne).chartPullback 0
            (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) =
          iteratedStepPoly κ₀ a₀ t fAdd₀ (m + 1) hm := by
      apply rename_injective e e.injective
      have hite0 : (if r₀.val < m + 1
          then (X (Fin.natAdd n r₀) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 * X (Fin.castAdd k (t r₀))
          else X (Fin.natAdd n r₀) ^ 2) = X (Fin.natAdd n r₀) ^ 2 * X (Fin.castAdd k (t r₀)) := by
        have hm0 : r₀.val < m + 1 := Nat.lt_succ_self m
        split_ifs
        rfl
      rw [htrans.1, hren_fm, chartPullback_zero_rename_add_sq t' heven_g₀, hhalve_g₀]
      conv_rhs =>
        rw [iteratedStepPoly, map_add, map_add, map_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hite0, map_mul, map_pow,
          rename_X, rename_X, he_i₁, he_i₀]
      have h1 : rename e (rename (Fin.castAdd k)
            (unitChoicePoly ℂ κ₀ (expAt (m + 1)) + partialHalve t fAdd₀ (m + 1) hm)) =
          rename Fin.castSucc (rename emb
            (unitChoicePoly ℂ κ₀ (expAt (m + 1)) + partialHalve t fAdd₀ (m + 1) hm)) := by
        rw [rename_rename, rename_rename]
        exact congrArg (fun φ ↦ rename φ _) (funext hemb)
      have h2 : (∑ r ∈ Finset.univ.erase r₀, rename e (if r.val < m + 1
            then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 * X (Fin.castAdd k (t r))
            else X (Fin.natAdd n r) ^ 2)) =
          rename Fin.castSucc
            (∑ r ∈ Finset.univ.erase r₀, if hr : r ≠ r₀ then qTerm r hr else 0) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hlt_iff : r.val < m + 1 ↔ r.val < m := by
          have : r.val ≠ m := fun h ↦ hr' (Fin.ext h); omega
        have hdite : (if hr : r ≠ r₀ then qTerm r hr else 0) = qTerm r hr' := by
          split_ifs
          rfl
        rw [hdite]
        dsimp only [qTerm]
        by_cases hlt : r.val < m
        · have hemb1 := hemb (t r)
          have hchoose := Classical.choose_spec (hr_cast r hr')
          have hlt1 : r.val < m + 1 := hlt_iff.mpr hlt
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
            map_mul, map_pow, map_mul, map_pow, rename_X, rename_X, rename_X, rename_X,
            hemb1]
          exact congrArg (fun x ↦ (X x : MvPolynomial (Fin (N + 1)) ℂ) ^ 2 * X (emb (t r)).castSucc)
            hchoose
        · have hnot : ¬ r.val < m + 1 := mt hlt_iff.mp hlt
          have hchoose := Classical.choose_spec (hr_cast r hr')
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
            map_pow, map_pow, rename_X, rename_X]
          exact congrArg (fun x ↦ (X x : MvPolynomial (Fin (N + 1)) ℂ) ^ 2) hchoose
      rw [map_add, ← h2]
      have h1' : rename e (rename (Fin.castAdd k) (unitChoicePoly ℂ κ₀ (expAt (m + 1)) +
            partialHalve t fAdd₀ (m + 1) hm)) =
          rename Fin.castSucc (rename emb (unitChoicePoly ℂ κ₀ (expAt (m + 1)) +
            partialHalve t fAdd₀ (m + 1) hm)) := h1
      dsimp only [expAt] at h1'
      conv_rhs => rw [← map_add (rename (Fin.castAdd k)), h1']
      rw [map_add]; ac_rfl
    have hnd_ren : (rename Fin.castSucc g₀ + X (Fin.last N) ^ 2).IsNonDegenerateAtOrigin := by
      rw [← hren_fm]; exact (rename_equiv_isNonDegenerateAtOrigin_iff e _).mpr hnd_m
    have hnd_next : (iteratedStepPoly κ₀ a₀ t fAdd₀ (m + 1) hm).IsNonDegenerateAtOrigin := by
      rw [← hstep_pullback, ← rename_equiv_isNonDegenerateAtOrigin_iff e, htrans.1, hren_fm]
      exact isNonDegenerateAtOrigin_chartPullback_zero t' heven_g₀ hno_sq_g₀ hnd_ren
    have hwt_next : ∀ d ∈ (partialHalve t fAdd₀ (m + 1) hm).support,
        ∑ j : Fin n, (d j : ℚ) * qAt (m + 1) j = 1 := fun d hd ↦ by
      rw [partialHalve] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp (support_halveCoord_subset (t r₀) _ hd)
      obtain ⟨c, hc⟩ := even_support_partialHalve ht_inj hAdd_even m (Nat.le_of_succ_le hm)
        r₀ le_rfl d₀ hd₀
      have hdt : d₀ (t r₀) = 2 * c := by omega
      have hdt2 : d₀ (t r₀) / 2 = c := by omega
      calc ∑ j : Fin n, ((d₀.update (t r₀) (d₀ (t r₀) / 2) j : ℕ) : ℚ) * qAt (m + 1) j
          = ∑ j : Fin n, (d₀ j : ℚ) * qAt m j := Finset.sum_congr rfl fun j _ ↦ by
            rw [Finsupp.update_apply]
            by_cases hj : j = t r₀
            · subst hj; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hdt2, hdt, hqAt_r₀]
              have hq_succ : qAt (m + 1) (t r₀) = 2 * q₀ (t r₀) :=
                ite_eq_left_iff.mpr fun h ↦ (h ⟨r₀, Nat.lt_succ_self m, rfl⟩).elim
              rw [hq_succ]; push_cast; ring
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
              have hiff : (∃ s : Fin k, s.val < m + 1 ∧ t s = j) ↔
                  (∃ s : Fin k, s.val < m ∧ t s = j) :=
                ⟨fun ⟨s, hs, hts⟩ ↦ ⟨s, by
                    by_contra hge
                    have hsr : s = r₀ := Fin.ext (by dsimp [r₀]; omega)
                    exact hj (hsr ▸ hts.symm), hts⟩,
                 fun ⟨s, hs, hts⟩ ↦ ⟨s, by omega, hts⟩⟩
              simp only [qAt, hiff]
        _ = 1 := hwt_m d₀ hd₀
    have hinv_m : ∀ g : Multiplicative (ZMod 2),
        rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ))
          (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) =
          iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm) := fun g ↦ by
      apply rename_injective e e.injective
      have hcomm :
          rename e (rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ))
            (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm))) =
          rescale (fun j ↦ (leafQuadSignAction t' g j : ℂ))
            (rename e (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm))) := by
        rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) _
        simp only [AlgHom.comp_apply, rescale_X, map_mul, rename_C, rename_X, a1SignAction_apply]
        have hiff : e i = t'.castSucc ∨ e i = Fin.last N ↔ i = i₀ ∨ i = i₁ := by
          rw [← he_i₀, ← he_i₁, e.injective.eq_iff, e.injective.eq_iff]
        simp only [hiff]
      rw [hcomm, hren_fm, rescale_leafQuadSignAction_rename_add_sq t' heven_g₀ g]
    have hf0_m : eval 0 (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) = 0 := by
      have h := congrArg (eval (0 : Fin (N + 1) → ℂ)) hren_fm
      rw [eval_rename, show ((0 : Fin (N + 1) → ℂ) ∘ e) = 0 from rfl, map_add, eval_rename,
        show ((0 : Fin (N + 1) → ℂ) ∘ Fin.castSucc) = 0 from rfl, hev0_g₀] at h
      simpa using h
    have h1_smooth_m : ∀ x : Fin (n + k) → ℂ,
        ∃ j : Fin (n + k),
          eval x (pderiv j ((a1CrepantToricFan hne).chartPullback 1
            (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)))) ≠ 0 := fun x ↦ by
      obtain ⟨j', hj'⟩ := chartPullback_one_no_critical_points t' heven_g₀ hno_sq_g₀ hnd_ren
        (x ∘ e.symm)
      refine ⟨e.symm j', ?_⟩; rw [← hren_fm, ← htrans.2] at hj'
      rw [show j' = e (e.symm j') from (e.apply_symm_apply j').symm,
        pderiv_rename e.injective (e.symm j'), eval_rename] at hj'
      simpa [Function.comp_def] using hj'
    have hequiv_step := a1_crepant_orbifold_equivalence hne
      (iteratedStepPoly κ₀ a₀ t fAdd₀ m (Nat.le_of_succ_le hm)) hinv_m hf0_m hnd_m
      (by rwa [hstep_pullback]) h1_smooth_m
    rw [hstep_pullback] at hequiv_step
    refine ⟨hnd_next, hwt_next, fun r hr ↦ ?_⟩
    by_cases hrm : r.val < m
    · exact hequiv_m r hrm
    · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega); subst hreq; exact hequiv_step

/-- **Remark 31** (`main.tex`, lines 966–968, iterated $(\mathbb{Z}/2\mathbb{Z})^k$ gluing
equivalence): starting from a loop-with-branches choice map $\kappa_0$ and $k$ distinct leaves
$t_0, \dots, t_{k-1} \in T_{\kappa_0}$ with even exponents in $f_{\kappa_0} + f_{\mathrm{add}}$,
adjoining $k$ isolated quadratic terms yields both:
1. the sequential chain of $k$ elementary $\mathbb{Z}/2\mathbb{Z}$ crepant orbifold equivalences
   terminating at `iteratedGluedPoly κ₀ a₀ t fAdd₀` on `gluePoints κ₀ t`, and
2. the single composed $(\mathbb{Z}/2\mathbb{Z})^k$ crepant orbifold equivalence
   `Karoubi (HMF(f_k)) ≃ Karoubi (HMF^{(ℤ/2ℤ)^k}(f_0))`. -/
theorem iterated_gluing_orbifold_equivalence {n k : ℕ} {κ₀ : Fin n → Fin n}
    (hloop : IsLoopWithBranches κ₀) {t : Fin k → Fin n} (ht_inj : Function.Injective t)
    (ht_leaves : ∀ r, t r ∈ leaves κ₀) {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀)
    {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ r : Fin k, ∀ d ∈ fAdd₀.support, Even (d (t r)))
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (multiDoubleExponents a₀ t))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1)
    (hnd : (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin) :
    iteratedStepPoly κ₀ a₀ t fAdd₀ 0 (Nat.zero_le k) =
      iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀ ∧
    iteratedStepPoly κ₀ a₀ t fAdd₀ k le_rfl = iteratedGluedPoly κ₀ a₀ t fAdd₀ ∧
    (iteratedGluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin ∧
    IsLoopWithBranches (gluePoints κ₀ t) ∧
    (∀ r : Fin k,
      Nonempty (CategoryTheory.Equivalence
        (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
          (S := MvPolynomial (Fin (n + k)) ℂ)
          (w := iteratedStepPoly κ₀ a₀ t fAdd₀ (r.val + 1) r.isLt)))
        (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
          (diagRescaleAction (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r)))
          (iteratedStepPoly κ₀ a₀ t fAdd₀ r.val (Nat.le_of_lt r.isLt)))))) ∧
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin (n + k)) ℂ)
        (w := iteratedGluedPoly κ₀ a₀ t fAdd₀)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction (multiLeafQuadSignAction t))
        (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀)))) := by
  obtain ⟨hnd_k, _, hequiv_k⟩ :=
    partialGlued_step_aux ht_inj ht_leaves ha₀ hAdd_even hAdd_wt hnd k le_rfl
  have hinit : iteratedStepPoly κ₀ a₀ t fAdd₀ 0 (Nat.zero_le k) =
      iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀ := by
    have hexp0 : (fun j ↦ if ∃ s : Fin k, t s = j then 2 * a₀ j else a₀ j) =
        multiDoubleExponents a₀ t := funext fun j ↦ by simp [multiDoubleExponents]
    simp [iteratedStepPoly, iteratedIsolatedQuadPoly, partialHalve, hexp0]
  have hglued_sum : unitChoicePoly ℂ (gluePoints κ₀ t) (Fin.addCases a₀ (fun _ : Fin k ↦ 2)) =
      rename (Fin.castAdd k) (unitChoicePoly ℂ κ₀ a₀) +
        ∑ r : Fin k, (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 *
          X (Fin.castAdd k (t r)) := by
    rw [unitChoicePoly_eq_sum, Fin.sum_univ_add, unitChoicePoly_eq_sum, map_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.addCases_left, gluePoints_castAdd])
      (Finset.sum_congr rfl fun r _ ↦ by simp [Fin.addCases_right, gluePoints_natAdd])
  have hterm : iteratedStepPoly κ₀ a₀ t fAdd₀ k le_rfl = iteratedGluedPoly κ₀ a₀ t fAdd₀ := by
    rw [iteratedStepPoly, iteratedGluedPoly, partialHalve_eq_multiHalveCoord]
    have hexpk : (fun j : Fin n ↦ if ∃ s : Fin k, k ≤ s.val ∧ t s = j then 2 * a₀ j else a₀ j) =
        a₀ := funext fun j ↦ ite_eq_right_iff.mpr fun ⟨s, hs, _⟩ ↦ absurd hs (not_le_of_gt s.isLt)
    have hsum_ite : (∑ r : Fin k, if r.val < k
          then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 * X (Fin.castAdd k (t r))
          else X (Fin.natAdd n r) ^ 2) =
        ∑ r : Fin k, (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ) ^ 2 *
          X (Fin.castAdd k (t r)) :=
      Finset.sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd r.isLt h
    rw [hexpk, map_add, hsum_ite, hglued_sum]; ring
  have hnd_glued : (iteratedGluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin := hterm ▸ hnd_k
  let f₀ := unitChoicePoly ℂ κ₀ (multiDoubleExponents a₀ t) + fAdd₀
  have ha_dbl : ValidChoiceExponents κ₀ (multiDoubleExponents a₀ t) :=
    validChoiceExponents_iff.mpr fun j ↦ by
      dsimp only [multiDoubleExponents]; split_ifs
      · have := ha₀.one_le j; omega
      · exact validChoiceExponents_iff.mp ha₀ j
  have heven_f₀ : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r)) := fun r d hd ↦ by
    rcases Finset.mem_union.mp (support_add hd) with h1 | h2
    · let a' : Fin n → ℕ := fun j ↦ if j = t r then a₀ j else multiDoubleExponents a₀ t j
      have hupd : Function.update a' (t r) (2 * a' (t r)) = multiDoubleExponents a₀ t := by
        funext j; by_cases hj : j = t r <;> simp [a', hj, multiDoubleExponents]
      exact even_leaf_support_unitChoicePoly (ht_leaves r) a' (hupd ▸ h1)
    · exact hAdd_even r d h2
  have hwt_f₀ :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (multiDoubleExponents a₀ t))
      ∀ d ∈ f₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1 := fun d hd ↦ by
    rcases Finset.mem_union.mp (support_add hd) with h1 | h2
    · rw [unitChoicePoly_def] at h1
      obtain ⟨i, rfl⟩ := (mem_choiceSupport_iff _ _ _).mp
        (support_choicePoly_subset κ₀ (multiDoubleExponents a₀ t) (fun _ : Fin n ↦ (1 : ℂ)) h1)
      simpa [choiceExponentMatrix_apply] using
        (isNonsingularExponent_choiceExponentMatrix κ₀ ha_dbl).sum_mul_rationalWeight i
    · exact hAdd_wt d h2
  have hno_sq : ∀ r : Fin k, f₀.coeff (Finsupp.single (t r) 2) = 0 := fun r ↦ by
    refine coeff_single_two_eq_zero_of_weighted_sum_eq_one hwt_f₀
      (rationalWeight_choiceExponentMatrix_lt_half κ₀ ha_dbl ?_)
    dsimp only [multiDoubleExponents]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_image_of_mem t (Finset.mem_univ r))).elim]
    have := ha₀.one_le (t r); omega
  have hf_zero : eval 0 (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀) = 0 := by
    rw [iteratedIsolatedQuadPoly, map_add, eval_rename,
      show ((0 : Fin (n + k) → ℂ) ∘ Fin.castAdd k) = 0 from rfl,
      eval_zero_eq_zero_of_weighted_sum_eq_one hwt_f₀, zero_add, eval_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by simp
  have hhalve_unit :
      multiHalveCoord t (unitChoicePoly ℂ κ₀ (multiDoubleExponents a₀ t)) =
        unitChoicePoly ℂ κ₀ a₀ := by
    rw [← partialHalve_eq_multiHalveCoord]
    have haux : ∀ (m : ℕ) (hm : m ≤ k),
        partialHalve t (unitChoicePoly ℂ κ₀ (multiDoubleExponents a₀ t)) m hm =
          unitChoicePoly ℂ κ₀
            (fun j ↦ if ∃ s : Fin k, m ≤ s.val ∧ t s = j then 2 * a₀ j else a₀ j) := by
      intro m; induction m with
      | zero => intro hm; simp only [partialHalve]; congr 1; funext j; simp [multiDoubleExponents]
      | succ m ih =>
        intro hm
        rw [partialHalve, ih (Nat.le_of_succ_le hm)]
        have hExp := partialDoubleExponents_succ a₀ t ht_inj m hm
        dsimp only at hExp
        rw [hExp, halveCoord_unitChoicePoly_leaf (ht_leaves ⟨m, hm⟩)]
    have hk_exp : (fun j : Fin n ↦ if ∃ s : Fin k, k ≤ s.val ∧ t s = j then 2 * a₀ j else a₀ j) =
        a₀ := funext fun j ↦ ite_eq_right_iff.mpr fun ⟨s, hs, _⟩ ↦ absurd hs (not_le_of_gt s.isLt)
    rw [haux k le_rfl, hk_exp]
  have hchart0 :
      (multiLeafQuadFan t ht_inj).chartPullback 0 (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀) =
        iteratedGluedPoly κ₀ a₀ t fAdd₀ := by
    change (multiLeafQuadFan t ht_inj).chartPullback 0
        (rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2) = _
    rw [chartPullback_zero_multiLeafQuadFan_rename_add_sum_sq ht_inj heven_f₀,
      show f₀ = unitChoicePoly ℂ κ₀ (multiDoubleExponents a₀ t) + fAdd₀ from rfl,
      multiHalveCoord_add, hhalve_unit, map_add, iteratedGluedPoly, hglued_sum]
    ring
  have hequiv_full := crepant_orbifold_equivalence (multiLeafQuadSignAction t)
    (multiLeafQuadSignAction_injective t) (multiLeafQuadSignAction_det_eq_one t)
    (multiLeafQuadFan t ht_inj) (iteratedIsolatedQuadPoly κ₀ a₀ t fAdd₀)
    (rescale_multiLeafQuadSignAction_rename_add_sum_sq t heven_f₀) hf_zero hnd 0
    (by rwa [hchart0])
    (fun α hα x ↦ chartPullback_nonzero_multiLeafQuadFan_no_critical_points ht_inj heven_f₀
      hno_sq hnd hα x)
  rw [hchart0] at hequiv_full
  exact ⟨hinit, hterm, hnd_glued, (isLoopWithBranches_gluePoints_iff κ₀ t).mpr hloop,
    fun r ↦ hequiv_k r r.isLt, hequiv_full⟩

private def k2Map : Fin 3 → Fin 3 := ![0, 0, 0]
private def k2Exp : Fin 3 → ℕ := ![2, 2, 4]
private def k2Leaves : Fin 2 → Fin 3 := ![1, 2]
private noncomputable def k2Add : MvPolynomial (Fin 3) ℂ := X 1 ^ 4 * X 2 ^ 4

private lemma k2_isLoop : IsLoopWithBranches k2Map := by
  rw [isLoopWithBranches_iff]
  intro i j; rw [sameComponent_iff]; fin_cases i <;> fin_cases j <;>
    first | exact ⟨0, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨1, 0, rfl⟩ | exact ⟨1, 1, rfl⟩

private lemma k2_leaves_inj : Function.Injective k2Leaves := by
  intro r s h; fin_cases r <;> fin_cases s <;> simp_all [k2Leaves]

private lemma k2_mem_leaves : ∀ r : Fin 2, k2Leaves r ∈ leaves k2Map := by
  intro r; rw [mem_leaves_iff]; intro j; fin_cases r <;> fin_cases j <;> decide

private lemma k2_valid : ValidChoiceExponents k2Map k2Exp := by
  rw [validChoiceExponents_iff]; intro j; fin_cases j <;> simp [k2Map, k2Exp]

private lemma k2_add_even : ∀ r : Fin 2, ∀ d ∈ k2Add.support, Even (d (k2Leaves r)) := by
  intro r d hd
  have h1 : k2Add = monomial (Finsupp.single 1 4 + Finsupp.single 2 4) (1 : ℂ) := by
    rw [k2Add, ← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial,
      ← X_pow_eq_monomial]
  rw [h1] at hd
  have hd' : d = Finsupp.single 1 4 + Finsupp.single 2 4 :=
    Finset.mem_singleton.mp (support_monomial_subset hd)
  subst hd'
  fin_cases r <;> exact ⟨2, by simp [k2Leaves]⟩

private lemma k2_add_wt :
    let q :=
      Matrix.rationalWeight (choiceExponentMatrix k2Map (multiDoubleExponents k2Exp k2Leaves))
    ∀ d ∈ k2Add.support, ∑ j : Fin 3, (d j : ℚ) * q j = 1 := by
  have hmd : multiDoubleExponents k2Exp k2Leaves = ![2, 4, 8] := by
    ext j; fin_cases j <;> decide
  have hvalid : ValidChoiceExponents k2Map ![2, 4, 8] := by
    rw [validChoiceExponents_iff]; intro j; fin_cases j <;> simp [k2Map]
  have hq :
      Matrix.rationalWeight (choiceExponentMatrix k2Map (multiDoubleExponents k2Exp k2Leaves)) =
        ![1 / 3, 1 / 6, 1 / 12] := by
    rw [hmd]
    refine (eq_rationalWeight_choiceExponentMatrix k2Map hvalid
      (q := ![1 / 3, 1 / 6, 1 / 12]) ?_).symm
    intro j; fin_cases j <;> norm_num [k2Map]
  intro q d hd
  have hq' : q = ![1 / 3, 1 / 6, 1 / 12] := hq
  have h1 : k2Add = monomial (Finsupp.single 1 4 + Finsupp.single 2 4) (1 : ℂ) := by
    rw [k2Add, ← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial,
      ← X_pow_eq_monomial]
  rw [h1] at hd
  have hd' : d = Finsupp.single 1 4 + Finsupp.single 2 4 :=
    Finset.mem_singleton.mp (support_monomial_subset hd)
  subst hd'
  rw [hq', Fin.sum_univ_three]
  norm_num

private lemma k2_pre_eq :
    iteratedIsolatedQuadPoly k2Map k2Exp k2Leaves k2Add =
      X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 + X 4 ^ 2 := by
  have hmd : multiDoubleExponents k2Exp k2Leaves = ![2, 4, 8] := by
    ext j; fin_cases j <;> decide
  unfold iteratedIsolatedQuadPoly
  rw [hmd, unitChoicePoly_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [k2Map, k2Add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    map_add, map_mul, map_pow, rename_X]
  change (X 0 ^ 2 * X 0 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 4 * X 2 ^ 4) +
    (X 3 ^ 2 + X 4 ^ 2) = _
  ring

private lemma k2_pre_nd :
    (iteratedIsolatedQuadPoly k2Map k2Exp k2Leaves k2Add).IsNonDegenerateAtOrigin := by
  rw [k2_pre_eq, isNonDegenerateAtOrigin_iff]
  intro x
  constructor
  · intro h
    have h0 : 3 * x 0 ^ 2 + x 1 ^ 4 + x 2 ^ 8 = 0 := by simpa using h 0
    have h1 : x 0 * (4 * x 1 ^ 3) + x 2 ^ 4 * (4 * x 1 ^ 3) = 0 := by simpa using h 1
    have h2 : x 0 * (8 * x 2 ^ 7) + x 1 ^ 4 * (4 * x 2 ^ 3) = 0 := by simpa using h 2
    have hx3 : x 3 = 0 := by simpa using h 3
    have hx4 : x 4 = 0 := by simpa using h 4
    have hx1 : x 1 = 0 ∨ x 0 + x 2 ^ 4 = 0 := by
      have hf : 4 * x 1 ^ 3 * (x 0 + x 2 ^ 4) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hf with h1a | h1b
      · rcases mul_eq_zero.mp h1a with h40 | hcube
        · norm_num at h40
        · exact Or.inl (eq_zero_of_pow_eq_zero hcube)
      · exact Or.inr h1b
    have hx2 : x 2 = 0 ∨ 2 * x 2 ^ 4 * x 0 + x 1 ^ 4 = 0 := by
      have hf : 4 * x 2 ^ 3 * (2 * x 2 ^ 4 * x 0 + x 1 ^ 4) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hf with h2a | h2b
      · rcases mul_eq_zero.mp h2a with h40 | hcube
        · norm_num at h40
        · exact Or.inl (eq_zero_of_pow_eq_zero hcube)
      · exact Or.inr h2b
    have hx012 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      rcases hx1 with h1z | h1e
      · rcases hx2 with h2z | h2e
        · have : 3 * x 0 ^ 2 = 0 := by rw [h1z, h2z] at h0; linear_combination h0
          have hx0 : x 0 = 0 :=
            eq_zero_of_pow_eq_zero (by linear_combination this / 3 : x 0 ^ 2 = 0)
          exact ⟨hx0, h1z, h2z⟩
        · have hx02 : x 2 ^ 4 * x 0 = 0 := by rw [h1z] at h2e; linear_combination h2e / 2
          rcases mul_eq_zero.mp hx02 with h2p | hx0
          · have h2z : x 2 = 0 := eq_zero_of_pow_eq_zero h2p
            have : 3 * x 0 ^ 2 = 0 := by rw [h1z, h2z] at h0; linear_combination h0
            exact ⟨eq_zero_of_pow_eq_zero (by linear_combination this / 3 : x 0 ^ 2 = 0),
              h1z, h2z⟩
          · rw [hx0, h1z] at h0
            have h2p : x 2 ^ 8 = 0 := by linear_combination h0
            exact ⟨hx0, h1z, eq_zero_of_pow_eq_zero h2p⟩
      · rcases hx2 with h2z | h2e
        · have hx0 : x 0 = 0 := by rw [h2z] at h1e; linear_combination h1e
          rw [hx0, h2z] at h0
          have h1z : x 1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination h0 : x 1 ^ 4 = 0)
          exact ⟨hx0, h1z, h2z⟩
        · have hsub : x 0 = -(x 2 ^ 4) := by linear_combination h1e
          have hx1p : x 1 ^ 4 = 2 * x 2 ^ 8 := by rw [hsub] at h2e; linear_combination h2e
          rw [hsub, hx1p] at h0
          have h2p : 6 * x 2 ^ 8 = 0 := by linear_combination h0
          have h2z : x 2 = 0 :=
            eq_zero_of_pow_eq_zero (by linear_combination h2p / 6 : x 2 ^ 8 = 0)
          have hx0 : x 0 = 0 := by rw [h2z] at hsub; simpa using hsub
          have h1z : x 1 = 0 :=
            eq_zero_of_pow_eq_zero (by rw [h2z] at hx1p; linear_combination hx1p : x 1 ^ 4 = 0)
          exact ⟨hx0, h1z, h2z⟩
    ext i; fin_cases i
    · exact hx012.1
    · exact hx012.2.1
    · exact hx012.2.2
    · exact hx3
    · exact hx4
  · rintro rfl i
    fin_cases i <;> simp

private theorem witness_k2_direct_z2_sq_orbifold_equiv :
    (iteratedGluedPoly k2Map k2Exp k2Leaves k2Add).IsNonDegenerateAtOrigin ∧
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin 5) ℂ) (w := iteratedGluedPoly k2Map k2Exp k2Leaves k2Add)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction (multiLeafQuadSignAction k2Leaves))
        (iteratedIsolatedQuadPoly k2Map k2Exp k2Leaves k2Add)))) :=
  let h := iterated_gluing_orbifold_equivalence k2_isLoop k2_leaves_inj k2_mem_leaves
    k2_valid k2_add_even k2_add_wt k2_pre_nd
  ⟨h.2.2.1, h.2.2.2.2.2⟩

end IteratedGluing

/-! ### 2. Section 6.2 Example (Lines 865–886) and Erratum Verification -/

section Example865

/-- Base choice map $\kappa_0 = ![0, 0, 0]$ for Example L865 ($2 \to 1$, $3 \to 1$, $1$ fixed). -/
def example865Map : Fin 3 → Fin 3 := ![0, 0, 0]

/-- Base exponents $a_0 = ![2, 2, 8]$ for Example L865. -/
def example865Exponents : Fin 3 → ℕ := ![2, 2, 8]

/-- Remainder polynomial $f_{\mathrm{add}} = X_1^4 X_2^4$ for Example L865. -/
noncomputable def example865Add : MvPolynomial (Fin 3) ℂ := X 1 ^ 4 * X 2 ^ 4

/-- Pre-glued polynomial $f = X_0^3 + X_1^4 X_0 + X_2^8 X_0 + X_1^4 X_2^4 + X_3^2$ of
Example L865. -/
noncomputable def example865PreGlued : MvPolynomial (Fin 4) ℂ :=
  preGluedPoly example865Map example865Exponents 1 example865Add

/-- Glued polynomial $\bar{f} = X_0^3 + X_1^2 X_0 + X_2^8 X_0 + X_1^2 X_2^4 + X_3^2 X_1$ of
Example L865 (correcting the printed typo $+ x_4^2 x_3$). -/
noncomputable def example865Glued : MvPolynomial (Fin 4) ℂ :=
  gluedPoly example865Map example865Exponents 1 example865Add

/-- Explicit polynomial expansion of `example865PreGlued`. -/
theorem example865PreGlued_eq :
    example865PreGlued =
      X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 := by
  rw [example865PreGlued, preGluedPoly_eq_rename_add_sq, unitChoicePoly_eq_sum, Fin.sum_univ_three,
    example865Map, example865Exponents, example865Add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), map_add, map_mul, map_pow, rename_X]
  change (X 0 ^ 2 * X 0 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 4 * X 2 ^ 4) + X 3 ^ 2 = _; ring

/-- Explicit polynomial expansion of `example865Glued`. -/
theorem example865Glued_eq :
    example865Glued =
      X 0 ^ 3 + X 1 ^ 2 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 2 * X 2 ^ 4 + X 3 ^ 2 * X 1 := by
  rw [example865Glued, gluedPoly_eq_rename_add_mul, unitChoicePoly_eq_sum, Fin.sum_univ_three,
    example865Map, example865Exponents, example865Add]
  let d₀ : Fin 3 →₀ ℕ := Finsupp.single 1 4 + Finsupp.single 2 4
  have hhalve : halveCoord (1 : Fin 3) ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 4 * X 2 ^ 4) =
      X 1 ^ 2 * X 2 ^ 4 := by
    have hmon : (X 1 : MvPolynomial (Fin 3) ℂ) ^ 4 * X 2 ^ 4 = monomial d₀ 1 := by
      dsimp only [d₀]
      rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
    rw [hmon, halveCoord_monomial]
    have hupd : d₀.update 1 (d₀ 1 / 2) = Finsupp.single 1 2 + Finsupp.single 2 4 := by
      ext i; fin_cases i <;> simp [d₀, Finsupp.update_apply]
    rw [hupd, ← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial,
      ← X_pow_eq_monomial]
  rw [hhalve]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_mul, map_pow, rename_X]
  change (X 0 ^ 2 * X 0 + X 1 ^ 2 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 2 * X 2 ^ 4) + X 3 ^ 2 * X 1 = _
  ring

private lemma example865PreGlued_isNonDegenerateAtOrigin :
    example865PreGlued.IsNonDegenerateAtOrigin := by
  rw [example865PreGlued_eq, isNonDegenerateAtOrigin_iff]; intro x
  have hp0 : eval x (pderiv 0 (X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 +
      X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 : MvPolynomial (Fin 4) ℂ)) =
      3 * x 0 ^ 2 + x 1 ^ 4 + x 2 ^ 8 := by simp [Derivation.leibniz_pow, nsmul_eq_mul]
  have hp1 : eval x (pderiv 1 (X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 +
      X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 : MvPolynomial (Fin 4) ℂ)) =
      4 * x 1 ^ 3 * (x 0 + x 2 ^ 4) := by simp [Derivation.leibniz_pow, nsmul_eq_mul]; ring
  have hp2 : eval x (pderiv 2 (X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 +
      X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 : MvPolynomial (Fin 4) ℂ)) =
      4 * x 2 ^ 3 * (2 * x 2 ^ 4 * x 0 + x 1 ^ 4) := by
    simp [Derivation.leibniz_pow, nsmul_eq_mul]; ring
  have hp3 : eval x (pderiv 3 (X 0 ^ 3 + X 1 ^ 4 * X 0 + X 2 ^ 8 * X 0 +
      X 1 ^ 4 * X 2 ^ 4 + X 3 ^ 2 : MvPolynomial (Fin 4) ℂ)) = 2 * x 3 := by
    simp [Derivation.leibniz_pow, nsmul_eq_mul]
  constructor
  · intro h
    have h0 := h 0; rw [hp0] at h0; have h1 := h 1; rw [hp1] at h1
    have h2 := h 2; rw [hp2] at h2; have h3 := h 3; rw [hp3] at h3
    have hx3 : x 3 = 0 := (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have h1' : x 1 = 0 ∨ x 0 + x 2 ^ 4 = 0 := (mul_eq_zero.mp h1).imp
      (fun hl ↦ eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hl).resolve_left (by norm_num))) id
    have h2' : x 2 = 0 ∨ 2 * x 2 ^ 4 * x 0 + x 1 ^ 4 = 0 := (mul_eq_zero.mp h2).imp
      (fun hl ↦ eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hl).resolve_left (by norm_num))) id
    have hxyz : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      rcases h1' with hx1 | hx02
      · rcases h2' with hx2 | h2eq
        · rw [hx1, hx2] at h0; norm_num at h0; exact ⟨h0, hx1, hx2⟩
        · rw [hx1] at h2eq h0
          have hx20 : x 2 ^ 4 * x 0 = 0 :=
            (mul_eq_zero.mp (show 2 * (x 2 ^ 4 * x 0) = 0 by linear_combination h2eq)).resolve_left
              two_ne_zero
          rcases mul_eq_zero.mp hx20 with hx2p | hx0
          · have hx2 : x 2 = 0 := eq_zero_of_pow_eq_zero hx2p
            rw [hx2] at h0; norm_num at h0; exact ⟨h0, hx1, hx2⟩
          · rw [hx0] at h0; norm_num at h0; exact ⟨hx0, hx1, h0⟩
      · rcases h2' with hx2 | h2eq
        · have hx0 : x 0 = 0 := by rw [hx2] at hx02; simpa using hx02
          rw [hx0, hx2] at h0; norm_num at h0; exact ⟨hx0, h0, hx2⟩
        · have hx0_eq : x 0 = -x 2 ^ 4 := eq_neg_of_add_eq_zero_left hx02
          have hx1_eq : x 1 ^ 4 = 2 * x 2 ^ 8 := by
            linear_combination h2eq - 2 * x 2 ^ 4 * hx0_eq
          have hx2_eq : 6 * x 2 ^ 8 = 0 := by
            linear_combination h0 - 3 * (x 0 - x 2 ^ 4) * hx0_eq - hx1_eq
          have hx2 : x 2 = 0 :=
            eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx2_eq).resolve_left (by norm_num))
          exact ⟨by rw [hx0_eq, hx2]; norm_num,
            eq_zero_of_pow_eq_zero (by rw [hx1_eq, hx2]; norm_num), hx2⟩
    funext i; fin_cases i
    exacts [hxyz.1, hxyz.2.1, hxyz.2.2, hx3]
  · rintro rfl i; fin_cases i
    · change eval 0 (pderiv 0 _) = 0; rw [hp0]; simp
    · change eval 0 (pderiv 1 _) = 0; rw [hp1]; simp
    · change eval 0 (pderiv 2 _) = 0; rw [hp2]; simp
    · change eval 0 (pderiv 3 _) = 0; rw [hp3]; simp

/-- **Example L865–886**: full verification of reduced weights `![1/3, 1/6, 1/12, 1/2]` for $f$ and
`![1/3, 1/3, 1/12, 1/3]` for $\bar{f}$, origin non-degeneracy of both $f$ and $\bar{f}$, and the
$\mathbb{Z}/2\mathbb{Z}$ crepant orbifold equivalence. -/
theorem example865_orbifold_equivalence :
    Matrix.rationalWeight
        (choiceExponentMatrix (isolatedQuadGraph example865Map)
          (preGluedExponents example865Exponents 1)) = ![1 / 3, 1 / 6, 1 / 12, 1 / 2] ∧
    Matrix.rationalWeight
        (choiceExponentMatrix (gluePoint example865Map 1)
          (Fin.lastCases 2 example865Exponents)) = ![1 / 3, 1 / 3, 1 / 12, 1 / 3] ∧
    example865PreGlued.IsNonDegenerateAtOrigin ∧
    example865Glued.IsNonDegenerateAtOrigin ∧
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin 4) ℂ) (w := example865Glued)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction (leafQuadSignAction (1 : Fin 3))) example865PreGlued))) := by
  have ht : (1 : Fin 3) ∈ leaves example865Map := by
    rw [mem_leaves_iff]; intro j; fin_cases j <;> decide
  have hloop : IsLoopWithBranches example865Map :=
    (isLoopWithBranches_iff example865Map).mpr fun i j ↦ by
      have hreach : ∀ k : Fin 3, SameComponent example865Map k 0 := fun k ↦ by
        rw [sameComponent_iff]; fin_cases k
        · exact ⟨0, 0, rfl⟩
        · exact ⟨1, 0, rfl⟩
        · exact ⟨1, 0, rfl⟩
      exact (hreach i).trans (hreach j).symm
  have ha₀ : ValidChoiceExponents example865Map example865Exponents :=
    validChoiceExponents_of_two_le fun j ↦ by fin_cases j <;> decide
  have hAdd_supp : example865Add.support ⊆ {Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4} := by
    have hmon : example865Add = monomial (Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4) 1 := by
      rw [example865Add, ← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial,
        ← X_pow_eq_monomial]
    rw [hmon]; exact support_monomial_subset
  have hAdd_even : ∀ d ∈ example865Add.support, Even (d 1) := fun d hd ↦ by
    rw [Finset.mem_singleton.mp (hAdd_supp hd)]
    simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq,
      Fin.reduceEq, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero]
    exact ⟨2, rfl⟩
  have hq0 : Matrix.rationalWeight
      (choiceExponentMatrix example865Map
        (Function.update example865Exponents 1 (2 * example865Exponents 1))) =
      ![1 / 3, 1 / 6, 1 / 12] := by
    symm
    refine eq_rationalWeight_choiceExponentMatrix _ (validChoiceExponents_leafDouble ha₀ 1)
      fun j ↦ ?_
    fin_cases j <;> simp [example865Map, example865Exponents] <;> norm_num
  have hAdd_wt : ∀ d ∈ example865Add.support,
      ∑ j : Fin 3, (d j : ℚ) *
        Matrix.rationalWeight
          (choiceExponentMatrix example865Map
            (Function.update example865Exponents 1 (2 * example865Exponents 1))) j = 1 := by
    intro d hd
    rw [Finset.mem_singleton.mp (hAdd_supp hd), hq0, Fin.sum_univ_three]; simp; norm_num
  have hmain := orbifold_equivalence_gluedPoly ht hloop ha₀ hAdd_even hAdd_wt
    example865PreGlued_isNonDegenerateAtOrigin
  refine ⟨?_, ?_, example865PreGlued_isNonDegenerateAtOrigin, hmain.1, hmain.2.2.2.2⟩
  · rw [preGlued_reducedWeights 1 ha₀, hq0]; funext i; fin_cases i <;> rfl
  · rw [hmain.2.2.1, hq0]
    let qv : Fin 3 → ℚ := ![1 / 3, 1 / 6, 1 / 12]
    change Fin.lastCases (motive := fun _ ↦ ℚ) (1 / 2 - qv 1)
      (Function.update qv 1 (2 * qv 1)) = ![1 / 3, 1 / 3, 1 / 12, 1 / 3]
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.lastCases (motive := fun _ ↦ ℚ) (1 / 2 - qv 1)
        (Function.update qv 1 (2 * qv 1)) (Fin.last 3) = ![1 / 3, 1 / 3, 1 / 12, 1 / 3] 3
      rw [Fin.lastCases_last]; simp [qv]; norm_num
    · rw [Fin.lastCases_castSucc]; fin_cases j <;> simp [qv]; norm_num

/-- **Erratum check for Example L865–886** (`arXiv:2405.17091v2`): the literal printed polynomial
$f_{\mathrm{typo}} = X_0^3 + X_1^2 X_0 + X_2^8 X_0 + X_1^2 X_2^4 + X_3^2 X_2$ (with $+ x_4^2 x_3$
instead of $+ x_4^2 x_2$) is NOT weighted homogeneous for any positive-degree weight tuple `(v, d)`
with reduced weights `![1/3, 1/3, 1/12, 1/3]` (under `![4, 4, 1, 4]` and degree `12`, the term
$X_3^2 X_2$ has weight $2 \cdot 4 + 1 = 9 \neq 12$). -/
theorem example865_paper_typo_not_weightedHomogeneous :
    let fBarTypo : MvPolynomial (Fin 4) ℂ :=
      X 0 ^ 3 + X 1 ^ 2 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 2 * X 2 ^ 4 + X 3 ^ 2 * X 2
    ¬ fBarTypo.IsWeightedHomogeneous ![4, 4, 1, 4] 12 ∧
    ∀ (v : Fin 4 → ℕ) (d : ℕ), 0 < d → reducedWeights v d = ![1 / 3, 1 / 3, 1 / 12, 1 / 3] →
      ¬ fBarTypo.IsWeightedHomogeneous v d := by
  intro fBarTypo
  have hmem : Finsupp.single (3 : Fin 4) 2 + Finsupp.single 2 1 ∈ fBarTypo.support := by
    rw [mem_support_iff]
    let m : Fin 4 →₀ ℕ := Finsupp.single 3 2 + Finsupp.single 2 1
    have hcoeff : fBarTypo.coeff m = 1 := by
      have hm0 : (X (0 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 3 =
          monomial (Finsupp.single 0 3) 1 := X_pow_eq_monomial
      have hm1 : (X (1 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 2 * X 0 =
          monomial (Finsupp.single 1 2 + Finsupp.single 0 1) 1 := by
        rw [monomial_add_single, ← X_pow_eq_monomial, pow_one]
      have hm2 : (X (2 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 8 * X 0 =
          monomial (Finsupp.single 2 8 + Finsupp.single 0 1) 1 := by
        rw [monomial_add_single, ← X_pow_eq_monomial, pow_one]
      have hm3 : (X (1 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 2 * X 2 ^ 4 =
          monomial (Finsupp.single 1 2 + Finsupp.single 2 4) 1 := by
        rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
      have hm4 : (X (3 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 2 * X 2 = monomial m 1 := by
        rw [monomial_add_single, ← X_pow_eq_monomial, pow_one]
      have hne0 : Finsupp.single (0 : Fin 4) 3 ≠ m := fun h ↦ by
        have := DFunLike.congr_fun h 3; simp [m] at this
      have hne1 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 0 1 ≠ m := fun h ↦ by
        have := DFunLike.congr_fun h 3; simp [m] at this
      have hne2 : Finsupp.single (2 : Fin 4) 8 + Finsupp.single 0 1 ≠ m := fun h ↦ by
        have := DFunLike.congr_fun h 3; simp [m] at this
      have hne3 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 4 ≠ m := fun h ↦ by
        have := DFunLike.congr_fun h 3; simp [m] at this
      have hadd : ∀ p q : MvPolynomial (Fin 4) ℂ, (p + q).coeff m = p.coeff m + q.coeff m :=
        fun _ _ ↦ rfl
      dsimp only [fBarTypo]
      rw [hm0, hm1, hm2, hm3, hm4, hadd, hadd, hadd, hadd, coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim), coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ (hne3 h).elim), coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      norm_num
    rw [hcoeff]; exact one_ne_zero
  have hgen : ∀ (v : Fin 4 → ℕ) (d : ℕ), 0 < d →
      reducedWeights v d = ![1 / 3, 1 / 3, 1 / 12, 1 / 3] →
      ¬ fBarTypo.IsWeightedHomogeneous v d := fun v d hd hred hwh ↦ by
    have hwt : 2 * v 3 + v 2 = d := by
      simpa [map_add, Finsupp.weight_single, smul_eq_mul] using hwh (mem_support_iff.mp hmem)
    have h2 : (v 2 : ℚ) / (d : ℚ) = 1 / 12 := by
      simpa [reducedWeights_apply] using congrFun hred 2
    have h3 : (v 3 : ℚ) / (d : ℚ) = 1 / 3 := by
      simpa [reducedWeights_apply] using congrFun hred 3
    have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
    have hwtQ : 2 * (v 3 : ℚ) + (v 2 : ℚ) = (d : ℚ) := by exact_mod_cast hwt
    have hv2 : (v 2 : ℚ) = (d : ℚ) / 12 := by field_simp at h2 ⊢; linarith
    have hv3 : (v 3 : ℚ) = (d : ℚ) / 3 := by field_simp at h3 ⊢; linarith
    linarith
  exact ⟨hgen ![4, 4, 1, 4] 12 (by decide) (by funext i; fin_cases i <;> norm_num), hgen⟩

end Example865

end Papers.arxiv_2405_17091
