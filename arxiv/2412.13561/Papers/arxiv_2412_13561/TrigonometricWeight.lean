module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.Trigonometric
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Extended Trigonometric Weight Function Properties and Theorem 2.9

Formalizes the Korepin properties of the extended trigonometric weight function
`W_trig` (Definition 2.8, eq. (16)) and Theorem 2.9 (`psiTrig_eq_W_trig`) of
Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.W_trigTopPoly`, `Papers.arxiv_2412_13561.W_trigTopPoly_eval`,
  `Papers.arxiv_2412_13561.W_trig_natDegree_le`, `Papers.arxiv_2412_13561.W_trig_perm_top`,
  `Papers.arxiv_2412_13561.W_trig_caseA_succ`, `Papers.arxiv_2412_13561.W_trig_caseA_zero`,
  `Papers.arxiv_2412_13561.W_trig_caseB`, `Papers.arxiv_2412_13561.W_trig_initCond`,
  `Papers.arxiv_2412_13561.W_trig_zero_initCond`, `Papers.arxiv_2412_13561.W_trig_topZero`,
  `Papers.arxiv_2412_13561.W_trig_zero_topZero`: Korepin properties of `W_trig`.
* `Papers.arxiv_2412_13561.psiTrig_eq_W_trig`: main trigonometric identity `psiTrig = W_trig`
  (Theorem 2.9).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

/-! ### 3. Properties of the extended trigonometric weight function `W_trig` -/

section WTrigProperties

private theorem trigLayerWeight_congr {K : Type*} [Field K] (q : K) {k1 k2 L1 L2 : ℕ}
    (hk : k1 = k2) (hL : L1 = L2)
    {u1 : Fin k1 → K} {u2 : Fin k2 → K} (hu : ∀ a b, a.1 = b.1 → u1 a = u2 b)
    {y1 : Fin L1 → K} {y2 : Fin L2 → K} (hy : ∀ i j, i.1 = j.1 → y1 i = y2 j)
    {p1 : Fin k1 → ℕ} {p2 : Fin k2 → ℕ} (hp : ∀ a b, a.1 = b.1 → p1 a = p2 b) :
    trigLayerWeight q u1 y1 p1 = trigLayerWeight q u2 y2 p2 := by
  subst hk; subst hL
  obtain rfl : u1 = u2 := funext fun a ↦ hu a a rfl
  obtain rfl : y1 = y2 := funext fun i ↦ hy i i rfl
  obtain rfl : p1 = p2 := funext fun a ↦ hp a a rfl
  rfl

private theorem dep_fin_eq {m : ℕ} {L : Fin m → ℕ} {α : Type*}
    (f : (p : Fin m) → Fin (L p) → α) {p₁ p₂ : Fin m} {a₁ : Fin (L p₁)} {a₂ : Fin (L p₂)}
    (hp : p₁ = p₂) (ha : a₁.1 = a₂.1) : f p₁ a₁ = f p₂ a₂ := by
  subst hp; exact congrArg (f p₁) (Fin.ext ha)

private theorem trigLayerWeight_zero {K : Type*} [Field K] (q : K) {L_p : ℕ}
    (u_p : Fin 0 → K) (y_p : Fin L_p → K) (pos : Fin 0 → ℕ) :
    trigLayerWeight q u_p y_p pos = 1 := by
  rw [trigLayerWeight_def]; simp

private theorem trigLayerWeight_one {K : Type*} [Field K] (q : K) {k_p L_p : ℕ}
    (hk : k_p = 1) (u_p : Fin k_p → K) (y_p : Fin L_p → K) (pos : Fin k_p → ℕ) :
    let a0 : Fin k_p := Fin.cast hk.symm 0
    trigLayerWeight q u_p y_p pos =
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a0), (u_p a0 - y_p i)) *
        ((1 - q) * u_p a0) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a0 < i.1 + 1), (u_p a0 - q * y_p i)) := by
  subst hk; rw [trigLayerWeight_def, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
  simp

private theorem prod_filter_fin_succ_lt {K : Type*} [CommMonoid K] {L' : ℕ} {p : ℕ}
    (hp : p ≤ L' + 1) (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < p), f i) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ j.1 + 1 < p), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ i.1 + 1 < p) =
      (Finset.univ.filter fun j : Fin L' ↦ j.1 + 1 < p).image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_image]
      constructor
      · intro h; omega
      · rintro ⟨j, _, hj⟩; exact absurd hj (Fin.castSucc_lt_last j).ne
    · simp [Fin.castSucc_inj]
  rw [him, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

private theorem prod_filter_fin_succ_gt {K : Type*} [CommMonoid K] {L' : ℕ} {p : ℕ}
    (hp : p ≤ L') (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ p < i.1 + 1), f i) =
      f (Fin.last L') *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ p < j.1 + 1), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ p < i.1 + 1) =
      insert (Fin.last L')
        ((Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_insert,
        true_or, iff_true]
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and, Finset.mem_insert,
        Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h' ↦ absurd h' (Fin.castSucc_lt_last j).ne) id⟩
  have hni : Fin.last L' ∉
      (Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro j _ h; exact (Fin.castSucc_lt_last j).ne h
  rw [him, Finset.prod_insert hni, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

/-- Polynomial in `v_top (Fin.last L')` representing `W_trig` over `[Field K]`, replacing only the
last top-layer inhomogeneity by `Polynomial.X` while keeping lower-layer terms and Vandermonde
ratios as scalar polynomials. -/
noncomputable def W_trigTopPoly {K : Type*} [Field K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) : Polynomial K :=
  let vPoly : Fin (L' + 1) → Polynomial K :=
    Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    Polynomial.C (∏ r : Fin m,
      trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
        (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
        (elemTildeI L_I L_II (L' + 1) I r)) *
    ((∏ a : Fin (k (Fin.last m)),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - vPoly i)) *
        Polynomial.C ((1 - q) * u (Fin.last m) (σ (Fin.last m) a)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
          (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - Polynomial.C q * vPoly i))) *
      Polynomial.C (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)),
        if a < b then
          (q * u (Fin.last m) (σ (Fin.last m) a) - u (Fin.last m) (σ (Fin.last m) b)) /
            (u (Fin.last m) (σ (Fin.last m) a) - u (Fin.last m) (σ (Fin.last m) b))
        else 1))

theorem W_trigTopPoly_def {K : Type*} [Field K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) :
    W_trigTopPoly q k L_I L_II L' u v_I v_II v_top I =
      let vPoly : Fin (L' + 1) → Polynomial K :=
        Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        Polynomial.C (∏ r : Fin m,
          trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
            (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
            (elemTildeI L_I L_II (L' + 1) I r)) *
        ((∏ a : Fin (k (Fin.last m)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
              i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
            (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - vPoly i)) *
            Polynomial.C ((1 - q) * u (Fin.last m) (σ (Fin.last m) a)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
                elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
              (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - Polynomial.C q * vPoly i))) *
          Polynomial.C (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)),
            if a < b then
              (q * u (Fin.last m) (σ (Fin.last m) a) - u (Fin.last m) (σ (Fin.last m) b)) /
                (u (Fin.last m) (σ (Fin.last m) a) - u (Fin.last m) (σ (Fin.last m) b))
            else 1)) := by rfl

@[simp]
theorem W_trigTopPoly_eval {K : Type*} [Field K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) (w : K) :
    (W_trigTopPoly q k L_I L_II L' u v_I v_II v_top I).eval w =
      W_trig q k L_I L_II (L' + 1) u v_I v_II (Function.update v_top (Fin.last L') w) I := by
  rw [W_trigTopPoly_def, W_trig_def]
  dsimp only
  change Polynomial.evalRingHom w _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_mul, map_prod (Polynomial.evalRingHom w)]
  simp only [trigLayerWeight_def, Function.comp_apply]
  refine congrArg₂ (· * ·) (by simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C])
    (congrArg₂ (· * ·) ?_ (by simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]))
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, map_prod (Polynomial.evalRingHom w), map_prod (Polynomial.evalRingHom w)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    by_cases hi : i = Fin.last L' <;> simp [hi]
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_C]
    by_cases hi : i = Fin.last L' <;> simp [hi]

/-- Case A degree bound for `W_trig` in the last top-layer inhomogeneity `v_top (Fin.last L')`
(Proposition 2.7 (1)). -/
theorem W_trig_natDegree_le {K : Type*} [Field K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (W_trigTopPoly q k L_I L_II L' u v_I v_II v_top I).natDegree ≤ k (Fin.last m) - 1 := by
  have hkpos := k_last_pos_of_mem hI hmem
  let aLast : Fin (k (Fin.last m)) := ⟨k (Fin.last m) - 1, by omega⟩
  have haLast_eq : elemI I (Fin.last m) aLast = topRightCoord L_I (L' + 1) :=
    elemI_last_eq_topRightCoord hI hmem (by simp [aLast]; omega)
  rw [W_trigTopPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hfac : ∀ a : Fin (k (Fin.last m)),
      ((∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
          (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) -
            Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X i)) *
        Polynomial.C ((1 - q) * u (Fin.last m) (σ (Fin.last m) a)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
          (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) -
            Polynomial.C q * Function.update (Polynomial.C ∘ v_top) (Fin.last L')
              Polynomial.X i))).natDegree ≤ if a = aLast then 0 else 1 := by
    intro a
    have hmem_hat := elemI_last_mem_hatI hI a
    have hpos_le : elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) ≤ L' + 1 := by
      rw [topRightCoord_def] at hmem_hat
      rw [leftOffset_last] at hmem_hat ⊢
      omega
    have hdeg1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) -
          Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X i)).natDegree ≤
          0 := by
      refine (Polynomial.natDegree_prod_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hne : i ≠ Fin.last L' := fun h ↦ by subst h; simp only [Fin.val_last] at hi'; omega
      rw [Function.update_of_ne hne, Function.comp_apply,
        ← Polynomial.C_sub, Polynomial.natDegree_C]
    have hdeg12 : ((∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) -
          Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X i)) *
        Polynomial.C ((1 - q) * u (Fin.last m) (σ (Fin.last m) a))).natDegree ≤ 0 :=
      (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, add_zero]; exact hdeg1)
    refine (Polynomial.natDegree_mul_le).trans ?_
    by_cases ha : a = aLast
    · subst ha; rw [ite_eq_left rfl]
      have hemp : (Finset.univ.filter fun i : Fin (L' + 1) ↦
          elemI I (Fin.last m) aLast - leftOffset L_I (Fin.last m) < i.1 + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _; rw [haLast_eq, topRightCoord_def, leftOffset_last]; have := i.2; omega
      rw [hemp, Finset.prod_empty, Polynomial.natDegree_one, add_zero]
      exact hdeg12
    · rw [ite_eq_right ha]
      have hdeg2' : (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
          (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - Polynomial.C q *
            Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X i)).natDegree ≤
            1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have hdeg2 : ∀ i : Fin (L' + 1),
            (Polynomial.C (u (Fin.last m) (σ (Fin.last m) a)) - Polynomial.C q *
              Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X i).natDegree ≤
              if i = Fin.last L' then 1 else 0 := fun i ↦ by
          by_cases hi : i = Fin.last L'
          · subst hi; rw [ite_eq_left rfl, Function.update_self]
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
                ((Polynomial.natDegree_mul_le).trans (by
                  rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
          · rw [ite_eq_right hi, Function.update_of_ne hi, Function.comp_apply, ← Polynomial.C_mul,
              ← Polynomial.C_sub, Polynomial.natDegree_C]
        refine (Finset.sum_le_sum fun i _ ↦ hdeg2 i).trans ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ Nat.zero_le _)).trans ?_
        simp
      omega
  refine (Finset.sum_le_sum fun a _ ↦ hfac a).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter fun a : Fin (k (Fin.last m)) ↦ a ≠ aLast) =
      Finset.univ.erase aLast := by
    ext a; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ aLast), Finset.card_fin]

/-- Permutation symmetry of `W_trig` in `u (Fin.last m)`. -/
theorem W_trig_perm_top {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (τ : Equiv.Perm (Fin (k (Fin.last m)))) :
    W_trig q k L_I L_II L_top (Function.update u (Fin.last m) (u (Fin.last m) ∘ τ))
        v_I v_II v_top I =
      W_trig q k L_I L_II L_top u v_I v_II v_top I := by
  let e : ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) ≃
      ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :=
    { toFun := fun σ ↦ Function.update σ (Fin.last m) (τ⁻¹ * σ (Fin.last m))
      invFun := fun σ ↦ Function.update σ (Fin.last m) (τ * σ (Fin.last m))
      left_inv := fun σ ↦ by
        ext p; by_cases hp : p = Fin.last m
        · subst hp; simp
        · simp [hp]
      right_inv := fun σ ↦ by
        ext p; by_cases hp : p = Fin.last m
        · subst hp; simp
        · simp [hp] }
  rw [W_trig_def, W_trig_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : ∀ p : Fin (m + 1),
      Function.update u (Fin.last m) (u (Fin.last m) ∘ τ) p ∘ (e σ) p = u p ∘ σ p := fun p ↦ by
    by_cases hp : p = Fin.last m
    · subst hp; ext a; simp [e]
    · simp [e, hp]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hcomp r.castSucc, hcomp r.succ]
  · rw [hcomp (Fin.last m)]

/-- Case B rightmost-column freezing for `W_trig` (Proposition 2.7 (4)). -/
theorem W_trig_caseB {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    W_trig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
        W_trig q k L_I L_II L' u v_I v_II (Fin.init v_top) (caseBLabel L_I (L' + 1) I) := by
  rw [W_trig_def, W_trig_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hlow : (∏ r : Fin m,
      trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
        (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
        (elemTildeI L_I L_II (L' + 1) I r)) =
      ∏ r : Fin m,
        trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
          (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
          (elemTildeI L_I L_II L' (caseBLabel L_I (L' + 1) I) r) :=
    Finset.prod_congr rfl fun r _ ↦ congrArg (trigLayerWeight q _ _) (funext fun a ↦ by
      simpa using (elemTildeI_caseBLabel (Nat.succ_pos L') hI hnot r a).symm)
  have htop : trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) v_top
        (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) =
      (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
        trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) (Fin.init v_top)
          (fun a ↦ elemI (caseBLabel L_I (L' + 1) I) (Fin.last m) a -
            leftOffset L_I (Fin.last m)) := by
    rw [trigLayerWeight_def, trigLayerWeight_def]
    have hpos_le : ∀ a : Fin (k (Fin.last m)),
        elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) ≤ L' := fun a ↦ by
      have hlt := lt_topRightCoord_of_mem_I_last hI hnot (elemI_mem hI (Fin.last m) a)
      rw [topRightCoord_def] at hlt
      rw [leftOffset_last]
      omega
    have hprod : (∏ a : Fin (k (Fin.last m)),
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
          (u (Fin.last m) (σ (Fin.last m) a) - v_top i)) *
          ((1 - q) * u (Fin.last m) (σ (Fin.last m) a)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
              elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
            (u (Fin.last m) (σ (Fin.last m) a) - q * v_top i))) =
        (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
          (∏ a : Fin (k (Fin.last m)),
            (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦
                i.1 + 1 < elemI (caseBLabel L_I (L' + 1) I) (Fin.last m) a -
                  leftOffset L_I (Fin.last m)),
              (u (Fin.last m) (σ (Fin.last m) a) - Fin.init v_top i)) *
              ((1 - q) * u (Fin.last m) (σ (Fin.last m) a)) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦
                  elemI (caseBLabel L_I (L' + 1) I) (Fin.last m) a -
                    leftOffset L_I (Fin.last m) < i.1 + 1),
                (u (Fin.last m) (σ (Fin.last m) a) - q * Fin.init v_top i))) := by
      have hperm_prod : (∏ a : Fin (k (Fin.last m)),
          (u (Fin.last m) (σ (Fin.last m) a) - q * v_top (Fin.last L'))) =
          ∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L')) :=
        Equiv.prod_comp (σ (Fin.last m)) (fun a ↦ u (Fin.last m) a - q * v_top (Fin.last L'))
      rw [← hperm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [prod_filter_fin_succ_lt ((hpos_le a).trans (Nat.le_succ L')),
        prod_filter_fin_succ_gt (hpos_le a), elemI_caseBLabel_last]
      simp only [Fin.init_def]
      ring
    simp only [Function.comp_apply]
    rw [hprod]; ring
  rw [hlow, htop]; ring

/-- Initial-condition reduction for `W_trig` with `m = m' + 1` layers (Proposition 2.7 (5)). -/
theorem W_trig_initCond {K : Type*} [Field K] {m' : ℕ} (q : K) (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) = 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (u : (p : Fin (m' + 2)) → Fin (k p) → K)
    (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    W_trig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (1 - q) * u (Fin.last (m' + 1)) a0 *
        (∏ j : Fin L', (u (Fin.last (m' + 1)) a0 - v_top j.castSucc)) *
        W_trig q (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
          (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
          (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
          (mergedVarFin (v_I (Fin.last m')) (fun _ : Fin 1 ↦ u (Fin.last (m' + 1)) a0)
            (v_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) := by
  dsimp only
  let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
  have ha0_eq : ∀ a : Fin (k (Fin.last (m' + 1))), a = a0 := fun a ↦
    Fin.ext (by have := a.2; simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  let e : ((p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) ≃
      ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) :=
    { toFun := fun σ' ↦ Fin.lastCases 1 fun r ↦
        (Equiv.permCongr (Fin.castOrderIso (initK_apply k r)).toEquiv) (σ' r)
      invFun := fun σ r ↦
        (Equiv.permCongr (Fin.castOrderIso (initK_apply k r).symm).toEquiv) (σ r.castSucc)
      left_inv := fun σ' ↦ funext fun r ↦ by
        simp only [Fin.lastCases_castSucc]; ext a; simp
      right_inv := fun σ ↦ funext (Fin.lastCases (by
        ext a; have := (σ (Fin.last (m' + 1)) a).2; have := a.2; simp; omega)
        (fun r ↦ by simp only [Fin.lastCases_castSucc]; ext a; simp)) }
  rw [W_trig_def, W_trig_def, ← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have he_val : ∀ (r : Fin (m' + 1)) (p : Fin (m' + 2)) (_ : p = r.castSucc)
      (a : Fin (k p)) (b : Fin (initK k r)), a.1 = b.1 → (e σ' p a).1 = (σ' r b).1 := by
    rintro r _ rfl a b hab
    simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.permCongr_apply]
    have harg : (Fin.castOrderIso (initK_apply k r)).toEquiv.symm a = b := Fin.ext hab
    change ((Fin.castOrderIso (initK_apply k r)).toEquiv (σ' r _)).1 = (σ' r b).1
    rw [harg]; rfl
  have htop : trigLayerWeight q (u (Fin.last (m' + 1)) ∘ (e σ') (Fin.last (m' + 1))) v_top
        (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) =
      (1 - q) * u (Fin.last (m' + 1)) a0 *
        (∏ j : Fin L', (u (Fin.last (m' + 1)) a0 - v_top j.castSucc)) := by
    rw [trigLayerWeight_one q hk]
    have hpos : elemI I (Fin.last (m' + 1)) a0 - leftOffset L_I (Fin.last (m' + 1)) = L' + 1 := by
      rw [elemI_last_eq_topRightCoord hI hmem (by simp [a0, hk]), topRightCoord_def,
        leftOffset_last]
      omega
    have hev : (e σ') (Fin.last (m' + 1)) a0 = a0 := ha0_eq _
    have hemp : (Finset.univ.filter fun i : Fin (L' + 1) ↦ L' + 1 < i.1 + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; have := i.2; omega
    have hfull : (Finset.univ.filter fun i : Fin (L' + 1) ↦ i.1 + 1 < L' + 1) =
        Finset.univ.image Fin.castSucc := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp
    simp only [Function.comp_apply]
    rw [hpos, hev, hemp, Finset.prod_empty, mul_one, hfull,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]
    ring
  rw [Fin.prod_univ_castSucc]
  have hlow_init : (∏ q' : Fin m',
      trigLayerWeight q (u q'.castSucc.castSucc ∘ (e σ') q'.castSucc.castSucc)
        (mergedVarFin (v_I q'.castSucc) (u q'.castSucc.succ ∘ (e σ') q'.castSucc.succ)
          (v_II q'.castSucc))
        (elemTildeI L_I L_II (L' + 1) I q'.castSucc)) =
      ∏ q' : Fin m',
        trigLayerWeight q ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) q'.castSucc ∘
            σ' q'.castSucc)
          (mergedVarFin ((fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j)) q')
            ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) q'.succ ∘ σ' q'.succ)
            ((fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j)) q'))
          (elemTildeI (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (initCondLabel L_I (L' + 1) I) q') := by
    refine Finset.prod_congr rfl fun q' _ ↦ ?_
    refine trigLayerWeight_congr q (initK_apply k q'.castSucc).symm
      (by simp [initL_I_apply, initL_II_apply, initK_apply, Fin.castSucc_succ]) ?_ ?_ ?_
    · intro a b hab
      exact dep_fin_eq u rfl (he_val q'.castSucc q'.castSucc.castSucc rfl a b hab)
    · intro i j hij
      simp only [Function.comp_apply, mergedVarFin_def, initL_I_apply, initK_apply,
        Fin.castSucc_succ, hij]
      split_ifs
      · exact congrArg (v_I q'.castSucc) (Fin.ext rfl)
      · exact dep_fin_eq u (Fin.castSucc_succ q').symm
          (he_val q'.succ q'.castSucc.succ (Fin.castSucc_succ q').symm _ _ rfl)
      · exact congrArg (v_II q'.castSucc) (Fin.ext rfl)
    · intro a b hab
      exact (elemTildeI_initCondLabel (Nat.succ_pos L') hI hk hmem q' hab.symm).symm
  have hlow_last : trigLayerWeight q (u (Fin.last m').castSucc ∘ (e σ') (Fin.last m').castSucc)
        (mergedVarFin (v_I (Fin.last m'))
          (u (Fin.last m').succ ∘ (e σ') (Fin.last m').succ) (v_II (Fin.last m')))
        (elemTildeI L_I L_II (L' + 1) I (Fin.last m')) =
      trigLayerWeight q
        ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) (Fin.last m') ∘
          σ' (Fin.last m'))
        (mergedVarFin (v_I (Fin.last m')) (fun _ : Fin 1 ↦ u (Fin.last (m' + 1)) a0)
          (v_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
        (fun a ↦ elemI (initCondLabel L_I (L' + 1) I) (Fin.last m') a -
          leftOffset (initL_I L_I) (Fin.last m')) := by
    refine trigLayerWeight_congr q (initK_apply k (Fin.last m')).symm
      (by rw [initL_top_def, Fin.succ_last, hk]) ?_ ?_ ?_
    · intro a b hab
      exact dep_fin_eq u rfl (he_val (Fin.last m') (Fin.last m').castSucc rfl a b hab)
    · intro i j hij
      have hkl : k (Fin.last m').succ = 1 := by rw [Fin.succ_last, hk]
      simp only [Function.comp_apply, mergedVarFin_def, Fin.val_cast]
      by_cases h1 : i.1 < L_I (Fin.last m')
      · have h1' : j.1 < L_I (Fin.last m') := by omega
        simp only [h1, h1', ↓reduceDIte]
        exact congrArg (v_I (Fin.last m')) (Fin.ext hij)
      · by_cases h2 : i.1 < L_I (Fin.last m') + k (Fin.last m').succ
        · have h1' : ¬ j.1 < L_I (Fin.last m') := by omega
          have h2' : j.1 < L_I (Fin.last m') + 1 := by omega
          simp only [h1, h2, h1', h2', ↓reduceDIte]
          exact dep_fin_eq u (Fin.succ_last m') (by
            have hlt : ((e σ') (Fin.last m').succ ⟨i.1 - L_I (Fin.last m'), by omega⟩).1 <
                k (Fin.last m').succ := Fin.isLt _
            change _ = a0.1
            have : a0.1 = 0 := rfl
            omega)
        · have h1' : ¬ j.1 < L_I (Fin.last m') := by omega
          have h2' : ¬ j.1 < L_I (Fin.last m') + 1 := by omega
          simp only [h1, h2, h1', h2', ↓reduceDIte]
          exact congrArg (v_II (Fin.last m')) (Fin.ext (by dsimp; omega))
    · intro a b hab
      rw [elemI_initCondLabel_last (by omega : 1 ≤ L' + 1) hI hk hmem hab.symm]
      omega
  rw [htop, hlow_init, hlow_last]; ring

/-- Initial-condition evaluation for `W_trig` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem W_trig_zero_initCond {K : Type*} [Field K] (q : K) (k : Fin 1 → ℕ) (hk : k 0 = 1)
    (L' : ℕ) (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin (L' + 1) → K)
    (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    W_trig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
      (1 - q) * u 0 a0 * ∏ j : Fin L', (u 0 a0 - v_top j.castSucc) := by
  dsimp only
  let a0 : Fin (k 0) := Fin.cast hk.symm 0
  have ha0_eq : ∀ a : Fin (k 0), a = a0 := fun a ↦
    Fin.ext (by have := a.2; simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  rw [W_trig_def]
  rw [Finset.sum_eq_single (fun _ ↦ 1) (fun σ _ hne ↦ by
      exfalso; apply hne; ext p a; obtain rfl : p = 0 := Fin.eq_zero p
      have := a.2; have := (σ 0 a).2; simp; omega) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Fin.prod_univ_zero, one_mul, Fin.last_zero, trigLayerWeight_one q hk]
  have hmem' : topRightCoord (fun r : Fin 0 ↦ Fin.elim0 r) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hpos : elemI I 0 a0 - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0 = L' + 1 := by
    change elemI I (Fin.last 0) a0 - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) (Fin.last 0) = L' + 1
    rw [elemI_last_eq_topRightCoord hI hmem' (by dsimp [a0]; simp [hk]), topRightCoord_def,
      leftOffset_last, Fin.sum_univ_zero]; omega
  have hemp : (Finset.univ.filter fun i : Fin (L' + 1) ↦ L' + 1 < i.1 + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _; have := i.2; omega
  have hfull : (Finset.univ.filter fun i : Fin (L' + 1) ↦ i.1 + 1 < L' + 1) =
      Finset.univ.image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  rw [hpos, hemp, Finset.prod_empty, mul_one, hfull,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]
  ring

/-- Empty-top-layer reduction for `W_trig` with `m = m' + 1` layers and `L_top = 0`. -/
theorem W_trig_topZero {K : Type*} [Field K] {m' : ℕ} (q : K) (k : Fin (m' + 2) → ℕ)
    (L_I L_II : Fin (m' + 1) → ℕ) (u : (p : Fin (m' + 2)) → Fin (k p) → K)
    (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
    (v_top : Fin 0 → K) (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    W_trig q k L_I L_II 0 u v_I v_II v_top I =
      W_trig q (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
        (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
        (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
        (mergedVarFin (v_I (Fin.last m')) Fin.elim0 (v_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) := by
  have hk : k (Fin.last (m' + 1)) = 0 := (eq_empty_of_L_top_zero hI rfl).2
  let e : ((p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) ≃
      ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) :=
    { toFun := fun σ' ↦ Fin.lastCases 1 fun r ↦
        (Equiv.permCongr (Fin.castOrderIso (initK_apply k r)).toEquiv) (σ' r)
      invFun := fun σ r ↦
        (Equiv.permCongr (Fin.castOrderIso (initK_apply k r).symm).toEquiv) (σ r.castSucc)
      left_inv := fun σ' ↦ funext fun r ↦ by
        simp only [Fin.lastCases_castSucc]; ext a; simp
      right_inv := fun σ ↦ funext (Fin.lastCases (by
        ext a; exact absurd a.2 (by omega))
        (fun r ↦ by simp only [Fin.lastCases_castSucc]; ext a; simp)) }
  rw [W_trig_def, W_trig_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have he_val : ∀ (r : Fin (m' + 1)) (p : Fin (m' + 2)) (_ : p = r.castSucc)
      (a : Fin (k p)) (b : Fin (initK k r)), a.1 = b.1 → (e σ' p a).1 = (σ' r b).1 := by
    rintro r _ rfl a b hab
    simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.permCongr_apply]
    have harg : (Fin.castOrderIso (initK_apply k r)).toEquiv.symm a = b := Fin.ext hab
    change ((Fin.castOrderIso (initK_apply k r)).toEquiv (σ' r _)).1 = (σ' r b).1
    rw [harg]; rfl
  have htop : trigLayerWeight q (u (Fin.last (m' + 1)) ∘ (e σ') (Fin.last (m' + 1))) v_top
        (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) = 1 := by
    have huniv : (Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a _ ↦ absurd a.2 (by omega)
    rw [trigLayerWeight_def, huniv, Finset.prod_empty, Finset.prod_empty, mul_one]
  rw [htop, mul_one, Fin.prod_univ_castSucc]
  have hlow_init : (∏ q' : Fin m',
      trigLayerWeight q (u q'.castSucc.castSucc ∘ (e σ') q'.castSucc.castSucc)
        (mergedVarFin (v_I q'.castSucc) (u q'.castSucc.succ ∘ (e σ') q'.castSucc.succ)
          (v_II q'.castSucc))
        (elemTildeI L_I L_II 0 I q'.castSucc)) =
      ∏ q' : Fin m',
        trigLayerWeight q ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) q'.castSucc ∘
            σ' q'.castSucc)
          (mergedVarFin ((fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j)) q')
            ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) q'.succ ∘ σ' q'.succ)
            ((fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j)) q'))
          (elemTildeI (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
            (topZeroLabel I) q') := by
    refine Finset.prod_congr rfl fun q' _ ↦ ?_
    refine trigLayerWeight_congr q (initK_apply k q'.castSucc).symm
      (by simp [initL_I_apply, initL_II_apply, initK_apply, Fin.castSucc_succ]) ?_ ?_ ?_
    · intro a b hab
      exact dep_fin_eq u rfl (he_val q'.castSucc q'.castSucc.castSucc rfl a b hab)
    · intro i j hij
      simp only [Function.comp_apply, mergedVarFin_def, initL_I_apply, initK_apply,
        Fin.castSucc_succ, hij]
      split_ifs
      · exact congrArg (v_I q'.castSucc) (Fin.ext rfl)
      · exact dep_fin_eq u (Fin.castSucc_succ q').symm
          (he_val q'.succ q'.castSucc.succ (Fin.castSucc_succ q').symm _ _ rfl)
      · exact congrArg (v_II q'.castSucc) (Fin.ext rfl)
    · intro a b hab
      exact (elemTildeI_topZeroLabel L_I L_II I q' hab.symm).symm
  have hlow_last : trigLayerWeight q (u (Fin.last m').castSucc ∘ (e σ') (Fin.last m').castSucc)
        (mergedVarFin (v_I (Fin.last m'))
          (u (Fin.last m').succ ∘ (e σ') (Fin.last m').succ) (v_II (Fin.last m')))
        (elemTildeI L_I L_II 0 I (Fin.last m')) =
      trigLayerWeight q
        ((fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a)) (Fin.last m') ∘
          σ' (Fin.last m'))
        (mergedVarFin (v_I (Fin.last m')) Fin.elim0 (v_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (fun a ↦ elemI (topZeroLabel I) (Fin.last m') a -
          leftOffset (initL_I L_I) (Fin.last m')) := by
    refine trigLayerWeight_congr q (initK_apply k (Fin.last m')).symm
      (by rw [topZeroL_top_def, Fin.succ_last, hk, add_zero]) ?_ ?_ ?_
    · intro a b hab
      exact dep_fin_eq u rfl (he_val (Fin.last m') (Fin.last m').castSucc rfl a b hab)
    · intro i j hij
      have hkr : k (Fin.last m').succ = 0 := by rw [Fin.succ_last]; exact hk
      simp only [Function.comp_apply, mergedVarFin_def, Fin.val_cast]
      by_cases h1 : i.1 < L_I (Fin.last m')
      · have h1' : j.1 < L_I (Fin.last m') := by omega
        simp only [h1, h1', ↓reduceDIte]
        exact congrArg (v_I (Fin.last m')) (Fin.ext hij)
      · have h2 : ¬ i.1 < L_I (Fin.last m') + k (Fin.last m').succ := by omega
        have h1' : ¬ j.1 < L_I (Fin.last m') := by omega
        have h2' : ¬ j.1 < L_I (Fin.last m') + 0 := by omega
        simp only [h1, h2, h1', h2', ↓reduceDIte]
        exact congrArg (v_II (Fin.last m')) (Fin.ext (by dsimp; omega))
    · intro a b hab
      rw [elemI_topZeroLabel_last hI hab.symm]
      omega
  rw [hlow_init, hlow_last]

/-- Empty-top-layer evaluation for `W_trig` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem W_trig_zero_topZero {K : Type*} [Field K] (q : K) (k : Fin 1 → ℕ)
    (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin 0 → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 I) :
    W_trig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I = 1 := by
  have hk : k 0 = 0 := (eq_empty_of_L_top_zero hI rfl).2
  rw [W_trig_def]
  rw [Finset.sum_eq_single (fun _ ↦ 1) (fun σ _ hne ↦ by
      exfalso; apply hne; ext p a; obtain rfl : p = 0 := Fin.eq_zero p
      exact absurd a.2 (by omega))
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have huniv : (Finset.univ : Finset (Fin (k 0))) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun a _ ↦ absurd a.2 (by omega)
  rw [Fin.prod_univ_zero, one_mul, Fin.last_zero, trigLayerWeight_def,
    huniv, Finset.prod_empty, Finset.prod_empty, mul_one]

private theorem permExtendLast_injective {k' : ℕ} :
    Function.Injective (permExtendLast (k' := k')) := fun τ₁ τ₂ h ↦
  Equiv.ext fun j ↦ Fin.castSucc_injective _ (by
    simpa [permExtendLast_castSucc] using
      congrArg (fun f : Equiv.Perm (Fin (k' + 1)) ↦ f j.castSucc) h)

private theorem trigLayerWeight_top_caseA_zero {K : Type*} [Field K] (q : K) (hq : q ≠ 0)
    {k' L' : ℕ} (zM : Fin (k' + 1) → K) (v_top : Fin (L' + 1) → K)
    (pos : Fin (k' + 1) → ℕ) (hpos_lt : ∀ a : Fin k', pos a.castSucc ≤ L')
    (hv : v_top (Fin.last L') = q⁻¹ * zM (Fin.last k'))
    (σ_M : Equiv.Perm (Fin (k' + 1))) (hne : σ_M (Fin.last k') ≠ Fin.last k') :
    trigLayerWeight q (zM ∘ σ_M) v_top pos = 0 := by
  have hex : ∃ a' : Fin k', σ_M a'.castSucc = Fin.last k' := by
    obtain ⟨a, ha⟩ := σ_M.surjective (Fin.last k')
    cases a using Fin.lastCases with
    | last => exact absurd ha hne
    | cast a' => exact ⟨a', ha⟩
  rcases hex with ⟨a', ha'⟩
  rw [trigLayerWeight_def]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a'.castSucc) ?_) _
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_filter.mpr
    ⟨Finset.mem_univ (Fin.last L'), by simp only [Fin.val_last]; have := hpos_lt a'; omega⟩) ?_)
  simp [ha', hv, mul_inv_cancel_left₀ hq]

private theorem trigLayerWeight_top_caseA_succ {K : Type*} [Field K] (q : K)
    {k' L' : ℕ} (zM : Fin (k' + 1) → K) (hz : Function.Injective zM)
    (v_top : Fin (L' + 1) → K) (pos : Fin (k' + 1) → ℕ)
    (hpos_last : pos (Fin.last k') = L' + 1) (hpos_lt : ∀ a : Fin k', pos a.castSucc ≤ L')
    (hvan : ∀ a : Fin k', zM a.castSucc - q * v_top (Fin.last L') =
      zM a.castSucc - zM (Fin.last k'))
    (σ_M : Equiv.Perm (Fin (k' + 1))) (hσ : σ_M (Fin.last k') = Fin.last k') :
    let σ'_M : Equiv.Perm (Fin k') := permRestrictLast σ_M hσ
    trigLayerWeight q (zM ∘ σ_M) v_top pos =
      (1 - q) * zM (Fin.last k') *
        (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
        trigLayerWeight q (zM ∘ Fin.castSucc ∘ σ'_M) (Fin.init v_top) (pos ∘ Fin.castSucc) := by
  dsimp only
  let σ'_M : Equiv.Perm (Fin k') := permRestrictLast σ_M hσ
  have hσ_cast : ∀ a : Fin k', σ_M a.castSucc = (σ'_M a).castSucc := fun a ↦
    (permRestrictLast_castSucc σ_M hσ a).symm
  rw [trigLayerWeight_def, trigLayerWeight_def, Fin.prod_univ_castSucc]
  have hlast_i1 : (Finset.univ.filter fun i : Fin (L' + 1) ↦
      i.1 + 1 < pos (Fin.last k')) = Finset.univ.image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hpos_last]
    · simp [hpos_last]
  have hlast_i2 : (Finset.univ.filter fun i : Fin (L' + 1) ↦
      pos (Fin.last k') < i.1 + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _; rw [hpos_last]; have := i.2; omega
  have hlast_fac :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos (Fin.last k')),
          (zM (σ_M (Fin.last k')) - v_top i)) *
        ((1 - q) * zM (σ_M (Fin.last k'))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos (Fin.last k') < i.1 + 1),
          (zM (σ_M (Fin.last k')) - q * v_top i)) =
      (1 - q) * zM (Fin.last k') * ∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc) := by
    rw [hσ, hlast_i1, hlast_i2, Finset.prod_empty, mul_one,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]
    ring
  have hmain_fac :
      (∏ a : Fin k',
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a.castSucc),
            (zM (σ_M a.castSucc) - v_top i)) *
          ((1 - q) * zM (σ_M a.castSucc)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos a.castSucc < i.1 + 1),
            (zM (σ_M a.castSucc) - q * v_top i))) =
      (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) *
        ∏ a : Fin k',
          (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ i.1 + 1 < (pos ∘ Fin.castSucc) a),
              (zM (σ'_M a).castSucc - Fin.init v_top i)) *
            ((1 - q) * zM (σ'_M a).castSucc) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ (pos ∘ Fin.castSucc) a < i.1 + 1),
              (zM (σ'_M a).castSucc - q * Fin.init v_top i)) := by
    have hperm1 : (∏ a : Fin k', (zM (σ'_M a).castSucc - zM (Fin.last k'))) =
        ∏ a : Fin k', (zM a.castSucc - zM (Fin.last k')) :=
      Equiv.prod_comp σ'_M (fun x ↦ zM x.castSucc - zM (Fin.last k'))
    rw [← hperm1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hσ_cast a, prod_filter_fin_succ_lt ((hpos_lt a).trans (Nat.le_succ L')),
      prod_filter_fin_succ_gt (hpos_lt a), hvan (σ'_M a)]
    simp only [Fin.init_def, Function.comp_apply]
    ring
  have hvand :
      (∏ a : Fin (k' + 1), ∏ b : Fin (k' + 1),
        if a < b then (q * zM (σ_M a) - zM (σ_M b)) / (zM (σ_M a) - zM (σ_M b)) else 1) =
      (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k')) /
          (zM a.castSucc - zM (Fin.last k'))) *
        ∏ a : Fin k', ∏ b : Fin k',
          if a < b then
            (q * zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) /
              (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc)
          else 1 := by
    rw [Fin.prod_univ_castSucc]
    have hv_last : (∏ b : Fin (k' + 1),
        if Fin.last k' < b then
          (q * zM (σ_M (Fin.last k')) - zM (σ_M b)) /
            (zM (σ_M (Fin.last k')) - zM (σ_M b))
        else 1) = 1 :=
      Finset.prod_eq_one fun b _ ↦ ite_eq_right (not_lt_of_ge (Fin.le_last b))
    rw [hv_last, mul_one]
    have hsplit : ∀ a : Fin k',
        (∏ b : Fin (k' + 1),
          if a.castSucc < b then
            (q * zM (σ_M a.castSucc) - zM (σ_M b)) / (zM (σ_M a.castSucc) - zM (σ_M b))
          else 1) =
        ((q * zM (σ'_M a).castSucc - zM (Fin.last k')) /
            (zM (σ'_M a).castSucc - zM (Fin.last k'))) *
          ∏ b : Fin k',
            if a < b then
              (q * zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) /
                (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc)
            else 1 := fun a ↦ by
      rw [Fin.prod_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last a), hσ, hσ_cast a, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun b _ ↦ by simp [hσ_cast b, Fin.castSucc_lt_castSucc_iff]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ'_M (fun x ↦
      (q * zM x.castSucc - zM (Fin.last k')) / (zM x.castSucc - zM (Fin.last k')))
  have hcancel :
      (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k')) /
          (zM a.castSucc - zM (Fin.last k'))) =
      ∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k')) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hne : zM a.castSucc - zM (Fin.last k') ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ (Fin.castSucc_lt_last a).ne (hz h))
    exact mul_div_cancel₀ _ hne
  simp only [Function.comp_apply] at hlast_fac hmain_fac hvand ⊢
  rw [hlast_fac, hmain_fac, hvand]
  calc
    (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) *
        (∏ a : Fin k',
          (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ i.1 + 1 < pos a.castSucc),
              (zM (σ'_M a).castSucc - Fin.init v_top i)) *
            ((1 - q) * zM (σ'_M a).castSucc) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ pos a.castSucc < i.1 + 1),
              (zM (σ'_M a).castSucc - q * Fin.init v_top i))) *
        ((1 - q) * zM (Fin.last k') * ∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        ((∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k')) /
            (zM a.castSucc - zM (Fin.last k'))) *
          ∏ a : Fin k', ∏ b : Fin k',
            if a < b then
              (q * zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) /
                (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc)
            else 1)
      = (1 - q) * zM (Fin.last k') *
          (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
          ((∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) *
            (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k')) /
              (zM a.castSucc - zM (Fin.last k')))) *
          ((∏ a : Fin k',
            (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ i.1 + 1 < pos a.castSucc),
                (zM (σ'_M a).castSucc - Fin.init v_top i)) *
              ((1 - q) * zM (σ'_M a).castSucc) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ pos a.castSucc < i.1 + 1),
                (zM (σ'_M a).castSucc - q * Fin.init v_top i))) *
            ∏ a : Fin k', ∏ b : Fin k',
              if a < b then
                (q * zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) /
                  (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc)
              else 1) := by ring
    _ = _ := by rw [hcancel]

/-- Case A hook-freezing recursion for `W_trig` with `m = m' + 1` layers (Proposition 2.7 (3)). -/
theorem W_trig_caseA_succ {K : Type*} [Field K] {m' : ℕ} (q : K) (hq : q ≠ 0)
    (k : Fin (m' + 2) → ℕ) (k' : ℕ) (hk : k (Fin.last (m' + 1)) = k' + 1)
    (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (u : (p : Fin (m' + 2)) → Fin (k p) → K)
    (hu : Function.Injective (u (Fin.last (m' + 1))))
    (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hv : v_top (Fin.last L') = q⁻¹ * u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
    (uNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K)
    (huNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → uNew (Fin.last (m' + 1)) a = u (Fin.last (m' + 1)) b)
    (huNew_cast : ∀ (r : Fin (m' + 1)) (a : Fin (caseAK k r.castSucc)) (b : Fin (k r.castSucc)),
      a.1 = b.1 → uNew r.castSucc a = u r.castSucc b)
    (v_IINew : (r : Fin (m' + 1)) → Fin (caseAL_II L_II r) → K)
    (hvII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      v_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
        (u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (v_II (Fin.last m')) idx')
    (hvII_cast : ∀ (r : Fin m') (idx : Fin (caseAL_II L_II r.castSucc))
      (idx' : Fin (L_II r.castSucc)), idx.1 = idx'.1 →
      v_IINew r.castSucc idx = v_II r.castSucc idx') :
    let zM : Fin (k' + 1) → K := u (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    W_trig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (1 - q) * zM (Fin.last k') *
        (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
        W_trig q (caseAK k) L_I (caseAL_II L_II) L' uNew v_I v_IINew (Fin.init v_top)
          (caseALabel L_I (L' + 1) I) := by
  dsimp only
  let zM : Fin (k' + 1) → K := u (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
  have hzM : Function.Injective zM := hu.comp (Fin.cast_injective hk.symm)
  let eK : Fin (k' + 1) ≃ Fin (k (Fin.last (m' + 1))) := (Fin.castOrderIso hk.symm).toEquiv
  have heK_val : ∀ x : Fin (k' + 1), (eK x).1 = x.1 := fun _ ↦ rfl
  have heK_symm_val : ∀ x : Fin (k (Fin.last (m' + 1))), (eK.symm x).1 = x.1 := fun _ ↦ rfl
  have hkNew_last : caseAK k (Fin.last (m' + 1)) = k' := by rw [caseAK_last, hk]; omega
  let eNew : Fin k' ≃ Fin (caseAK k (Fin.last (m' + 1))) :=
    (Fin.castOrderIso hkNew_last.symm).toEquiv
  have heNew_val : ∀ x : Fin k', (eNew x).1 = x.1 := fun _ ↦ rfl
  have heNew_symm_val : ∀ x : Fin (caseAK k (Fin.last (m' + 1))), (eNew.symm x).1 = x.1 :=
    fun _ ↦ rfl
  let eC (r : Fin (m' + 1)) : Fin (caseAK k r.castSucc) ≃ Fin (k r.castSucc) :=
    (Fin.castOrderIso (caseAK_castSucc k r)).toEquiv
  have heC_val : ∀ r x, (eC r x).1 = x.1 := fun _ _ ↦ rfl
  have heC_symm_val : ∀ r x, ((eC r).symm x).1 = x.1 := fun _ _ ↦ rfl
  let posM : Fin (k' + 1) → ℕ := fun a ↦
    elemI I (Fin.last (m' + 1)) (eK a) - leftOffset L_I (Fin.last (m' + 1))
  have hpos_last : posM (Fin.last k') = L' + 1 := by
    change elemI I (Fin.last (m' + 1))
        ⟨k', Nat.lt_of_lt_of_eq (Nat.lt_succ_self k') hk.symm⟩ -
      leftOffset L_I (Fin.last (m' + 1)) = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem hk, topRightCoord_def, leftOffset_last]
    omega
  have hpos_lt : ∀ a : Fin k', posM a.castSucc ≤ L' := fun a ↦ by
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem
      (a := eK a.castSucc) (by rw [heK_val, Fin.val_castSucc, hk]; omega)
    simp only [posM, topRightCoord_def, leftOffset_last] at hlt ⊢; omega
  have hvan : ∀ a : Fin k', zM a.castSucc - q * v_top (Fin.last L') =
      zM a.castSucc - zM (Fin.last k') := fun a ↦ by
    simp only [zM, Function.comp_apply, hv, mul_inv_cancel_left₀ hq]
  let S : Finset ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) :=
    Finset.univ.filter fun σ ↦ σ (Fin.last (m' + 1)) (eK (Fin.last k')) = eK (Fin.last k')
  rw [W_trig_def, W_trig_def, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ ↦ by
    have hne : (Equiv.permCongr eK.symm) (σ (Fin.last (m' + 1))) (Fin.last k') ≠ Fin.last k' := by
      intro h; apply hσ; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.permCongr_apply] using congrArg eK h
    have htop0 : trigLayerWeight q (u (Fin.last (m' + 1)) ∘ σ (Fin.last (m' + 1))) v_top
        (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) = 0 := by
      have hc : trigLayerWeight q (u (Fin.last (m' + 1)) ∘ σ (Fin.last (m' + 1))) v_top
            (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) =
          trigLayerWeight q (zM ∘ (Equiv.permCongr eK.symm) (σ (Fin.last (m' + 1))))
            v_top posM := by
        refine trigLayerWeight_congr q hk rfl ?_ (fun _ _ h ↦ congrArg v_top (Fin.ext h)) ?_
        · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
          subst hba; simp [zM, Equiv.permCongr_apply, eK]
        · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
          subst hba; rfl
      rw [hc]
      exact trigLayerWeight_top_caseA_zero q hq zM v_top posM hpos_lt hv _ hne
    rw [htop0, mul_zero])]
  symm
  refine Finset.sum_bij (fun τ _ ↦ Fin.lastCases
      ((Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) (τ (Fin.last (m' + 1))))))
      (fun r ↦ (Equiv.permCongr (eC r)) (τ r.castSucc))) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [Fin.lastCases_last, Equiv.permCongr_apply]
  · intro τ₁ _ τ₂ _ heq
    ext p a
    refine Fin.lastCases (fun a ↦ ?_) (fun r a ↦ ?_) p a
    · have htop := congrFun heq (Fin.last (m' + 1))
      simp only [Fin.lastCases_last] at htop
      have h1 := ((Equiv.permCongr eNew.symm).injective
        (permExtendLast_injective ((Equiv.permCongr eK).injective htop)))
      exact congrArg (fun f : Equiv.Perm (Fin (caseAK k (Fin.last (m' + 1)))) ↦ (f a).1) h1
    · have hcast := congrFun heq r.castSucc
      simp only [Fin.lastCases_castSucc] at hcast
      have h1 := (Equiv.permCongr (eC r)).injective hcast
      exact congrArg (fun f : Equiv.Perm (Fin (caseAK k r.castSucc)) ↦ (f a).1) h1
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hfix : (Equiv.permCongr eK.symm) (σ (Fin.last (m' + 1))) (Fin.last k') = Fin.last k' := by
      have := congrArg eK.symm hσ.2
      simpa [Equiv.permCongr_apply] using this
    refine ⟨Fin.lastCases
        ((Equiv.permCongr eNew) (permRestrictLast ((Equiv.permCongr eK.symm)
          (σ (Fin.last (m' + 1)))) hfix))
        (fun r ↦ (Equiv.permCongr (eC r).symm) (σ r.castSucc)), Finset.mem_univ _, ?_⟩
    ext p a
    refine Fin.lastCases (fun a ↦ ?_) (fun r a ↦ ?_) p a
    · obtain ⟨b, rfl⟩ := eK.surjective a
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          permExtendLast_last]
        exact congrArg Fin.val hσ.2.symm
      | cast j =>
        simp only [Fin.lastCases_last, Equiv.permCongr_apply, Equiv.symm_symm,
          Equiv.symm_apply_apply, permExtendLast_castSucc, permRestrictLast_castSucc,
          Equiv.apply_symm_apply]
    · simp only [Fin.lastCases_castSucc, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
  · intro τ _
    let τ_M : Equiv.Perm (Fin k') := (Equiv.permCongr eNew.symm) (τ (Fin.last (m' + 1)))
    let σ_M : Equiv.Perm (Fin (k' + 1)) := permExtendLast τ_M
    let σ : (p : Fin (m' + 2)) → Equiv.Perm (Fin (k p)) := Fin.lastCases
      ((Equiv.permCongr eK) σ_M) (fun r ↦ (Equiv.permCongr (eC r)) (τ r.castSucc))
    have hσ_fix : σ_M (Fin.last k') = Fin.last k' := permExtendLast_last τ_M
    have hσ'_eq : permRestrictLast σ_M hσ_fix = τ_M :=
      Equiv.ext fun j ↦ Fin.castSucc_injective _ (by rw [permRestrictLast_castSucc]; simp [σ_M])
    have htop_lhs : trigLayerWeight q (u (Fin.last (m' + 1)) ∘ σ (Fin.last (m' + 1))) v_top
          (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) =
        trigLayerWeight q (zM ∘ σ_M) v_top posM := by
      refine trigLayerWeight_congr q hk rfl ?_ (fun _ _ h ↦ congrArg v_top (Fin.ext h)) ?_
      · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
        subst hba; simp [σ, zM, Equiv.permCongr_apply, eK]
      · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
        subst hba; rfl
    have htop_rhs :
        trigLayerWeight q (zM ∘ Fin.castSucc ∘ permRestrictLast σ_M hσ_fix) (Fin.init v_top)
            (posM ∘ Fin.castSucc) =
          trigLayerWeight q (uNew (Fin.last (m' + 1)) ∘ τ (Fin.last (m' + 1))) (Fin.init v_top)
            (fun a ↦ elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a -
              leftOffset L_I (Fin.last (m' + 1))) := by
      rw [hσ'_eq]
      refine trigLayerWeight_congr q hkNew_last.symm rfl ?_
        (fun _ _ h ↦ congrArg (Fin.init v_top) (Fin.ext h)) ?_
      · intro a b hab
        have hba : eNew a = b := Fin.ext (by rw [heNew_val, hab])
        simp only [Function.comp_apply, τ_M, Equiv.permCongr_apply, Equiv.symm_symm, zM, hba]
        exact (huNew_last _ _ (by rw [Fin.val_cast, Fin.val_castSucc, heNew_symm_val])).symm
      · intro a b hab
        simp only [Function.comp_apply, posM]
        rw [elemI_caseALabel_last L_I L_II I hI hmem (a := b) (b := eK a.castSucc)
          (by rw [heK_val, Fin.val_castSucc, hab])]
    have htop_eq := (trigLayerWeight_top_caseA_succ q zM hzM v_top posM hpos_last hpos_lt hvan
      σ_M hσ_fix).trans (by rw [htop_rhs])
    rw [htop_lhs, htop_eq]
    have hlow_eq : (∏ r : Fin (m' + 1),
        trigLayerWeight q (uNew r.castSucc ∘ τ r.castSucc)
          (mergedVarFin (v_I r) (uNew r.succ ∘ τ r.succ) (v_IINew r))
          (elemTildeI L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I) r)) =
        ∏ r : Fin (m' + 1),
          trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
            (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
            (elemTildeI L_I L_II (L' + 1) I r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      refine Fin.lastCases ?_ (fun q' ↦ ?_) r
      · have hL_last : L_I (Fin.last m') + caseAK k (Fin.last m').succ +
            caseAL_II L_II (Fin.last m') =
            L_I (Fin.last m') + k (Fin.last m').succ + L_II (Fin.last m') := by
          rw [Fin.succ_last, hkNew_last, hk, caseAL_II_last]; omega
        refine trigLayerWeight_congr q (caseAK_castSucc k (Fin.last m')) hL_last ?_ ?_ ?_
        · intro a b hab
          have hba : (eC (Fin.last m')).symm b = a := Fin.ext (by rw [heC_symm_val, hab])
          have hb_val : (τ (Fin.last m').castSucc a).1 = (σ (Fin.last m').castSucc b).1 := by
            simp only [σ, Fin.lastCases_castSucc, Equiv.permCongr_apply, hba, heC_val]
          exact huNew_cast (Fin.last m') _ _ hb_val
        · intro i j hij
          simp only [Function.comp_apply, mergedVarFin_def]
          have hkr1 : caseAK k (Fin.last m').succ = k' := by rw [Fin.succ_last, hkNew_last]
          have hkr2 : k (Fin.last m').succ = k' + 1 := by rw [Fin.succ_last, hk]
          have h4_eq : L_I (Fin.last m') + caseAK k (Fin.last m').succ =
              L_I (Fin.last m') + k' := by rw [hkr1]
          have h6_eq : L_I (Fin.last m') + k (Fin.last m').succ =
              L_I (Fin.last m') + (k' + 1) := by rw [hkr2]
          have hi_lt : i.1 < L_I (Fin.last m') + k' + (L_II (Fin.last m') + 1) :=
            Nat.lt_of_lt_of_eq i.isLt (by rw [hkr1, caseAL_II_last])
          have hj_lt : j.1 < L_I (Fin.last m') + (k' + 1) + L_II (Fin.last m') :=
            Nat.lt_of_lt_of_eq j.isLt (by rw [hkr2])
          by_cases h1 : i.1 < L_I (Fin.last m')
          · have hj1 : j.1 < L_I (Fin.last m') := by omega
            simp only [h1, hj1, ↓reduceDIte]
            exact congrArg (v_I (Fin.last m')) (Fin.ext hij)
          · by_cases h4 : i.1 < L_I (Fin.last m') + caseAK k (Fin.last m').succ
            · have h4' : i.1 < L_I (Fin.last m') + k' := Nat.lt_of_lt_of_eq h4 h4_eq
              have hj1 : ¬ j.1 < L_I (Fin.last m') := by omega
              have hj2 : j.1 < L_I (Fin.last m') + k (Fin.last m').succ :=
                Nat.lt_of_lt_of_eq (by omega) h6_eq.symm
              simp only [h1, h4, hj1, hj2, ↓reduceDIte]
              let idx_i : Fin (caseAK k (Fin.last (m' + 1))) :=
                ⟨i.1 - L_I (Fin.last m'), by rw [hkNew_last]; omega⟩
              let idx_k : Fin k' := ⟨i.1 - L_I (Fin.last m'), by omega⟩
              have hek : eK.symm ⟨j.1 - L_I (Fin.last m'), by rw [hk]; omega⟩ =
                  idx_k.castSucc :=
                Fin.ext (by rw [heK_symm_val]; simp [idx_k, hij])
              have henew : eNew idx_k = idx_i := Fin.ext (by rw [heNew_val])
              have hσ_val : (τ (Fin.last (m' + 1)) idx_i).1 =
                  (σ (Fin.last (m' + 1)) ⟨j.1 - L_I (Fin.last m'), by rw [hk]; omega⟩).1 := by
                simp only [σ, Fin.lastCases_last, Equiv.permCongr_apply, hek,
                  permExtendLast_castSucc, σ_M, τ_M, Equiv.symm_symm, henew, heK_val,
                  Fin.val_castSucc, heNew_symm_val]
              exact huNew_last
                (τ (Fin.last m').succ ⟨i.1 - L_I (Fin.last m'),
                  Nat.lt_of_lt_of_eq (by omega) hkr1.symm⟩)
                (σ (Fin.last m').succ ⟨j.1 - L_I (Fin.last m'),
                  Nat.lt_of_lt_of_eq (by omega) hkr2.symm⟩) hσ_val
            · have h4' : ¬ i.1 < L_I (Fin.last m') + k' := fun h ↦
                h4 (Nat.lt_of_lt_of_eq h h4_eq.symm)
              have hj1 : ¬ j.1 < L_I (Fin.last m') := by omega
              by_cases hj2 : j.1 < L_I (Fin.last m') + k (Fin.last m').succ
              · have hj2' : j.1 < L_I (Fin.last m') + (k' + 1) := Nat.lt_of_lt_of_eq hj2 h6_eq
                simp only [h1, h4, hj1, hj2, ↓reduceDIte]
                have hi_sub : i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ) =
                    i.1 - (L_I (Fin.last m') + k') := congrArg (i.1 - ·) h4_eq
                have hidx_zero : (⟨i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ),
                    hi_sub.symm ▸ Nat.lt_of_lt_of_eq (by omega) (caseAL_II_last L_II).symm⟩ :
                    Fin (caseAL_II L_II (Fin.last m'))).1 =
                    (0 : Fin (L_II (Fin.last m') + 1)).1 := by
                  dsimp only; rw [hi_sub, Fin.val_zero]; omega
                have hj_eK : ⟨j.1 - L_I (Fin.last m'), by rw [hk]; omega⟩ = eK (Fin.last k') :=
                  Fin.ext (by rw [heK_val]; simp; omega)
                have hσ_fix' : σ (Fin.last (m' + 1)) (eK (Fin.last k')) =
                    Fin.cast hk.symm (Fin.last k') := by
                  simp only [σ, Fin.lastCases_last, Equiv.permCongr_apply, Equiv.symm_apply_apply,
                    hσ_fix]
                  rfl
                rw [hvII_last _ 0 hidx_zero, Fin.cons_zero]
                change u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) =
                  u (Fin.last (m' + 1)) (σ (Fin.last (m' + 1))
                    ⟨j.1 - L_I (Fin.last m'), by rw [hk]; omega⟩)
                rw [hj_eK, hσ_fix']
              · have hj2' : ¬ j.1 < L_I (Fin.last m') + (k' + 1) := fun h ↦
                  hj2 (Nat.lt_of_lt_of_eq h h6_eq.symm)
                simp only [h1, h4, hj1, hj2, ↓reduceDIte]
                have hi_sub : i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ) =
                    i.1 - (L_I (Fin.last m') + k') := congrArg (i.1 - ·) h4_eq
                have hj_sub : j.1 - (L_I (Fin.last m') + k (Fin.last m').succ) =
                    j.1 - (L_I (Fin.last m') + (k' + 1)) := congrArg (j.1 - ·) h6_eq
                let idx_a : Fin (caseAL_II L_II (Fin.last m')) :=
                  ⟨i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ),
                    hi_sub.symm ▸ Nat.lt_of_lt_of_eq (by omega) (caseAL_II_last L_II).symm⟩
                let idx_b : Fin (L_II (Fin.last m')) :=
                  ⟨j.1 - (L_I (Fin.last m') + k (Fin.last m').succ),
                    hj_sub.symm ▸ (by omega :
                      j.1 - (L_I (Fin.last m') + (k' + 1)) < L_II (Fin.last m'))⟩
                have hidx_succ : idx_a.1 = idx_b.succ.1 := by
                  have ha : idx_a.1 = i.1 - (L_I (Fin.last m') + k') := hi_sub
                  have hb : idx_b.1 = j.1 - (L_I (Fin.last m') + (k' + 1)) := hj_sub
                  rw [ha, Fin.val_succ, hb]; omega
                rw [hvII_last idx_a idx_b.succ hidx_succ, Fin.cons_succ]
        · intro a b hab
          simpa using elemTildeI_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI (Fin.last m') hab
      · have hL_cast : L_I q'.castSucc + caseAK k q'.castSucc.succ +
            caseAL_II L_II q'.castSucc =
            L_I q'.castSucc + k q'.castSucc.succ + L_II q'.castSucc := by
          rw [← Fin.castSucc_succ, caseAK_castSucc,
            caseAL_II_of_ne L_II (Fin.castSucc_lt_last q').ne]
        refine trigLayerWeight_congr q (caseAK_castSucc k q'.castSucc) hL_cast ?_ ?_ ?_
        · intro a b hab
          have hba : (eC q'.castSucc).symm b = a := Fin.ext (by rw [heC_symm_val, hab])
          have hb_val : (τ q'.castSucc.castSucc a).1 = (σ q'.castSucc.castSucc b).1 := by
            simp only [σ, Fin.lastCases_castSucc, Equiv.permCongr_apply, hba, heC_val]
          exact huNew_cast q'.castSucc _ _ hb_val
        · intro i j hij
          simp only [Function.comp_apply, mergedVarFin_def]
          have hcs : q'.succ.castSucc = q'.castSucc.succ := Fin.castSucc_succ q'
          have hk1 : k q'.succ.castSucc = k q'.castSucc.succ := by rw [hcs]
          have hk2 : caseAK k q'.succ.castSucc = k q'.castSucc.succ := by rw [caseAK_castSucc, hcs]
          have hkr : caseAK k q'.castSucc.succ = k q'.castSucc.succ := by
            rw [← Fin.castSucc_succ, caseAK_castSucc]
          have h4_eq : L_I q'.castSucc + caseAK k q'.castSucc.succ =
              L_I q'.castSucc + k q'.castSucc.succ := by rw [hkr]
          split_ifs with h1 h2 h3 h4 h5 h6
          · exact congrArg (v_I q'.castSucc) (Fin.ext hij)
          · omega
          · omega
          · omega
          · have h4' : i.1 < L_I q'.castSucc + k q'.castSucc.succ := Nat.lt_of_lt_of_eq h4 h4_eq
            have hba : (eC q'.succ).symm ⟨j.1 - L_I q'.castSucc, by rw [hk1]; omega⟩ =
                ⟨i.1 - L_I q'.castSucc, by rw [hk2]; omega⟩ :=
              Fin.ext (by rw [heC_symm_val]; simp [hij])
            have hσ_val : (τ q'.succ.castSucc ⟨i.1 - L_I q'.castSucc, by
                  rw [hk2]; omega⟩).1 =
                (σ q'.succ.castSucc ⟨j.1 - L_I q'.castSucc, by rw [hk1]; omega⟩).1 := by
              simp only [σ, Fin.lastCases_castSucc, Equiv.permCongr_apply, hba, heC_val]
            exact huNew_cast q'.succ _ _ hσ_val
          · have h4' : i.1 < L_I q'.castSucc + k q'.castSucc.succ := Nat.lt_of_lt_of_eq h4 h4_eq
            omega
          · omega
          · have h4' : ¬ i.1 < L_I q'.castSucc + k q'.castSucc.succ := fun h ↦
              h4 (Nat.lt_of_lt_of_eq h h4_eq.symm)
            omega
          · exact hvII_cast q' _ _ (by simp [hkr, hij])
        · intro a b hab
          simpa using elemTildeI_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI q'.castSucc hab
    dsimp only
    rw [hlow_eq]; ring

/-- Case A hook-freezing recursion for `W_trig` with `m = 0` (`1` layer, $\mathfrak{gl}_2$). -/
theorem W_trig_caseA_zero {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (k : Fin 1 → ℕ)
    (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ) (u : (p : Fin 1) → Fin (k p) → K)
    (hu : Function.Injective (u 0)) (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hv : v_top (Fin.last L') = q⁻¹ * u 0 (Fin.cast hk.symm (Fin.last k')))
    (uNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K)
    (huNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → uNew 0 a = u 0 b) :
    let zM : Fin (k' + 1) → K := u 0 ∘ Fin.cast hk.symm
    W_trig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
      (1 - q) * zM (Fin.last k') *
        (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
        W_trig q (fun _ ↦ k 0 - 1) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) L' uNew
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (Fin.init v_top)
          (caseALabelZero (L' + 1) I) := by
  dsimp only
  let zM : Fin (k' + 1) → K := u 0 ∘ Fin.cast hk.symm
  have hzM : Function.Injective zM := hu.comp (Fin.cast_injective hk.symm)
  let eK : Fin (k' + 1) ≃ Fin (k 0) := (Fin.castOrderIso hk.symm).toEquiv
  have heK_val : ∀ x : Fin (k' + 1), (eK x).1 = x.1 := fun _ ↦ rfl
  have hkNew : k 0 - 1 = k' := by omega
  let eNew : Fin k' ≃ Fin (k 0 - 1) := (Fin.castOrderIso hkNew.symm).toEquiv
  have heNew_val : ∀ x : Fin k', (eNew x).1 = x.1 := fun _ ↦ rfl
  have heNew_symm_val : ∀ x : Fin (k 0 - 1), (eNew.symm x).1 = x.1 := fun _ ↦ rfl
  let eP (p : Fin 1) : Fin (k' + 1) ≃ Fin (k p) :=
    (Fin.castOrderIso (by rw [Fin.eq_zero p, hk])).toEquiv
  have hmem' : topRightCoord (fun r : Fin 0 ↦ Fin.elim0 r) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  let posM : Fin (k' + 1) → ℕ := fun a ↦
    elemI I 0 (eK a) - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0
  have hpos_last : posM (Fin.last k') = L' + 1 := by
    change elemI I (Fin.last 0) ⟨k', Nat.lt_of_lt_of_eq (Nat.lt_succ_self k') hk.symm⟩ -
      leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0 = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem' hk, topRightCoord_def, leftOffset_zero,
      Fin.sum_univ_zero]
    omega
  have hpos_lt : ∀ a : Fin k', posM a.castSucc ≤ L' := fun a ↦ by
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem'
      (a := eK a.castSucc) (by rw [heK_val, Fin.val_castSucc, Fin.last_zero, hk]; omega)
    change elemI I 0 (eK a.castSucc) < _ at hlt
    simp only [posM, topRightCoord_def, leftOffset_zero, Fin.sum_univ_zero] at hlt ⊢
    omega
  have hvan : ∀ a : Fin k', zM a.castSucc - q * v_top (Fin.last L') =
      zM a.castSucc - zM (Fin.last k') := fun a ↦ by
    simp only [zM, Function.comp_apply, hv, mul_inv_cancel_left₀ hq]
  let S : Finset ((p : Fin 1) → Equiv.Perm (Fin (k p))) :=
    Finset.univ.filter fun σ ↦ σ 0 (eK (Fin.last k')) = eK (Fin.last k')
  rw [W_trig_def, W_trig_def, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ ↦ by
    have hne : (Equiv.permCongr eK.symm) (σ 0) (Fin.last k') ≠ Fin.last k' := by
      intro h; apply hσ; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.permCongr_apply] using congrArg eK h
    have htop0 : trigLayerWeight q (u 0 ∘ σ 0) v_top
        (fun a ↦ elemI I 0 a - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0) = 0 := by
      have hc : trigLayerWeight q (u 0 ∘ σ 0) v_top
            (fun a ↦ elemI I 0 a - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0) =
          trigLayerWeight q (zM ∘ (Equiv.permCongr eK.symm) (σ 0)) v_top posM := by
        refine trigLayerWeight_congr q hk rfl ?_ (fun _ _ h ↦ congrArg v_top (Fin.ext h)) ?_
        · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
          subst hba; simp [zM, Equiv.permCongr_apply, eK]
        · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
          subst hba; rfl
      rw [hc]
      exact trigLayerWeight_top_caseA_zero q hq zM v_top posM hpos_lt hv _ hne
    rw [Fin.prod_univ_zero, one_mul, Fin.last_zero, htop0])]
  symm
  refine Finset.sum_bij (fun τ _ p ↦
      (Equiv.permCongr (eP p)) (permExtendLast ((Equiv.permCongr eNew.symm) (τ 0))))
    ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : (eP 0).symm (eK (Fin.last k')) = Fin.last k' := Fin.ext rfl
    simp only [Equiv.permCongr_apply, h0, permExtendLast_last]
    exact Fin.ext rfl
  · intro τ₁ _ τ₂ _ heq
    ext p a
    obtain rfl : p = 0 := Fin.eq_zero p
    have htop := congrFun heq 0
    have h1 := ((Equiv.permCongr eNew.symm).injective
      (permExtendLast_injective ((Equiv.permCongr (eP 0)).injective htop)))
    exact congrArg (fun f : Equiv.Perm (Fin (k 0 - 1)) ↦ (f a).1) h1
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hfix : (Equiv.permCongr eK.symm) (σ 0) (Fin.last k') = Fin.last k' := by
      have := congrArg eK.symm hσ.2
      simpa [Equiv.permCongr_apply] using this
    refine ⟨fun _ ↦ (Equiv.permCongr eNew) (permRestrictLast ((Equiv.permCongr eK.symm) (σ 0))
      hfix), Finset.mem_univ _, ?_⟩
    ext p a
    obtain rfl : p = 0 := Fin.eq_zero p
    obtain ⟨b, rfl⟩ := eK.surjective a
    have heP0 : eP 0 = eK := Equiv.ext fun x ↦ Fin.ext rfl
    cases b using Fin.lastCases with
    | last =>
      simp only [heP0, Equiv.permCongr_apply, Equiv.symm_apply_apply, permExtendLast_last]
      exact congrArg Fin.val hσ.2.symm
    | cast j =>
      simp only [heP0, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
        permExtendLast_castSucc, permRestrictLast_castSucc, Equiv.apply_symm_apply]
  · intro τ _
    let τ_M : Equiv.Perm (Fin k') := (Equiv.permCongr eNew.symm) (τ 0)
    let σ_M : Equiv.Perm (Fin (k' + 1)) := permExtendLast τ_M
    have hσ_fix : σ_M (Fin.last k') = Fin.last k' := permExtendLast_last τ_M
    have hσ'_eq : permRestrictLast σ_M hσ_fix = τ_M :=
      Equiv.ext fun j ↦ Fin.castSucc_injective _ (by rw [permRestrictLast_castSucc]; simp [σ_M])
    have heP0 : eP 0 = eK := Equiv.ext fun x ↦ Fin.ext rfl
    have htop_lhs : trigLayerWeight q (u 0 ∘ ((Equiv.permCongr (eP 0)) σ_M)) v_top
          (fun a ↦ elemI I 0 a - leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0) =
        trigLayerWeight q (zM ∘ σ_M) v_top posM := by
      rw [heP0]
      refine trigLayerWeight_congr q hk rfl ?_ (fun _ _ h ↦ congrArg v_top (Fin.ext h)) ?_
      · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
        subst hba; simp [zM, Equiv.permCongr_apply, eK]
      · intro a b hab; have hba : a = eK b := Fin.ext (by rw [heK_val, hab])
        subst hba; rfl
    have htop_rhs :
        trigLayerWeight q (zM ∘ Fin.castSucc ∘ permRestrictLast σ_M hσ_fix) (Fin.init v_top)
            (posM ∘ Fin.castSucc) =
          trigLayerWeight q (uNew 0 ∘ τ 0) (Fin.init v_top)
            (fun a ↦ elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a -
              leftOffset (fun r : Fin 0 ↦ Fin.elim0 r) 0) := by
      rw [hσ'_eq]
      refine trigLayerWeight_congr q hkNew.symm rfl ?_
        (fun _ _ h ↦ congrArg (Fin.init v_top) (Fin.ext h)) ?_
      · intro a b hab
        have hba : eNew a = b := Fin.ext (by rw [heNew_val, hab])
        simp only [Function.comp_apply, τ_M, Equiv.permCongr_apply, Equiv.symm_symm, zM, hba]
        exact (huNew _ _ (by rw [Fin.val_cast, Fin.val_castSucc, heNew_symm_val])).symm
      · intro a b hab
        simp only [Function.comp_apply, posM]
        rw [elemI_caseALabelZero hI hmem (a := b) (b := eK a.castSucc)
          (by rw [heK_val, Fin.val_castSucc, hab])]
    have htop_eq := (trigLayerWeight_top_caseA_succ q zM hzM v_top posM hpos_last hpos_lt hvan
      σ_M hσ_fix).trans (by rw [htop_rhs])
    dsimp only
    rw [Fin.prod_univ_zero, one_mul, Fin.prod_univ_zero, one_mul, Fin.last_zero, htop_lhs, htop_eq]

end WTrigProperties

/-! ### 4. Main identity `psiTrig = W_trig` (Theorem 2.9) -/

/-- Extended trigonometric weight representation of the $\mathfrak{gl}_{M+1}$ partition function
(Theorem 2.9): over any field `K` with `q ≠ 0` and injective layer spectral parameters `u`,
`psiTrig` coincides with `W_trig` for every Foda--Manabe label tuple `I`. -/
theorem psiTrig_eq_W_trig {K : Type*} [Field K] {m : ℕ} (q : K) (hq : q ≠ 0)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II L_top I) (hu : ∀ p, Function.Injective (u p)) :
    psiTrig q k L_I L_II L_top u v_I v_II v_top I =
      W_trig q k L_I L_II L_top u v_I v_II v_top I :=
  eq_of_korepin_trig q hq (fun {_} ↦ psiTrig q) (fun {_} ↦ W_trig q)
    (fun {_} k L_I L_II u v_I v_II v_top I hI ↦
      psiTrig_topZero q k L_I L_II u v_I v_II v_top I hI)
    (fun {_} k L_I L_II u v_I v_II v_top I hI ↦
      W_trig_topZero q k L_I L_II u v_I v_II v_top I hI)
    (fun k u v_top I hI ↦ psiTrig_zero_topZero q k u v_top I hI)
    (fun k u v_top I hI ↦ W_trig_zero_topZero q k u v_top I hI)
    (fun {_} k L_I L_II L' u v_I v_II v_top I hI hnot ↦
      psiTrig_caseB q k L_I L_II L' u v_I v_II v_top I hI hnot)
    (fun {_} k L_I L_II L' u v_I v_II v_top I hI hnot ↦
      W_trig_caseB q k L_I L_II L' u v_I v_II v_top I hI hnot)
    (fun {_} k hk L_I L_II L' u v_I v_II v_top I hI hmem ↦
      psiTrig_initCond q k hk L_I L_II L' u v_I v_II v_top I hI hmem)
    (fun {_} k hk L_I L_II L' u v_I v_II v_top I hI hmem ↦
      W_trig_initCond q k hk L_I L_II L' u v_I v_II v_top I hI hmem)
    (fun k hk L' u v_top I hI hmem ↦ psiTrig_zero_initCond q k hk L' u v_top I hI hmem)
    (fun k hk L' u v_top I hI hmem ↦ W_trig_zero_initCond q k hk L' u v_top I hI hmem)
    (fun {_} k L_I L_II L' u v_I v_II v_top I hI hmem ↦
      ⟨psiTrigTopPoly q k L_I L_II L' u v_I v_II v_top I,
        psiTrig_natDegree_le q k L_I L_II L' u v_I v_II v_top I hI hmem,
        psiTrigTopPoly_eval q k L_I L_II L' u v_I v_II v_top I⟩)
    (fun {_} k L_I L_II L' u v_I v_II v_top I hI hmem ↦
      ⟨W_trigTopPoly q k L_I L_II L' u v_I v_II v_top I,
        W_trig_natDegree_le q k L_I L_II L' u v_I v_II v_top I hI hmem,
        W_trigTopPoly_eval q k L_I L_II L' u v_I v_II v_top I⟩)
    (fun {_} k L_I L_II L_top u v_I v_II v_top I σ ↦
      psiTrig_perm_top q k L_I L_II L_top u v_I v_II v_top I σ)
    (fun {_} k L_I L_II L_top u v_I v_II v_top I σ ↦
      W_trig_perm_top q k L_I L_II L_top u v_I v_II v_top I σ)
    (fun {_} k k' hk L_I L_II L' u _ v_I v_II v_top I hI hmem hv uNew huNew_last huNew_cast
        v_IINew hvII_last hvII_cast ↦
      psiTrig_caseA_succ q k k' hk L_I L_II L' u v_I v_II v_top I hI hmem
        (by rw [hv, mul_inv_cancel_left₀ hq])
        uNew huNew_last huNew_cast v_IINew hvII_last hvII_cast)
    (fun {_} k k' hk L_I L_II L' u hu' v_I v_II v_top I hI hmem hv uNew huNew_last huNew_cast
        v_IINew hvII_last hvII_cast ↦
      W_trig_caseA_succ q hq k k' hk L_I L_II L' u hu' v_I v_II v_top I hI hmem hv
        uNew huNew_last huNew_cast v_IINew hvII_last hvII_cast)
    (fun k k' hk L' u _ v_top I hI hmem hv uNew huNew ↦
      psiTrig_caseA_zero q k k' hk L' u v_top I hI hmem
        (by rw [hv, mul_inv_cancel_left₀ hq]) uNew huNew)
    (fun k k' hk L' u hu' v_top I hI hmem hv uNew huNew ↦
      W_trig_caseA_zero q hq k k' hk L' u hu' v_top I hI hmem hv uNew huNew)
    k L_I L_II L_top u v_I v_II v_top I hI hu

end Papers.arxiv_2412_13561
