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

public import Papers.arxiv_2412_13561.Rational
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extended Rational Weight Function Properties and Theorem 2.3

Formalizes the Korepin properties of the extended rational weight function `W_rat`
(Definition 2.2, eq. (5)) and Theorem 2.3 (`psiRat_eq_W_rat`) of Gerrard--Motegi--Sakai
(`arXiv:2412.13561v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.W_ratTopPoly`, `Papers.arxiv_2412_13561.W_ratTopPoly_def`,
  `Papers.arxiv_2412_13561.W_ratTopPoly_eval`, `Papers.arxiv_2412_13561.W_rat_natDegree_le`,
  `Papers.arxiv_2412_13561.W_rat_perm_top`, `Papers.arxiv_2412_13561.W_rat_caseB`,
  `Papers.arxiv_2412_13561.W_rat_initCond`, `Papers.arxiv_2412_13561.W_rat_zero_initCond`,
  `Papers.arxiv_2412_13561.W_rat_topZero`, `Papers.arxiv_2412_13561.W_rat_zero_topZero`,
  `Papers.arxiv_2412_13561.W_rat_caseA_succ`, `Papers.arxiv_2412_13561.W_rat_caseA_zero`:
  Korepin properties of `W_rat`.
* `Papers.arxiv_2412_13561.psiRat_eq_W_rat`: main rational identity `psiRat = W_rat`
  (Theorem 2.3).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

/-! ### 1. Layer helpers and top-variable polynomial wrapper for `W_rat` -/

section WRatHelpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

private theorem permCongr_symm_cancel {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) :
    Equiv.permCongr e.symm (Equiv.permCongr e π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_cancel_symm {α β : Type*} (e : α ≃ β) (π : Equiv.Perm β) :
    Equiv.permCongr e (Equiv.permCongr e.symm π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_finCastEquiv_cancel {a b : ℕ} (h1 : a = b) (h2 : b = a)
    (π : Equiv.Perm (Fin a)) :
    Equiv.permCongr (finCastEquiv h2) (Equiv.permCongr (finCastEquiv h1) π) = π := by ext x; rfl

private theorem permCongr_finCastEquiv_self {n : ℕ} (h : n = n) (π : Equiv.Perm (Fin n)) :
    Equiv.permCongr (finCastEquiv h) π = π := by ext x; rfl

private theorem permRestrictLast_permExtendLast {k' : ℕ} (τ : Equiv.Perm (Fin k'))
    (h : permExtendLast τ (Fin.last k') = Fin.last k') :
    permRestrictLast (permExtendLast τ) h = τ := by
  ext j; exact congrArg Fin.val (Fin.castSucc_injective k'
    ((permRestrictLast_castSucc _ h j).trans (permExtendLast_castSucc τ j)))

private def ratLayerWeight {K : Type*} [Field K] {k_p L_p : ℕ}
    (x_p : Fin k_p → K) (y_p : Fin L_p → K) (pos : Fin k_p → ℕ) : K :=
  (∏ a : Fin k_p,
    (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a), (x_p a - y_p i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a < i.1 + 1), (x_p a - y_p i + 1))) *
  (∏ a : Fin k_p, ∏ b : Fin k_p, if a < b then (x_p a - x_p b - 1) / (x_p a - x_p b) else 1)

private theorem W_rat_eq_sum_prod {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    W_rat k L_I L_II L_top x y_I y_II y_top I =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        (∏ q : Fin m,
          ratLayerWeight (x q.castSucc ∘ σ q.castSucc)
            (mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q))
            (elemTildeI L_I L_II L_top I q)) *
        ratLayerWeight (x (Fin.last m) ∘ σ (Fin.last m)) y_top
          (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) := by
  rw [W_rat_def]; rfl

private theorem ratLayerWeight_congr {K : Type*} [Field K] {k1 k2 L1 L2 : ℕ}
    (hk : k1 = k2) (hL : L1 = L2)
    {x1 : Fin k1 → K} {x2 : Fin k2 → K} (hx : ∀ a b, a.1 = b.1 → x1 a = x2 b)
    {y1 : Fin L1 → K} {y2 : Fin L2 → K} (hy : ∀ i j, i.1 = j.1 → y1 i = y2 j)
    {p1 : Fin k1 → ℕ} {p2 : Fin k2 → ℕ} (hp : ∀ a b, a.1 = b.1 → p1 a = p2 b) :
    ratLayerWeight x1 y1 p1 = ratLayerWeight x2 y2 p2 := by
  subst hk hL; obtain rfl : x1 = x2 := funext fun a ↦ hx a a rfl
  obtain rfl : y1 = y2 := funext fun i ↦ hy i i rfl
  obtain rfl : p1 = p2 := funext fun a ↦ hp a a rfl; rfl

private theorem ratLayerWeight_one {K : Type*} [Field K] {k_p L_p : ℕ}
    (hk : k_p = 1) (x_p : Fin k_p → K) (y_p : Fin L_p → K) (pos : Fin k_p → ℕ) :
    let a0 : Fin k_p := Fin.cast hk.symm 0
    ratLayerWeight x_p y_p pos =
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a0), (x_p a0 - y_p i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a0 < i.1 + 1),
          (x_p a0 - y_p i + 1)) := by subst hk; simp [ratLayerWeight]

private theorem prod_filter_fin_succ_lt {K : Type*} [CommMonoid K] {L' p : ℕ}
    (hp : p ≤ L' + 1) (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < p), f i) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ j.1 + 1 < p), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ i.1 + 1 < p) =
      (Finset.univ.filter fun j : Fin L' ↦ j.1 + 1 < p).image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_image]
      exact ⟨fun h ↦ by omega, fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne⟩
    · simp [Fin.castSucc_inj]
  rw [him, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

private theorem prod_filter_fin_succ_top {K : Type*} [CommMonoid K] {L' : ℕ}
    (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < L' + 1), f i) =
      ∏ j : Fin L', f j.castSucc := by
  rw [prod_filter_fin_succ_lt le_rfl]; congr 1; ext j; simp

private theorem prod_filter_fin_succ_gt_top {K : Type*} [CommMonoid K] {L' : ℕ}
    (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ L' + 1 < i.1 + 1), f i) = 1 := by
  rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by have := i.2; omega), Finset.prod_empty]

private theorem prod_filter_fin_succ_gt {K : Type*} [CommMonoid K] {L' p : ℕ}
    (hp : p ≤ L') (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ p < i.1 + 1), f i) =
      f (Fin.last L') *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ p < j.1 + 1), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ p < i.1 + 1) =
      insert (Fin.last L')
        ((Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_insert,
        true_or, iff_true]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and, Finset.mem_insert,
        Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h' ↦ absurd h' (Fin.castSucc_lt_last j).ne) id⟩
  have hni : Fin.last L' ∉ (Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc :=
    fun h ↦ by rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
  rw [him, Finset.prod_insert hni, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

private theorem permExtendLast_injective {k' : ℕ} :
    Function.Injective (permExtendLast (k' := k')) := fun _ _ h ↦ by
  ext j; have hcs := congrArg (fun τ ↦ τ j.castSucc) h
  simp only [permExtendLast_castSucc, Fin.castSucc_inj] at hcs; exact congrArg Fin.val hcs

private theorem ratMergedVarFin_congr {K : Type*} {L₁ K₂ L₂ L₁' K₂' L₂' : ℕ}
    {vI : Fin L₁ → K} {u : Fin K₂ → K} {vII : Fin L₂ → K}
    {vI' : Fin L₁' → K} {u' : Fin K₂' → K} {vII' : Fin L₂' → K}
    {i : Fin (L₁ + K₂ + L₂)} {j : Fin (L₁' + K₂' + L₂')} (hij : i.1 = j.1)
    (hL₁ : L₁ = L₁') (hK₂ : K₂ = K₂') (hL₂ : L₂ = L₂')
    (hvI : ∀ a b, a.1 = b.1 → vI a = vI' b) (hu : ∀ a b, a.1 = b.1 → u a = u' b)
    (hvII : ∀ a b, a.1 = b.1 → vII a = vII' b) :
    mergedVarFin vI u vII i = mergedVarFin vI' u' vII' j := by
  subst hL₁ hK₂ hL₂; obtain rfl : i = j := Fin.ext hij
  simp only [mergedVarFin_def]; split_ifs
  · exact hvI _ _ rfl
  · exact hu _ _ rfl
  · exact hvII _ _ rfl

private def initPermEquiv {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) ≤ 1) :
    ((p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) ≃
      ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) where
  toFun σ' := Fin.lastCases 1 (fun r ↦ Equiv.permCongr (finCastEquiv (initK_apply k r)) (σ' r))
  invFun σ r := Equiv.permCongr (finCastEquiv (initK_apply k r).symm) (σ r.castSucc)
  left_inv σ' := funext fun r ↦ by
    dsimp only; rw [Fin.lastCases_castSucc, permCongr_finCastEquiv_cancel]
  right_inv σ := funext (Fin.lastCases (by
    ext a; have ha := a.2; have hσa := (σ (Fin.last (m' + 1)) a).2
    simp only [Fin.lastCases_last, Equiv.Perm.coe_one, id_eq]; omega) fun r ↦ by
    dsimp only; rw [Fin.lastCases_castSucc, permCongr_finCastEquiv_cancel])

private theorem initPermEquiv_castSucc_val {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) ≤ 1)
    (σ' : (p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p)))
    (r : Fin (m' + 1)) (a : Fin (initK k r)) (b : Fin (k r.castSucc)) (hab : a.1 = b.1) :
    (initPermEquiv k hk σ' r.castSucc b).1 = (σ' r a).1 := by
  simp only [initPermEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.permCongr_apply,
    finCastEquiv, Fin.val_cast]
  exact congrArg (fun x ↦ (σ' r x).1) (Fin.ext hab.symm)

private theorem ratLayerWeight_init_mid {K : Type*} [Field K] {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) ≤ 1) (L_I L_II : Fin (m' + 1) → ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (σ' : (p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) (q' : Fin m')
    {pos1 : Fin (k q'.castSucc.castSucc) → ℕ} {pos2 : Fin (initK k q'.castSucc) → ℕ}
    (hpos : ∀ (a : Fin (initK k q'.castSucc)) (b : Fin (k q'.castSucc.castSucc)),
      a.1 = b.1 → pos1 b = pos2 a) :
    ratLayerWeight (x q'.castSucc.castSucc ∘ initPermEquiv k hk σ' q'.castSucc.castSucc)
        (mergedVarFin (y_I q'.castSucc)
          (x q'.castSucc.succ ∘ initPermEquiv k hk σ' q'.castSucc.succ) (y_II q'.castSucc))
        pos1 =
      ratLayerWeight ((fun r a ↦ x r.castSucc (Fin.cast (initK_apply k r) a)) q'.castSucc ∘
          σ' q'.castSucc)
        (mergedVarFin ((fun r j ↦ y_I r.castSucc (Fin.cast (initL_I_apply L_I r) j)) q')
          ((fun r a ↦ x r.castSucc (Fin.cast (initK_apply k r) a)) q'.succ ∘ σ' q'.succ)
          ((fun r j ↦ y_II r.castSucc (Fin.cast (initL_II_apply L_II r) j)) q'))
        pos2 := by
  have hK₂ : k q'.castSucc.succ = initK k q'.succ := by rw [Fin.succ_castSucc, initK_apply]
  exact ratLayerWeight_congr (initK_apply k q'.castSucc).symm
    (by rw [initL_I_apply, initL_II_apply, initK_apply, Fin.succ_castSucc])
    (fun a b hab ↦ congrArg (x q'.castSucc.castSucc) (Fin.ext
      (initPermEquiv_castSucc_val k hk σ' q'.castSucc b a hab.symm)))
    (fun _ _ hij ↦ ratMergedVarFin_congr hij (initL_I_apply L_I q').symm hK₂
      (initL_II_apply L_II q').symm (fun a b hab ↦ congrArg (y_I q'.castSucc) (Fin.ext hab))
      (fun a b hab ↦ congrArg (x q'.castSucc.succ) (Fin.ext
        (initPermEquiv_castSucc_val k hk σ' q'.succ b a hab.symm)))
      (fun a b hab ↦ congrArg (y_II q'.castSucc) (Fin.ext hab)))
    (fun a b hab ↦ hpos b a hab.symm)

end WRatHelpers

section WRatPoly

/-- Univariate polynomial in `y_top (Fin.last L')` representing `W_rat` over `[Field K]`,
replacing the last top-layer parameter by `Polynomial.X` while keeping all remaining terms as
constant polynomials. -/
noncomputable def W_ratTopPoly {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) : Polynomial K :=
  let yPoly := Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    Polynomial.C (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          i.1 + 1 < elemTildeI L_I L_II (L' + 1) I q a), (x q.castSucc (σ q.castSucc a) -
            mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          elemTildeI L_I L_II (L' + 1) I q a < i.1 + 1), (x q.castSucc (σ q.castSucc a) -
            mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
      (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
        (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
          (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
    ((∏ a : Fin (k (Fin.last m)),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) - yPoly i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
        (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) - yPoly i + 1))) *
      Polynomial.C (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
        (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
          (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b)) else 1))

theorem W_ratTopPoly_def {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) :
    W_ratTopPoly k L_I L_II L' x y_I y_II y_top I =
      let yPoly := Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        Polynomial.C (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              i.1 + 1 < elemTildeI L_I L_II (L' + 1) I q a), (x q.castSucc (σ q.castSucc a) -
                mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              elemTildeI L_I L_II (L' + 1) I q a < i.1 + 1), (x q.castSucc (σ q.castSucc a) -
                mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
          (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
            (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
              (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
        ((∏ a : Fin (k (Fin.last m)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
              i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
            (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) - yPoly i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
              elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
            (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) - yPoly i + 1))) *
          Polynomial.C (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
            (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
              (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b))
            else 1)) := by rfl

@[simp]
theorem W_ratTopPoly_eval {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) (w : K) :
    (W_ratTopPoly k L_I L_II L' x y_I y_II y_top I).eval w =
      W_rat k L_I L_II (L' + 1) x y_I y_II (Function.update y_top (Fin.last L') w) I := by
  rw [W_ratTopPoly_def, W_rat_def]; dsimp only
  change Polynomial.evalRingHom w _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [map_mul, map_mul]
  refine congrArg₂ (· * ·) (by rw [Polynomial.coe_evalRingHom, Polynomial.eval_C])
    (congrArg₂ (· * ·) ?_ (by rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]))
  rw [map_prod]; refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [map_mul, map_prod, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  · rw [map_sub]; by_cases hi : i = Fin.last L' <;> simp [Polynomial.coe_evalRingHom, hi]
  · rw [map_add, map_sub, map_one]
    by_cases hi : i = Fin.last L' <;> simp [Polynomial.coe_evalRingHom, hi]

/-- Case A degree bound for `W_rat` in the last top-layer parameter `y_top (Fin.last L')`. -/
theorem W_rat_natDegree_le {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (W_ratTopPoly k L_I L_II L' x y_I y_II y_top I).natDegree ≤ k (Fin.last m) - 1 := by
  have hkpos := k_last_pos_of_mem hI hmem
  let aLast : Fin (k (Fin.last m)) := ⟨k (Fin.last m) - 1, by omega⟩
  have haLast_eq : elemI I (Fin.last m) aLast = topRightCoord L_I (L' + 1) :=
    elemI_last_eq_topRightCoord hI hmem (by simp [aLast]; omega)
  rw [W_ratTopPoly_def]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_; rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_mul_le).trans ?_; rw [Polynomial.natDegree_C, add_zero]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hfac : ∀ a : Fin (k (Fin.last m)),
      ((∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
          (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) -
            Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
            elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
          (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) -
            Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X i + 1))).natDegree ≤
        if a = aLast then 0 else 1 := by
    intro a; have hmem_hat := elemI_last_mem_hatI hI a
    have hpos_le : elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) ≤ L' + 1 := by
      rw [topRightCoord_def, leftOffset_last] at hmem_hat; rw [leftOffset_last]; omega
    have hdeg1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) - Function.update
          (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X i)).natDegree ≤ 0 := by
      refine (Polynomial.natDegree_prod_le _ _).trans
        (Nat.le_zero.mpr (Finset.sum_eq_zero fun i hi ↦ ?_))
      have hi' := (Finset.mem_filter.mp hi).2
      have hne : i ≠ Fin.last L' := fun h ↦ by subst h; simp only [Fin.val_last] at hi'; omega
      rw [Function.update_of_ne hne, Function.comp_apply, ← Polynomial.C_sub,
        Polynomial.natDegree_C]
    refine (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add hdeg1 ?_).trans_eq (zero_add _))
    by_cases ha : a = aLast
    · subst ha; rw [ite_eq_left rfl, Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by
        rw [haLast_eq, topRightCoord_def, leftOffset_last]; have := i.2; omega),
        Finset.prod_empty, Polynomial.natDegree_one]
    · rw [ite_eq_right ha]; refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hdeg2 : ∀ i : Fin (L' + 1),
          (Polynomial.C (x (Fin.last m) (σ (Fin.last m) a)) -
            Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X i + 1).natDegree ≤
            if i = Fin.last L' then 1 else 0 := fun i ↦ by
        by_cases hi : i = Fin.last L'
        · subst hi; rw [ite_eq_left rfl, Function.update_self, Polynomial.natDegree_add_one]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)) Polynomial.natDegree_X_le)
        · rw [ite_eq_right hi, Function.update_of_ne hi, Function.comp_apply, ← Polynomial.C_1,
            ← Polynomial.C_sub, ← Polynomial.C_add, Polynomial.natDegree_C]
      exact (Finset.sum_le_sum fun i _ ↦ hdeg2 i).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)).trans (by simp))
  refine (Finset.sum_le_sum fun a _ ↦ hfac a).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
    show (Finset.univ.filter fun a : Fin (k (Fin.last m)) ↦ a ≠ aLast) =
      Finset.univ.erase aLast from by ext a; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ aLast), Finset.card_fin]

end WRatPoly

/-! ### 2. Permutation, Case B, initial condition, and empty-top-layer properties -/

section WRatBaseProperties

/-- Permutation symmetry of `W_rat` in `x (Fin.last m)`. -/
theorem W_rat_perm_top {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (τ : Equiv.Perm (Fin (k (Fin.last m)))) :
    W_rat k L_I L_II L_top (Function.update x (Fin.last m) (x (Fin.last m) ∘ τ))
        y_I y_II y_top I =
      W_rat k L_I L_II L_top x y_I y_II y_top I := by
  let e : ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) ≃
      ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :=
    { toFun := fun σ ↦ Function.update σ (Fin.last m) (τ⁻¹ * σ (Fin.last m))
      invFun := fun σ ↦ Function.update σ (Fin.last m) (τ * σ (Fin.last m))
      left_inv := fun σ ↦ by ext p; by_cases hp : p = Fin.last m <;> simp [hp]
      right_inv := fun σ ↦ by ext p; by_cases hp : p = Fin.last m <;> simp [hp] }
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : ∀ p : Fin (m + 1),
      Function.update x (Fin.last m) (x (Fin.last m) ∘ τ) p ∘ (e σ) p = x p ∘ σ p := fun p ↦ by
    by_cases hp : p = Fin.last m
    · subst hp; ext a; simp [e]
    · simp [e, hp]
  congr 1
  · exact Finset.prod_congr rfl fun q _ ↦ by rw [hcomp q.castSucc, hcomp q.succ]
  · rw [hcomp (Fin.last m)]

/-- Case B rightmost-column freezing for `W_rat` (Proposition 2.5). -/
theorem W_rat_caseB {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    W_rat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ a : Fin (k (Fin.last m)), (x (Fin.last m) a - y_top (Fin.last L') + 1)) *
        W_rat k L_I L_II L' x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I) := by
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hlow : ∀ q, elemTildeI L_I L_II (L' + 1) I q =
      elemTildeI L_I L_II L' (caseBLabel L_I (L' + 1) I) q :=
    fun q ↦ funext fun a ↦ (elemTildeI_caseBLabel (Nat.succ_pos L') hI hnot q a).symm
  simp_rw [hlow]; rw [← mul_assoc, mul_comm (∏ a : Fin (k (Fin.last m)), _), mul_assoc]; congr 1
  rw [ratLayerWeight, ratLayerWeight]
  have hpos_le : ∀ a : Fin (k (Fin.last m)),
      elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) ≤ L' := fun a ↦ by
    have hlt := lt_topRightCoord_of_mem_I_last hI hnot (elemI_mem hI (Fin.last m) a)
    rw [topRightCoord_def] at hlt; rw [leftOffset_last]; omega
  rw [← mul_assoc (∏ a : Fin (k (Fin.last m)), (x (Fin.last m) a - y_top (Fin.last L') + 1))]
  congr 1
  rw [← Equiv.prod_comp (σ (Fin.last m)) (fun a ↦ x (Fin.last m) a - y_top (Fin.last L') + 1),
    ← Finset.prod_mul_distrib]; dsimp only [Function.comp_apply]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [prod_filter_fin_succ_lt ((hpos_le a).trans (Nat.le_succ L')),
    prod_filter_fin_succ_gt (hpos_le a), elemI_caseBLabel_last]; simp only [Fin.init_def]; ring

/-- Initial-condition reduction for `W_rat` with `m = m' + 1` layers (Proposition 2.6). -/
theorem W_rat_initCond {K : Type*} [Field K] {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) = 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    W_rat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ j : Fin L', (x (Fin.last (m' + 1)) a0 - y_top j.castSucc)) *
        W_rat (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
            (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) := by
  dsimp only
  let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
  have ha0_eq : ∀ a : Fin (k (Fin.last (m' + 1))), a = a0 := fun a ↦
    Fin.ext (by have := a.2; simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  let e := initPermEquiv k hk.le
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, ← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have htop : ratLayerWeight (x (Fin.last (m' + 1)) ∘ (e σ') (Fin.last (m' + 1))) y_top
        (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) =
      ∏ j : Fin L', (x (Fin.last (m' + 1)) a0 - y_top j.castSucc) := by
    rw [ratLayerWeight_one hk]
    have hpos : elemI I (Fin.last (m' + 1)) a0 - leftOffset L_I (Fin.last (m' + 1)) = L' + 1 := by
      rw [elemI_last_eq_topRightCoord hI hmem (by simp [a0, hk]), topRightCoord_def,
        leftOffset_last]; omega
    simp only [Function.comp_apply]
    rw [hpos, ha0_eq ((e σ') (Fin.last (m' + 1)) a0), prod_filter_fin_succ_top,
      prod_filter_fin_succ_gt_top, mul_one]
  rw [htop]; conv_lhs => rw [Fin.prod_univ_castSucc]
  rw [mul_comm _ (∏ j : Fin L', _)]; congr 1; congr 1
  · exact Finset.prod_congr rfl fun q' _ ↦ ratLayerWeight_init_mid k hk.le L_I L_II x y_I y_II σ' q'
      fun a b hab ↦ (elemTildeI_initCondLabel (Nat.succ_pos L') hI hk hmem q' hab).symm
  · have hK₂ : k (Fin.last m').succ = 1 := by rw [Fin.succ_last, hk]
    exact ratLayerWeight_congr (initK_apply k (Fin.last m')).symm
      (by rw [initL_top_def, Fin.succ_last, hk])
      (fun a b hab ↦ congrArg (x (Fin.last m').castSucc)
        (Fin.ext (initPermEquiv_castSucc_val k hk.le σ' (Fin.last m') b a hab.symm)))
      (fun i j hij ↦ by
        dsimp only [Function.comp_apply]
        refine ratMergedVarFin_congr hij rfl hK₂ rfl
          (fun a b hab ↦ congrArg (y_I (Fin.last m')) (Fin.ext hab)) (fun a _ _ ↦ ?_)
          (fun a b hab ↦ congrArg (y_II (Fin.last m')) (Fin.ext hab))
        have heq : (Fin.last m').succ = Fin.last (m' + 1) := Fin.succ_last m'
        cases heq; exact congrArg (x (Fin.last (m' + 1))) (ha0_eq _))
      fun a b hab ↦ by
        rw [elemI_initCondLabel_last (L_top := L' + 1) (Nat.succ_pos L') hI hk hmem hab.symm]
        omega

/-- Initial-condition evaluation for `W_rat` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem W_rat_zero_initCond {K : Type*} [Field K] (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    W_rat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      ∏ j : Fin L', (x 0 a0 - y_top j.castSucc) := by
  dsimp only; let a0 : Fin (k 0) := Fin.cast hk.symm 0
  rw [W_rat_eq_sum_prod, Finset.sum_eq_single (fun _ ↦ 1) (fun σ _ hne ↦ by
      exfalso; apply hne; ext p a; obtain rfl : p = 0 := Fin.eq_zero p
      have := a.2; have := (σ 0 a).2; simp; omega) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Fin.prod_univ_zero, one_mul, Fin.last_zero, ratLayerWeight_one hk]
  have hmem' : topRightCoord (fun q : Fin 0 ↦ Fin.elim0 q) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hpos : elemI I 0 a0 - leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0 = L' + 1 := by
    change elemI I (Fin.last 0) a0 - leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0 = L' + 1
    rw [elemI_last_eq_topRightCoord hI hmem' (a := a0) (by simp [a0, hk]), topRightCoord_def,
      leftOffset_zero, Fin.sum_univ_zero]; omega
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  rw [hpos, prod_filter_fin_succ_top, prod_filter_fin_succ_gt_top, mul_one]

/-- Empty-top-layer reduction for `W_rat` with `m = m' + 1` layers and `L_top = 0`. -/
theorem W_rat_topZero {K : Type*} [Field K] {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (L_I L_II : Fin (m' + 1) → ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (y_top : Fin 0 → K) (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    W_rat k L_I L_II 0 x y_I y_II y_top I =
      W_rat (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) := by
  have hk : k (Fin.last (m' + 1)) = 0 := (eq_empty_of_L_top_zero hI rfl).2
  let e := initPermEquiv k (by omega)
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have htop : ratLayerWeight (x (Fin.last (m' + 1)) ∘ (e σ') (Fin.last (m' + 1))) y_top
        (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1))) = 1 := by
    rw [ratLayerWeight, Finset.univ_eq_empty_iff.mpr ⟨fun a ↦ absurd a.2 (by omega)⟩,
      Finset.prod_empty, Finset.prod_empty, mul_one]
  rw [htop, mul_one, Fin.prod_univ_castSucc]; congr 1
  · exact Finset.prod_congr rfl fun q' _ ↦ ratLayerWeight_init_mid k (by omega) L_I L_II x y_I y_II
      σ' q' fun a b hab ↦ (elemTildeI_topZeroLabel L_I L_II I q' hab).symm
  · have hK₂ : k (Fin.last m').succ = 0 := by rw [Fin.succ_last, hk]
    exact ratLayerWeight_congr (initK_apply k (Fin.last m')).symm
      (by rw [topZeroL_top_def, Fin.succ_last, hk, add_zero])
      (fun a b hab ↦ congrArg (x (Fin.last m').castSucc)
        (Fin.ext (initPermEquiv_castSucc_val k (by omega) σ' (Fin.last m') b a hab.symm)))
      (fun _ _ hij ↦ by
        dsimp only [Function.comp_apply]
        exact ratMergedVarFin_congr hij rfl hK₂ rfl
          (fun a b hab ↦ congrArg (y_I (Fin.last m')) (Fin.ext hab))
          (fun _ b ↦ absurd b.2 (by omega))
          (fun a b hab ↦ congrArg (y_II (Fin.last m')) (Fin.ext hab)))
      fun a b hab ↦ by rw [elemI_topZeroLabel_last hI hab.symm]; omega

/-- Empty-top-layer evaluation for `W_rat` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem W_rat_zero_topZero {K : Type*} [Field K] (k : Fin 1 → ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin 0 → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I) :
    W_rat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I = 1 := by
  have hk : k 0 = 0 := (eq_empty_of_L_top_zero hI rfl).2
  rw [W_rat_eq_sum_prod, Finset.sum_eq_single (fun _ ↦ 1) (fun σ _ hne ↦ by
      exfalso; apply hne; ext p a; obtain rfl : p = 0 := Fin.eq_zero p; exact absurd a.2 (by omega))
    (fun h ↦ absurd (Finset.mem_univ _) h), Fin.prod_univ_zero, one_mul, Fin.last_zero,
    ratLayerWeight, Finset.univ_eq_empty_iff.mpr ⟨fun a ↦ absurd a.2 (by omega)⟩,
    Finset.prod_empty, Finset.prod_empty, mul_one]

end WRatBaseProperties

/-! ### 3. Case A hook-freezing recursion and Theorem 2.3 (`psiRat = W_rat`) -/

section WRatCaseA

private theorem ratLayerWeight_top_caseA_zero {K : Type*} [Field K] {k' L' : ℕ}
    (zM : Fin (k' + 1) → K) (y_top : Fin (L' + 1) → K) (pos : Fin (k' + 1) → ℕ)
    (hpos_lt : ∀ a : Fin k', pos a.castSucc ≤ L')
    (hy : y_top (Fin.last L') = zM (Fin.last k') + 1)
    (σ_M : Equiv.Perm (Fin (k' + 1))) (hne : σ_M (Fin.last k') ≠ Fin.last k') :
    ratLayerWeight (zM ∘ σ_M) y_top pos = 0 := by
  obtain ⟨a, ha⟩ := σ_M.surjective (Fin.last k')
  have hal : a ≠ Fin.last k' := fun h ↦ hne ((congrArg σ_M h.symm).trans ha)
  obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last hal
  rw [ratLayerWeight]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a'.castSucc) ?_) _
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_filter.mpr
    ⟨Finset.mem_univ (Fin.last L'), by simp only [Fin.val_last]; have := hpos_lt a'; omega⟩) ?_)
  simp [ha, hy]

private theorem ratLayerWeight_caseA_zero_of_ne {K : Type*} [Field K] {k_last k' L' : ℕ}
    (hk : k_last = k' + 1) (x_last : Fin k_last → K) (y_top : Fin (L' + 1) → K)
    (pos_raw : Fin k_last → ℕ)
    (hpos_lt : ∀ a : Fin k', pos_raw (Fin.cast hk.symm a.castSucc) ≤ L')
    (hy : y_top (Fin.last L') = x_last (Fin.cast hk.symm (Fin.last k')) + 1)
    (σ_last : Equiv.Perm (Fin k_last))
    (hne : σ_last (Fin.cast hk.symm (Fin.last k')) ≠ Fin.cast hk.symm (Fin.last k')) :
    ratLayerWeight (x_last ∘ σ_last) y_top pos_raw = 0 := by
  let eK : Fin (k' + 1) ≃ Fin k_last := finCastEquiv hk.symm
  have hne' : (Equiv.permCongr eK.symm) σ_last (Fin.last k') ≠ Fin.last k' := fun h ↦
    hne (by simpa [eK, finCastEquiv, Equiv.permCongr_apply] using congrArg eK h)
  have hc : ratLayerWeight (x_last ∘ σ_last) y_top pos_raw =
      ratLayerWeight ((x_last ∘ eK) ∘ (Equiv.permCongr eK.symm) σ_last) y_top (pos_raw ∘ eK) :=
    ratLayerWeight_congr hk rfl
      (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; simp [Equiv.permCongr_apply])
      (fun _ _ h ↦ congrArg y_top (Fin.ext h))
      (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
  rw [hc]; exact ratLayerWeight_top_caseA_zero (x_last ∘ eK) y_top (pos_raw ∘ eK) hpos_lt hy _ hne'

private theorem ratLayerWeight_top_caseA_succ {K : Type*} [Field K] {k' L' : ℕ}
    (zM : Fin (k' + 1) → K) (hz : Function.Injective zM) (y_top : Fin (L' + 1) → K)
    (pos : Fin (k' + 1) → ℕ) (hpos_last : pos (Fin.last k') = L' + 1)
    (hpos_lt : ∀ a : Fin k', pos a.castSucc ≤ L')
    (hy : y_top (Fin.last L') = zM (Fin.last k') + 1)
    (σ_M : Equiv.Perm (Fin (k' + 1))) (hσ : σ_M (Fin.last k') = Fin.last k') :
    let σ'_M : Equiv.Perm (Fin k') := permRestrictLast σ_M hσ
    ratLayerWeight (zM ∘ σ_M) y_top pos =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        ratLayerWeight (zM ∘ Fin.castSucc ∘ σ'_M) (Fin.init y_top) (pos ∘ Fin.castSucc) := by
  dsimp only; let σ'_M : Equiv.Perm (Fin k') := permRestrictLast σ_M hσ
  have hσ_cast : ∀ a : Fin k', σ_M a.castSucc = (σ'_M a).castSucc := fun a ↦
    (permRestrictLast_castSucc σ_M hσ a).symm
  rw [ratLayerWeight, ratLayerWeight]; conv_lhs => arg 1; rw [Fin.prod_univ_castSucc]
  have hmain_fac : (∏ a : Fin k',
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a.castSucc),
            (zM (σ_M a.castSucc) - y_top i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos a.castSucc < i.1 + 1),
            (zM (σ_M a.castSucc) - y_top i + 1))) =
      (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) * ∏ a : Fin k',
          (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ i.1 + 1 < (pos ∘ Fin.castSucc) a),
              (zM (σ'_M a).castSucc - Fin.init y_top i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ (pos ∘ Fin.castSucc) a < i.1 + 1),
              (zM (σ'_M a).castSucc - Fin.init y_top i + 1)) := by
    rw [← Equiv.prod_comp σ'_M (fun x ↦ zM x.castSucc - zM (Fin.last k')),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hσ_cast a, prod_filter_fin_succ_lt ((hpos_lt a).trans (Nat.le_succ L')),
      prod_filter_fin_succ_gt (hpos_lt a), hy]
    simp only [Fin.init_def, Function.comp_apply]; ring
  have hsplit : ∀ a : Fin k',
      (∏ b : Fin (k' + 1), if a.castSucc < b then
        (zM (σ_M a.castSucc) - zM (σ_M b) - 1) / (zM (σ_M a.castSucc) - zM (σ_M b)) else 1) =
      ((zM (σ'_M a).castSucc - zM (Fin.last k') - 1) /
          (zM (σ'_M a).castSucc - zM (Fin.last k'))) *
        ∏ b : Fin k', if a < b then
          (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc - 1) /
            (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) else 1 := fun a ↦ by
    rw [Fin.prod_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last a), hσ, hσ_cast a, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun b _ ↦ by simp [hσ_cast b, Fin.castSucc_lt_castSucc_iff]
  have hvand :
      (∏ a : Fin (k' + 1), ∏ b : Fin (k' + 1),
        if a < b then (zM (σ_M a) - zM (σ_M b) - 1) / (zM (σ_M a) - zM (σ_M b)) else 1) =
      (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1) /
          (zM a.castSucc - zM (Fin.last k'))) *
        ∏ a : Fin k', ∏ b : Fin k', if a < b then
          (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc - 1) /
            (zM (σ'_M a).castSucc - zM (σ'_M b).castSucc) else 1 := by
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun b _ ↦
      ite_eq_right (not_lt_of_ge (Fin.le_last b))), mul_one]
    simp_rw [hsplit, Finset.prod_mul_distrib]; congr 1
    exact Equiv.prod_comp σ'_M (fun x ↦
      (zM x.castSucc - zM (Fin.last k') - 1) / (zM x.castSucc - zM (Fin.last k')))
  have hcancel :
      (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k'))) * (∏ a : Fin k',
        (zM a.castSucc - zM (Fin.last k') - 1) / (zM a.castSucc - zM (Fin.last k'))) =
      ∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun a _ ↦
      mul_div_cancel₀ _ (sub_ne_zero.mpr fun h ↦ (Fin.castSucc_lt_last a).ne (hz h))
  conv_lhs =>
    arg 1; arg 2; dsimp only [Function.comp_apply]
    rw [hσ, hpos_last, prod_filter_fin_succ_top, prod_filter_fin_succ_gt_top, mul_one]
  simp only [Function.comp_apply] at hmain_fac hvand ⊢; rw [hmain_fac, hvand, ← hcancel]; ring

private theorem ratLayerWeight_caseA_succ_main {K : Type*} [Field K] {k_last k_new k' L' : ℕ}
    (hk : k_last = k' + 1) (hkNew : k_new = k') (x_last : Fin k_last → K)
    (hx : Function.Injective x_last) (xNew_last : Fin k_new → K)
    (hxNew : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → xNew_last a = x_last b)
    (y_top : Fin (L' + 1) → K)
    (hy : y_top (Fin.last L') = x_last (Fin.cast hk.symm (Fin.last k')) + 1)
    (pos_raw : Fin k_last → ℕ) (pos_new : Fin k_new → ℕ)
    (hpos_last : pos_raw (Fin.cast hk.symm (Fin.last k')) = L' + 1)
    (hpos_lt : ∀ a : Fin k', pos_raw (Fin.cast hk.symm a.castSucc) ≤ L')
    (hpos_eq : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → pos_new a = pos_raw b)
    (τ_last : Equiv.Perm (Fin k_new)) :
    let eK := finCastEquiv hk.symm
    let eNew := finCastEquiv hkNew.symm
    let σ_last := (Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) τ_last))
    let zM : Fin (k' + 1) → K := x_last ∘ Fin.cast hk.symm
    ratLayerWeight (x_last ∘ σ_last) y_top pos_raw =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        ratLayerWeight (xNew_last ∘ τ_last) (Fin.init y_top) pos_new := by
  dsimp only; let eK := finCastEquiv hk.symm; let eNew := finCastEquiv hkNew.symm
  let τ_M := (Equiv.permCongr eNew.symm) τ_last; let σ_M := permExtendLast τ_M
  let zM : Fin (k' + 1) → K := x_last ∘ Fin.cast hk.symm
  have hσ_fix : σ_M (Fin.last k') = Fin.last k' := permExtendLast_last τ_M
  have hlhs : ratLayerWeight (x_last ∘ (Equiv.permCongr eK) σ_M) y_top pos_raw =
      ratLayerWeight (zM ∘ σ_M) y_top (pos_raw ∘ eK) := ratLayerWeight_congr hk rfl
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; simp [zM, Equiv.permCongr_apply, eK,
      finCastEquiv])
    (fun _ _ h ↦ congrArg y_top (Fin.ext h))
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
  have hrhs : ratLayerWeight (zM ∘ Fin.castSucc ∘ permRestrictLast σ_M hσ_fix) (Fin.init y_top)
        ((pos_raw ∘ eK) ∘ Fin.castSucc) =
      ratLayerWeight (xNew_last ∘ τ_last) (Fin.init y_top) pos_new := by
    rw [permRestrictLast_permExtendLast τ_M hσ_fix]
    refine ratLayerWeight_congr hkNew.symm rfl ?_
      (fun _ _ h ↦ congrArg (Fin.init y_top) (Fin.ext h)) ?_
    · intro a b hab; obtain rfl : b = eNew a := Fin.ext hab.symm
      simp only [Function.comp_apply, τ_M, Equiv.permCongr_apply, zM]; exact (hxNew _ _ rfl).symm
    · intro a b hab; obtain rfl : b = eNew a := Fin.ext hab.symm; exact (hpos_eq _ _ rfl).symm
  exact hlhs.trans ((ratLayerWeight_top_caseA_succ zM (hx.comp (Fin.cast_injective hk.symm)) y_top
    (pos_raw ∘ eK) hpos_last hpos_lt hy σ_M hσ_fix).trans (by rw [hrhs]))

/-- Case A hook-freezing recursion for `W_rat` with `m = m' + 1` layers (Proposition 2.4). -/
theorem W_rat_caseA_succ {K : Type*} [Field K] {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hy : y_top (Fin.last L') = x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) + 1)
    (hx : Function.Injective (x (Fin.last (m' + 1))))
    (xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K)
    (hxNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x (Fin.last (m' + 1)) b)
    (hxNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → xNew q.castSucc a = x q.castSucc b)
    (y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K)
    (hyII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
        (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_II (Fin.last m')) idx')
    (hyII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
      (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
      y_IINew q.castSucc idx = y_II q.castSucc idx') :
    let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    W_rat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        W_rat (caseAK k) L_I (caseAL_II L_II) L' xNew y_I y_IINew (Fin.init y_top)
          (caseALabel L_I (L' + 1) I) := by
  dsimp only
  let eK : Fin (k' + 1) ≃ Fin (k (Fin.last (m' + 1))) := finCastEquiv hk.symm
  have hkNew_last : caseAK k (Fin.last (m' + 1)) = k' := by rw [caseAK_last, hk]; omega
  let eNew : Fin k' ≃ Fin (caseAK k (Fin.last (m' + 1))) := finCastEquiv hkNew_last.symm
  let eCast (r : Fin (m' + 1)) : Fin (caseAK k r.castSucc) ≃ Fin (k r.castSucc) :=
    finCastEquiv (caseAK_castSucc k r)
  have hpos_last : elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) -
      leftOffset L_I (Fin.last (m' + 1)) = L' + 1 := by
    change elemI I (Fin.last (m' + 1)) ⟨k', _⟩ - leftOffset L_I (Fin.last (m' + 1)) = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem hk, topRightCoord_def, leftOffset_last]; omega
  have hpos_lt : ∀ a : Fin k', elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm a.castSucc) -
      leftOffset L_I (Fin.last (m' + 1)) ≤ L' := fun a ↦ by
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem (a := Fin.cast hk.symm a.castSucc)
      (Nat.lt_of_lt_of_eq (Nat.succ_lt_succ a.2) hk.symm)
    simp only [topRightCoord_def] at hlt; rw [leftOffset_last]; omega
  let S : Finset ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) :=
    Finset.univ.filter fun σ ↦ σ (Fin.last (m' + 1)) (eK (Fin.last k')) = eK (Fin.last k')
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ S) fun σ _ hσ ↦ by
      have hne : σ (Fin.last (m' + 1)) (eK (Fin.last k')) ≠ eK (Fin.last k') := fun h ↦
        hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ratLayerWeight_caseA_zero_of_ne hk _ _ _ hpos_lt hy _ hne, mul_zero]]
  symm; refine Finset.sum_bij (fun τ _ ↦ Fin.lastCases
      ((Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) (τ (Fin.last (m' + 1))))))
      (fun r ↦ (Equiv.permCongr (eCast r)) (τ r.castSucc))) ?_ ?_ ?_ ?_
  · intro τ _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [Fin.lastCases_last, Equiv.permCongr_apply]
  · intro τ₁ _ τ₂ _ heq; ext p a; refine Fin.lastCases (fun a ↦ ?_) (fun r a ↦ ?_) p a
    · have htop := congrFun heq (Fin.last (m' + 1)); simp only [Fin.lastCases_last] at htop
      exact congrArg (fun f : Equiv.Perm _ ↦ (f a).1) ((Equiv.permCongr eNew.symm).injective
        (permExtendLast_injective ((Equiv.permCongr eK).injective htop)))
    · have hcast := congrFun heq r.castSucc; simp only [Fin.lastCases_castSucc] at hcast
      exact congrArg Fin.val (congrArg (fun f : Equiv.Perm _ ↦ f a)
        ((Equiv.permCongr (eCast r)).injective hcast))
  · intro σ hσ; rw [Finset.mem_filter] at hσ
    have hfix : (Equiv.permCongr eK.symm) (σ (Fin.last (m' + 1))) (Fin.last k') = Fin.last k' := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm]; exact eK.symm_apply_eq.mpr hσ.2
    refine ⟨Fin.lastCases ((Equiv.permCongr eNew) (permRestrictLast ((Equiv.permCongr eK.symm)
        (σ (Fin.last (m' + 1)))) hfix))
      (fun r ↦ (Equiv.permCongr (eCast r).symm) (σ r.castSucc)), Finset.mem_univ _, ?_⟩
    ext p a; refine Fin.lastCases (fun a ↦ ?_) (fun r a ↦ ?_) p a
    · dsimp only; simp only [Fin.lastCases_last]; rw [permCongr_symm_cancel]
      obtain ⟨b, rfl⟩ := eK.surjective a; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      refine Fin.lastCases (by rw [permExtendLast_last, hσ.2]) (fun j ↦ ?_) b
      rw [permExtendLast_castSucc, permRestrictLast_castSucc, Equiv.permCongr_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
    · dsimp only; simp only [Fin.lastCases_castSucc]; rw [permCongr_cancel_symm]
  · intro τ _
    let τ_M : Equiv.Perm (Fin k') := (Equiv.permCongr eNew.symm) (τ (Fin.last (m' + 1)))
    let σ : (p : Fin (m' + 2)) → Equiv.Perm (Fin (k p)) := Fin.lastCases
      ((Equiv.permCongr eK) (permExtendLast τ_M))
      (fun r ↦ (Equiv.permCongr (eCast r)) (τ r.castSucc))
    have htop := ratLayerWeight_caseA_succ_main hk hkNew_last (x (Fin.last (m' + 1))) hx
      (xNew (Fin.last (m' + 1))) hxNew_last y_top hy
      (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1)))
      (fun a ↦ elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a -
        leftOffset L_I (Fin.last (m' + 1)))
      hpos_last hpos_lt (fun a b hab ↦ by rw [elemI_caseALabel_last L_I L_II I hI hmem hab])
      (τ (Fin.last (m' + 1)))
    change _ = _ * ratLayerWeight (x (Fin.last (m' + 1)) ∘ σ (Fin.last (m' + 1))) _ _
    rw [show σ (Fin.last (m' + 1)) = (Equiv.permCongr eK) (permExtendLast τ_M) from
      Fin.lastCases_last, htop]
    have hcast_x : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
        a.1 = b.1 → xNew q.castSucc (τ q.castSucc a) = x q.castSucc (σ q.castSucc b) := by
      intro q a b hab; obtain rfl : b = eCast q a := Fin.ext hab.symm
      have hσq : (σ q.castSucc (eCast q a)).1 = (τ q.castSucc a).1 := by
        simp only [σ, Fin.lastCases_castSucc, Equiv.permCongr_apply]
        exact congrArg Fin.val (congrArg (τ q.castSucc) (Equiv.symm_apply_apply (eCast q) a))
      exact hxNew_cast q (τ q.castSucc a) (σ q.castSucc (eCast q a)) hσq.symm
    suffices hlow : (∏ r : Fin (m' + 1), ratLayerWeight (xNew r.castSucc ∘ τ r.castSucc)
          (mergedVarFin (y_I r) (xNew r.succ ∘ τ r.succ) (y_IINew r))
          (elemTildeI L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I) r)) =
        ∏ r : Fin (m' + 1), ratLayerWeight (x r.castSucc ∘ σ r.castSucc)
          (mergedVarFin (y_I r) (x r.succ ∘ σ r.succ) (y_II r))
          (elemTildeI L_I L_II (L' + 1) I r) by
      rw [hlow]; ring
    refine Finset.prod_congr rfl fun r _ ↦ Fin.lastCases ?_ (fun q' ↦ ?_) r
    · refine ratLayerWeight_congr (caseAK_castSucc k (Fin.last m'))
        (by rw [Fin.succ_last, caseAK_last, caseAL_II_last, hk]; omega)
        (fun a b hab ↦ hcast_x (Fin.last m') a b hab) (fun i j hij ↦ ?_)
        (fun a b hab ↦ elemTildeI_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI (Fin.last m') hab)
      have hlen : caseAK k (Fin.last m').succ = k' := by rw [Fin.succ_last, caseAK_last, hk]; omega
      have hlen' : k (Fin.last m').succ = k' + 1 := by rw [Fin.succ_last, hk]
      by_cases hi1 : i.1 < L_I (Fin.last m')
      · let idx : Fin (L_I (Fin.last m')) := ⟨i.1, hi1⟩
        have hi_eq : i = ⟨idx.1, by omega⟩ := rfl
        have hj_eq : j = ⟨idx.1, by omega⟩ := Fin.ext hij.symm
        conv_lhs => rw [hi_eq, mergedVarFin_left]
        conv_rhs => rw [hj_eq, mergedVarFin_left]
      · by_cases hi2 : i.1 < L_I (Fin.last m') + caseAK k (Fin.last m').succ
        · let a : Fin (caseAK k (Fin.last m').succ) := ⟨i.1 - L_I (Fin.last m'), by omega⟩
          let b : Fin (k (Fin.last m').succ) := ⟨i.1 - L_I (Fin.last m'), by omega⟩
          have hi_eq : i = ⟨L_I (Fin.last m') + a.1, by omega⟩ := Fin.ext (by simp [a]; omega)
          have hj_eq : j = ⟨L_I (Fin.last m') + b.1, by omega⟩ := Fin.ext (by simp [b]; omega)
          conv_lhs => rw [hi_eq, mergedVarFin_mid]
          conv_rhs => rw [hj_eq, mergedVarFin_mid]
          have hx_mid : ∀ (p : Fin (m' + 2)) (hp : p = Fin.last (m' + 1)) (a' : Fin (caseAK k p))
              (b' : Fin (k p)), a'.1 = b'.1 → xNew p (τ p a') = x p (σ p b') := by
            rintro _ rfl a' b' hab; have hlt : b'.1 < k' := by omega
            have hae : τ (Fin.last (m' + 1)) a' = eNew (τ_M ⟨b'.1, hlt⟩) := by
              rw [← (Fin.ext hab.symm : eNew ⟨b'.1, hlt⟩ = a')]; simp [τ_M, Equiv.permCongr_apply]
            have hσm : (σ (Fin.last (m' + 1)) b').1 = (τ (Fin.last (m' + 1)) a').1 := by
              simp only [σ, Fin.lastCases_last, Equiv.permCongr_apply,
                show eK.symm b' = (⟨b'.1, hlt⟩ : Fin k').castSucc from rfl,
                permExtendLast_castSucc, hae]; rfl
            exact hxNew_last _ _ hσm.symm
          exact hx_mid (Fin.last m').succ (Fin.succ_last m') a b rfl
        · by_cases hi3 : j.1 < L_I (Fin.last m') + k (Fin.last m').succ
          · let idx : Fin (caseAL_II L_II (Fin.last m')) :=
              ⟨i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ), by omega⟩
            let b : Fin (k (Fin.last m').succ) := ⟨k', by rw [hlen']; omega⟩
            have hi_eq :
                i = ⟨L_I (Fin.last m') + caseAK k (Fin.last m').succ + idx.1, by omega⟩ :=
              Fin.ext (by simp [idx]; omega)
            have hj_eq : j = ⟨L_I (Fin.last m') + b.1, by omega⟩ := Fin.ext (by simp [b]; omega)
            conv_lhs => rw [hi_eq, mergedVarFin_right]
            conv_rhs => rw [hj_eq, mergedVarFin_mid]
            have h0 := hyII_last idx 0 (by simp [idx]; omega); rw [Fin.cons_zero] at h0
            have hx_last : ∀ (p : Fin (m' + 2)) (hp : p = Fin.last (m' + 1)) (b' : Fin (k p)),
                b'.1 = k' → x p (σ p b') = x (Fin.last (m' + 1))
                  (Fin.cast hk.symm (Fin.last k')) := by
              rintro _ rfl b' hb
              have hσlast : σ (Fin.last (m' + 1)) (eK (Fin.last k')) = eK (Fin.last k') := by
                simp [σ, Equiv.permCongr_apply]
              rw [(Fin.ext hb : b' = eK (Fin.last k')), hσlast]; rfl
            exact h0.trans (hx_last (Fin.last m').succ (Fin.succ_last m') b rfl).symm
          · let idx : Fin (caseAL_II L_II (Fin.last m')) :=
              ⟨i.1 - (L_I (Fin.last m') + caseAK k (Fin.last m').succ), by omega⟩
            let idx' : Fin (L_II (Fin.last m')) :=
              ⟨j.1 - (L_I (Fin.last m') + k (Fin.last m').succ), by omega⟩
            have hi_eq :
                i = ⟨L_I (Fin.last m') + caseAK k (Fin.last m').succ + idx.1, by omega⟩ :=
              Fin.ext (by simp [idx]; omega)
            have hj_eq : j = ⟨L_I (Fin.last m') + k (Fin.last m').succ + idx'.1, by omega⟩ :=
              Fin.ext (by simp [idx']; omega)
            conv_lhs => rw [hi_eq, mergedVarFin_right]
            conv_rhs => rw [hj_eq, mergedVarFin_right]
            simpa [Fin.cons_succ] using hyII_last idx idx'.succ (by simp [idx, idx']; omega)
    · have hK₂ : caseAK k q'.castSucc.succ = k q'.castSucc.succ := by
        rw [Fin.succ_castSucc, caseAK_castSucc]
      exact ratLayerWeight_congr (caseAK_castSucc k q'.castSucc)
        (by rw [Fin.succ_castSucc, caseAK_castSucc, caseAL_II_of_ne L_II
          (Fin.castSucc_lt_last q').ne])
        (fun a b hab ↦ hcast_x q'.castSucc a b hab)
        (fun _ _ hij ↦ ratMergedVarFin_congr hij rfl hK₂
          (caseAL_II_of_ne L_II (Fin.castSucc_lt_last q').ne)
          (fun a b h ↦ congrArg (y_I q'.castSucc) (Fin.ext h))
          (fun a b h ↦ hcast_x q'.succ a b h) (fun a b h ↦ hyII_cast q' a b h))
        (fun a b hab ↦ elemTildeI_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI q'.castSucc hab)

/-- Case A hook-freezing recursion for `W_rat` with `m = 0` (`1` layer, $\mathfrak{gl}_2$). -/
theorem W_rat_caseA_zero {K : Type*} [Field K] (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1)
    (L' : ℕ) (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hy : y_top (Fin.last L') = x 0 (Fin.cast hk.symm (Fin.last k')) + 1)
    (hx : Function.Injective (x 0))
    (xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K)
    (hxNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → xNew 0 a = x 0 b) :
    let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
    W_rat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        W_rat (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' xNew
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top)
          (caseALabelZero (L' + 1) I) := by
  dsimp only; let eK : Fin (k' + 1) ≃ Fin (k 0) := finCastEquiv hk.symm
  have hkNew : k 0 - 1 = k' := by omega
  let eNew : Fin k' ≃ Fin (k 0 - 1) := finCastEquiv hkNew.symm
  have hmem' : topRightCoord (fun q : Fin 0 ↦ Fin.elim0 q) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hpos_last : elemI I 0 (Fin.cast hk.symm (Fin.last k')) -
      leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0 = L' + 1 := by
    change elemI I (Fin.last 0) ⟨k', _⟩ - leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0 = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem' hk, topRightCoord_def, leftOffset_zero,
      Fin.sum_univ_zero]; omega
  have hpos_lt : ∀ a : Fin k', elemI I 0 (Fin.cast hk.symm a.castSucc) -
      leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0 ≤ L' := fun a ↦ by
    have hlt : elemI I 0 (Fin.cast hk.symm a.castSucc) <
        topRightCoord (fun q : Fin 0 ↦ Fin.elim0 q) (L' + 1) :=
      elemI_last_lt_topRightCoord_of_mem hI hmem' (a := Fin.cast hk.symm a.castSucc)
        (Nat.lt_of_lt_of_eq (Nat.succ_lt_succ a.2) hk.symm)
    simp only [topRightCoord_def, leftOffset_zero, Fin.sum_univ_zero] at hlt ⊢; omega
  let S : Finset ((p : Fin 1) → Equiv.Perm (Fin (k p))) :=
    Finset.univ.filter fun σ ↦ σ 0 (eK (Fin.last k')) = eK (Fin.last k')
  rw [W_rat_eq_sum_prod, W_rat_eq_sum_prod, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ S) fun σ _ hσ ↦ by
      have hne : σ 0 (eK (Fin.last k')) ≠ eK (Fin.last k') := fun h ↦
        hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [Fin.last_zero, ratLayerWeight_caseA_zero_of_ne hk _ _ _ hpos_lt hy _ hne, mul_zero]]
  symm; refine Finset.sum_bij (fun τ _ p ↦
      Equiv.permCongr (finCastEquiv (congrArg k (Fin.eq_zero p).symm))
        ((Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) (τ 0))))) ?_ ?_ ?_ ?_
  · intro τ _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only; rw [permCongr_finCastEquiv_self]; simp [Equiv.permCongr_apply]
  · intro τ₁ _ τ₂ _ heq; ext p a; obtain rfl : p = 0 := Fin.eq_zero p
    have htop := congrFun heq 0
    rw [permCongr_finCastEquiv_self, permCongr_finCastEquiv_self] at htop
    exact congrArg (fun f : Equiv.Perm _ ↦ (f a).1) ((Equiv.permCongr eNew.symm).injective
      (permExtendLast_injective ((Equiv.permCongr eK).injective htop)))
  · intro σ hσ; rw [Finset.mem_filter] at hσ
    have hfix : (Equiv.permCongr eK.symm) (σ 0) (Fin.last k') = Fin.last k' := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm]; exact eK.symm_apply_eq.mpr hσ.2
    refine ⟨fun _ ↦ (Equiv.permCongr eNew) (permRestrictLast ((Equiv.permCongr eK.symm) (σ 0))
        hfix), Finset.mem_univ _, ?_⟩
    ext p a; obtain rfl : p = 0 := Fin.eq_zero p
    dsimp only; rw [permCongr_finCastEquiv_self, permCongr_symm_cancel]
    obtain ⟨b, rfl⟩ := eK.surjective a; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    refine Fin.lastCases (by rw [permExtendLast_last, hσ.2]) (fun j ↦ ?_) b
    rw [permExtendLast_castSucc, permRestrictLast_castSucc, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  · intro τ _
    simp only [Fin.prod_univ_zero, one_mul, Fin.last_zero, permCongr_finCastEquiv_self]
    exact (ratLayerWeight_caseA_succ_main hk hkNew (x 0) hx (xNew 0) hxNew y_top hy
      (fun a ↦ elemI I 0 a - leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0)
      (fun a ↦ elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a -
        leftOffset (fun q : Fin 0 ↦ Fin.elim0 q) 0)
      hpos_last hpos_lt (fun a b hab ↦ by rw [elemI_caseALabelZero hI hmem hab]) (τ 0)).symm

/-- Theorem 2.3: explicit multisymmetric representation `psiRat = W_rat` for every
Foda--Manabe label `I` and layerwise-injective spectral parameter tuple `x`. -/
theorem psiRat_eq_W_rat {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II L_top I) (hx : ∀ p, Function.Injective (x p)) :
    psiRat k L_I L_II L_top x y_I y_II y_top I = W_rat k L_I L_II L_top x y_I y_II y_top I :=
  eq_of_korepin_rat psiRat W_rat
    (fun k l1 l2 x y1 y2 yt I hI ↦ psiRat_topZero k l1 l2 x y1 y2 yt I hI)
    (fun k l1 l2 x y1 y2 yt I hI ↦ W_rat_topZero k l1 l2 x y1 y2 yt I hI)
    (fun k x yt I hI ↦
      (psiRat_zero_topZero k x yt I hI).trans (W_rat_zero_topZero k x yt I hI).symm)
    (fun k l1 l2 l' x y1 y2 yt I hI hn ↦ psiRat_caseB k l1 l2 l' x y1 y2 yt I hI hn)
    (fun k l1 l2 l' x y1 y2 yt I hI hn ↦ W_rat_caseB k l1 l2 l' x y1 y2 yt I hI hn)
    (fun k hk l1 l2 l' x y1 y2 yt I hI hm ↦ psiRat_initCond k hk l1 l2 l' x y1 y2 yt I hI hm)
    (fun k hk l1 l2 l' x y1 y2 yt I hI hm ↦ W_rat_initCond k hk l1 l2 l' x y1 y2 yt I hI hm)
    (fun k hk l' x yt I hI hm ↦
      (psiRat_zero_initCond k hk l' x yt I hI hm).trans
        (W_rat_zero_initCond k hk l' x yt I hI hm).symm)
    (fun k l1 l2 l' x y1 y2 yt I hI hm _ ↦
      ⟨psiRatTopPoly k l1 l2 l' x y1 y2 yt I,
        (psiRat_natDegree_le k l1 l2 l' x y1 y2 yt I hI hm).trans_lt (by omega),
        psiRatTopPoly_eval k l1 l2 l' x y1 y2 yt I⟩)
    (fun k l1 l2 l' x y1 y2 yt I hI hm _ ↦
      ⟨W_ratTopPoly k l1 l2 l' x y1 y2 yt I,
        (W_rat_natDegree_le k l1 l2 l' x y1 y2 yt I hI hm).trans_lt (by omega),
        W_ratTopPoly_eval k l1 l2 l' x y1 y2 yt I⟩)
    (fun k l1 l2 lt x y1 y2 yt I σ ↦ psiRat_perm_top k l1 l2 lt x y1 y2 yt I σ)
    (fun k l1 l2 lt x y1 y2 yt I σ ↦ W_rat_perm_top k l1 l2 lt x y1 y2 yt I σ)
    (fun k k' hk l1 l2 l' x y1 y2 yt I hI hm hy _ xN hxl hxc yN hyl hyc ↦
      psiRat_caseA_succ k k' hk l1 l2 l' x y1 y2 yt I hI hm hy xN hxl hxc yN hyl hyc)
    (fun k k' hk l1 l2 l' x y1 y2 yt I hI hm hy hxL xN hxl hxc yN hyl hyc ↦
      W_rat_caseA_succ k k' hk l1 l2 l' x y1 y2 yt I hI hm hy hxL xN hxl hxc yN hyl hyc)
    (fun k k' hk l' x yt I hI hm hy _ xN hxN ↦ psiRat_caseA_zero k k' hk l' x yt I hI hm hy xN hxN)
    (fun k k' hk l' x yt I hI hm hy hx0 xN hxN ↦
      W_rat_caseA_zero k k' hk l' x yt I hI hm hy hx0 xN hxN)
    k L_I L_II L_top x y_I y_II y_top I hI hx

end WRatCaseA

end Papers.arxiv_2412_13561
