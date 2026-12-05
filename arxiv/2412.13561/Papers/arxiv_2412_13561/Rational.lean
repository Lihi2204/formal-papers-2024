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

public import Papers.arxiv_2412_13561.RationalRMatrix
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational Korepin Uniqueness, Extended Weight Function Properties, and Theorem 2.3

Formalizes Sections 2.3--2.4 of Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`) under standard
Lean axioms:
* Top-variable polynomial wrapper `psiRatTopPoly` and degree bound `psiRat_natDegree_le`
  (Proposition 2.1 (1)).
* Nested Korepin uniqueness `eq_of_korepin_rat` via lexicographic induction on `(m, L_top)` and
  Lagrange interpolation (`Polynomial.eq_of_degrees_lt_of_eval_index_eq`).
* Properties of the extended rational weight function `W_rat`: top-variable polynomial degree
  bound (`W_ratTopPoly`, `W_rat_natDegree_le`), top-layer permutation symmetry
  (`W_rat_perm_top`), Case A and Case B recursions (`W_rat_caseA_succ`, `W_rat_caseA_zero`,
  `W_rat_caseB`, Propositions 2.4 and 2.5), initial condition (`W_rat_initCond`, Proposition 2.6,
  and `W_rat_zero_initCond`), and empty top layer (`W_rat_topZero`, `W_rat_zero_topZero`).
* Theorem 2.3 (`psiRat_eq_W_rat`): `psiRat = W_rat` for injective spectral parameters `x`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

/-! ### 1. Top-variable polynomial degree bound for `psiRat` (Proposition 2.1 (1)) -/

section PsiRatPoly

variable {K : Type*} [CommRing K]

/-- Univariate polynomial in `y_top (Fin.last L')` representing `psiRat` with all remaining
spectral parameters held constant. -/
noncomputable def psiRatTopPoly {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) : Polynomial K :=
  psiRat k L_I L_II (L' + 1) (fun p a ↦ Polynomial.C (x p a))
    (fun q j ↦ Polynomial.C (y_I q j)) (fun q j ↦ Polynomial.C (y_II q j))
    (Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X) I

theorem psiRatTopPoly_def {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) :
    psiRatTopPoly k L_I L_II L' x y_I y_II y_top I =
      psiRat k L_I L_II (L' + 1) (fun p a ↦ Polynomial.C (x p a))
        (fun q j ↦ Polynomial.C (y_I q j)) (fun q j ↦ Polynomial.C (y_II q j))
        (Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X) I := by rfl

theorem psiRatTopPoly_eval {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) (yLast : K) :
    Polynomial.eval yLast (psiRatTopPoly k L_I L_II L' x y_I y_II y_top I) =
      psiRat k L_I L_II (L' + 1) x y_I y_II (Function.update y_top (Fin.last L') yLast) I := by
  rw [psiRatTopPoly_def, ← Polynomial.coe_evalRingHom, psiRat_map]
  have hx : (fun p a ↦ Polynomial.evalRingHom yLast (Polynomial.C (x p a))) = x :=
    funext fun _ ↦ funext fun _ ↦ by simp
  have hyI : (fun q j ↦ Polynomial.evalRingHom yLast (Polynomial.C (y_I q j))) = y_I :=
    funext fun _ ↦ funext fun _ ↦ by simp
  have hyII : (fun q j ↦ Polynomial.evalRingHom yLast (Polynomial.C (y_II q j))) = y_II :=
    funext fun _ ↦ funext fun _ ↦ by simp
  have hyTop :
      Polynomial.evalRingHom yLast ∘
        Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X =
      Function.update y_top (Fin.last L') yLast := by
    ext j; by_cases hj : j = Fin.last L' <;> simp [hj]
  rw [hx, hyI, hyII, hyTop]

private theorem natDegree_rationalR_const {N : ℕ} {a b : Polynomial K} (ha : a.natDegree = 0)
    (hb : b.natDegree = 0) (lam : Fin N → Polynomial K) (p q : Fin N × Fin N) :
    (rationalR a b lam p q).natDegree = 0 := by
  rw [rationalR_apply]
  have h1 : (a - b).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le a b).trans (by simp [ha, hb]))
  have h2 : (a - b + 1).natDegree = 0 := by rw [Polynomial.natDegree_add_one, h1]
  split_ifs <;> simp [h1, h2]

private theorem natDegree_singleCol_rationalR {N : ℕ} : ∀ {K_aux : ℕ}
    (z : Fin K_aux → Polynomial K) (w : Polynomial K) (lam : Fin N → Polynomial K)
    (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
    (∀ a, (z a).natDegree = 0) → w.natDegree = 0 →
    (singleCol (rationalR (K := Polynomial K)) 0 z w lam auxIn bot auxOut top).natDegree = 0
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [singleCol_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, bot, auxOut, top, hz, hw => by
    rw [singleCol_succ]
    refine Nat.eq_zero_of_le_zero (Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ ↦ ?_)
    have ih := natDegree_singleCol_rationalR (fun a ↦ z a.succ) w
      (lam - Pi.single (auxIn 0) 0) (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v
      (fun a ↦ hz a.succ) hw
    exact (Polynomial.natDegree_mul_le).trans
      (by rw [natDegree_rationalR_const (hz 0) hw, ih])

private theorem natDegree_layerGrid_rationalR {N K_aux : ℕ} : ∀ {N_q : ℕ}
    (z : Fin K_aux → Polynomial K) (w : Fin N_q → Polynomial K) (lam : Fin N → Polynomial K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N) (auxOut : Fin K_aux → Fin N)
    (topOut : Fin N_q → Fin N),
    (∀ a, (z a).natDegree = 0) → (∀ j, (w j).natDegree = 0) →
    (layerGrid (rationalR (K := Polynomial K)) 0 z w lam auxIn botIn auxOut topOut).natDegree = 0
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [layerGrid_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, botIn, auxOut, topOut, hz, hw => by
    rw [layerGrid_succ]
    refine Nat.eq_zero_of_le_zero (Polynomial.natDegree_sum_le_of_forall_le _ _ fun mid _ ↦ ?_)
    have ih := natDegree_layerGrid_rationalR z (fun c ↦ w c.succ)
      (lam - Pi.single (topOut 0) 0) mid (fun c ↦ botIn c.succ) auxOut (fun c ↦ topOut c.succ)
      hz (fun c ↦ hw c.succ)
    exact (Polynomial.natDegree_mul_le).trans
      (by rw [natDegree_singleCol_rationalR z (w 0) _ _ _ _ _ hz (hw 0), ih])

private theorem natDegree_lowerLayersWeight_rationalR {N : ℕ} : ∀ (p : ℕ) (k : Fin (p + 1) → ℕ)
    (L_I L_II : Fin p → ℕ) (x : (q : Fin p) → Fin (k q.castSucc) → Polynomial K)
    (x_top : Fin (k (Fin.last p)) → Polynomial K)
    (y_I : (q : Fin p) → Fin (L_I q) → Polynomial K)
    (y_II : (q : Fin p) → Fin (L_II q) → Polynomial K)
    (col_I : (q : Fin p) → Fin (L_I q) → Fin N) (col_II : (q : Fin p) → Fin (L_II q) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → Polynomial K)
    (bendTop : Fin (k (Fin.last p)) → Fin N),
    (∀ q a, (x q a).natDegree = 0) → (∀ a, (x_top a).natDegree = 0) →
    (∀ q j, (y_I q j).natDegree = 0) → (∀ q j, (y_II q j).natDegree = 0) →
    (lowerLayersWeight (rationalR (K := Polynomial K)) 0 p k L_I L_II x x_top y_I y_II
      col_I col_II rowCol leftInit lamNext bendTop).natDegree = 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [lowerLayersWeight_zero]; split_ifs <;> simp
  | p' + 1, k, L_I, L_II, x, x_top, y_I, y_II, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop, hx, hxt, hyI, hyII => by
    rw [lowerLayersWeight_succ]
    refine Nat.eq_zero_of_le_zero (Polynomial.natDegree_sum_le_of_forall_le _ _ fun bp _ ↦ ?_)
    have ih := natDegree_lowerLayersWeight_rationalR p' (fun q ↦ k q.castSucc)
      (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc)
      (x (Fin.last p')) (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
      (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc) (fun q ↦ rowCol q.castSucc)
      leftInit (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bp (fun q a ↦ hx q.castSucc a) (fun a ↦ hx (Fin.last p') a)
      (fun q j ↦ hyI q.castSucc j) (fun q j ↦ hyII q.castSucc j)
    have hmw : ∀ i, (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')) i).natDegree =
        0 := fun i ↦ by
      rw [mergedVarFin_def]; split_ifs
      · exact hyI _ _
      · exact hxt _
      · exact hyII _ _
    have hlg := natDegree_layerGrid_rationalR (x (Fin.last p'))
      (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
      (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0) bp
      (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
      (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
      (fun a ↦ hx (Fin.last p') a) hmw
    exact (Polynomial.natDegree_mul_le).trans (by rw [ih, hlg])

private theorem natDegree_C_sub_X_le (c : K) : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le (Polynomial.C c) Polynomial.X).trans ?_
  rw [Polynomial.natDegree_C]
  exact max_le (Nat.zero_le 1) (Polynomial.natDegree_X_le)

/-- Proposition 2.1 (1): in Case A (`topRightCoord L_I (L' + 1) ∈ I (Fin.last m)`), `psiRat` has
degree at most `k (Fin.last m) - 1` in `y_top (Fin.last L')`. -/
theorem psiRat_natDegree_le {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (psiRatTopPoly k L_I L_II L' x y_I y_II y_top I).natDegree ≤ k (Fin.last m) - 1 := by
  classical
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m + 1) := by
    rw [topSiteCoord_def, leftOffset_last, Fin.val_last,
      show (∑ q : Fin m, L_I q) + L' + 1 = topRightCoord L_I (L' + 1) from by
        rw [topRightCoord_def]; omega]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  rw [psiRatTopPoly_def, psiRat_def, multiLayerPsi_def,
    multiLayerPsiColor_caseA_sum (isIceVertex_rationalR (m + 2)) k L_I L_II L' _ _ _ _ _ _ _ _ hc]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  have hinit : ∀ j : Fin L',
      (Fin.init (Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X) j).natDegree =
        0 := fun j ↦ by
    dsimp only [Fin.init_def]
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Function.comp_apply,
      Polynomial.natDegree_C]
  have hleft : (∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
      lowerLayersWeight (rationalR (K := Polynomial K)) 0 m k L_I L_II
          (fun q a ↦ Polynomial.C (x q.castSucc a)) (fun a ↦ Polynomial.C (x (Fin.last m) a))
          (fun q j ↦ Polynomial.C (y_I q j)) (fun q j ↦ Polynomial.C (y_II q j))
          (fun q j ↦ colorOfLabel L_I L_II (L' + 1) I (leftSiteCoord L_I q j))
          (fun q j ↦ colorOfLabel L_I L_II (L' + 1) I (rightSiteCoord L_I L_II (L' + 1) q j))
          (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) 0 bend *
        layerGrid (rationalR (K := Polynomial K)) 0 (fun a ↦ Polynomial.C (x (Fin.last m) a))
          (Fin.init (Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X)) 0 bend
          (fun _ ↦ Fin.last (m + 1))
          (fun a ↦ if a = l then
            colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) else Fin.last (m + 1))
          (Fin.init fun j ↦ colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j))).natDegree =
        0 := by
    refine Nat.eq_zero_of_le_zero (Polynomial.natDegree_sum_le_of_forall_le _ _ fun bend _ ↦ ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [natDegree_lowerLayersWeight_rationalR _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun _ _ ↦ Polynomial.natDegree_C _) (fun _ ↦ Polynomial.natDegree_C _)
        (fun _ _ ↦ Polynomial.natDegree_C _) (fun _ _ ↦ Polynomial.natDegree_C _),
      natDegree_layerGrid_rationalR _ _ _ _ _ _ _ (fun _ ↦ Polynomial.natDegree_C _) hinit]
  let Λ : Fin (m + 2) → Polynomial K := 0 - ∑ j : Fin L',
    Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) 0
  have hcol : (colWeight (rationalR (K := Polynomial K)) 0 (fun a ↦ Polynomial.C (x (Fin.last m) a))
      (Function.update (Polynomial.C ∘ y_top) (Fin.last L') Polynomial.X (Fin.last L')) Λ
      (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))) l).natDegree ≤
      k (Fin.last m) - 1 := by
    rw [colWeight_def, Function.update_self]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun a ↦ if a = l then 0 else 1) fun a _ ↦ ?_).trans ?_
    · by_cases hal : a < l
      · rw [ite_eq_left hal, ite_eq_right (ne_of_lt hal), rationalR_apply_diag_ne _ _ _ hc.symm]
        exact natDegree_C_sub_X_le _
      · by_cases heq : a = l
        · rw [ite_eq_right hal, ite_eq_left heq, ite_eq_left heq,
            rationalR_apply_swap_ne _ _ _ hc.symm, Polynomial.natDegree_one]
        · rw [ite_eq_right hal, ite_eq_right heq, ite_eq_right heq, rationalR_apply_same,
            Polynomial.natDegree_add_one]
          exact natDegree_C_sub_X_le _
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ite_eq_left rfl, zero_add]
      have hsum : ∀ a ∈ Finset.univ.erase l, (if a = l then 0 else 1) = 1 := fun a ha ↦
        ite_eq_right (Finset.ne_of_mem_erase ha)
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin]
  exact (Polynomial.natDegree_mul_le).trans (by rw [hleft, zero_add]; exact hcol)

end PsiRatPoly

/-! ### 2. Nested Korepin uniqueness (`eq_of_korepin_rat`) -/

section KorepinUniqueness

/-- Nested Korepin uniqueness theorem over any field `K`: any two function families satisfying the
empty-top-layer reduction, Case B reduction, initial-condition reduction, and Case A polynomial
degree bound, top-layer permutation symmetry, and hook specialization must agree on all
Foda--Manabe labels `I` and layerwise-injective spectral parameters `x`. -/
theorem eq_of_korepin_rat {K : Type*} [Field K]
    (F G : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ),
      ((p : Fin (m + 1)) → Fin (k p) → K) →
      ((q : Fin m) → Fin (L_I q) → K) → ((q : Fin m) → Fin (L_II q) → K) →
      (Fin L_top → K) → (Fin (m + 1) → Finset ℕ) → K)
    (hF_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin 0 → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II 0 I →
      F k L_I L_II 0 x y_I y_II y_top I =
        F (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I))
    (hG_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin 0 → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II 0 I →
      G k L_I L_II 0 x y_I y_II y_top I =
        G (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I))
    (h_zero_topZero : ∀ (k : Fin 1 → ℕ) (x : (p : Fin 1) → Fin (k p) → K)
      (y_top : Fin 0 → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I →
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I)
    (hF_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      F k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ a : Fin (k (Fin.last m)), (x (Fin.last m) a - y_top (Fin.last L') + 1)) *
          F k L_I L_II L' x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I))
    (hG_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      G k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ a : Fin (k (Fin.last m)), (x (Fin.last m) a - y_top (Fin.last L') + 1)) *
          G k L_I L_II L' x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I))
    (hF_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
      (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      F k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ j : Fin L', (x (Fin.last (m' + 1)) a0 - y_top j.castSucc)) *
          F (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
            (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
            (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
            (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
              (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I))
    (hG_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
      (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      G k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ j : Fin L', (x (Fin.last (m' + 1)) a0 - y_top j.castSucc)) *
          G (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
            (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
            (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
            (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
              (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I))
    (h_zero_initCond : ∀ (k : Fin 1 → ℕ), k 0 = 1 → ∀ (L' : ℕ)
      (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 →
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I)
    (hF_poly : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I → topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      2 ≤ k (Fin.last m) →
      ∃ P : Polynomial K, P.natDegree < k (Fin.last m) ∧ ∀ yLast : K,
        P.eval yLast =
          F k L_I L_II (L' + 1) x y_I y_II (Function.update y_top (Fin.last L') yLast) I)
    (hG_poly : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I → topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      2 ≤ k (Fin.last m) →
      ∃ Q : Polynomial K, Q.natDegree < k (Fin.last m) ∧ ∀ yLast : K,
        Q.eval yLast =
          G k L_I L_II (L' + 1) x y_I y_II (Function.update y_top (Fin.last L') yLast) I)
    (hF_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin L_top → K)
      (I : Fin (m + 1) → Finset ℕ) (σ : Equiv.Perm (Fin (k (Fin.last m)))),
      F k L_I L_II L_top (Function.update x (Fin.last m) (x (Fin.last m) ∘ σ))
          y_I y_II y_top I =
        F k L_I L_II L_top x y_I y_II y_top I)
    (hG_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
      (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin L_top → K)
      (I : Fin (m + 1) → Finset ℕ) (σ : Equiv.Perm (Fin (k (Fin.last m)))),
      G k L_I L_II L_top (Function.update x (Fin.last m) (x (Fin.last m) ∘ σ))
          y_I y_II y_top I =
        G k L_I L_II L_top x y_I y_II y_top I)
    (hF_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      y_top (Fin.last L') = x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) + 1 →
      Function.Injective (x (Fin.last (m' + 1))) →
      ∀ (xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1)))) (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x (Fin.last (m' + 1)) b) →
      (∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
        a.1 = b.1 → xNew q.castSucc a = x q.castSucc b) →
      ∀ (y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m'))) (idx' : Fin (L_II (Fin.last m') + 1)),
        idx.1 = idx'.1 → y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
          (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_II (Fin.last m')) idx') →
      (∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc)) (idx' : Fin (L_II q.castSucc)),
        idx.1 = idx'.1 → y_IINew q.castSucc idx = y_II q.castSucc idx') →
      let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      F k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
          (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
          F (caseAK k) L_I (caseAL_II L_II) L' xNew y_I y_IINew (Fin.init y_top)
            (caseALabel L_I (L' + 1) I))
    (hG_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
      (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      y_top (Fin.last L') = x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) + 1 →
      Function.Injective (x (Fin.last (m' + 1))) →
      ∀ (xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1)))) (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x (Fin.last (m' + 1)) b) →
      (∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
        a.1 = b.1 → xNew q.castSucc a = x q.castSucc b) →
      ∀ (y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m'))) (idx' : Fin (L_II (Fin.last m') + 1)),
        idx.1 = idx'.1 → y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
          (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_II (Fin.last m')) idx') →
      (∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc)) (idx' : Fin (L_II q.castSucc)),
        idx.1 = idx'.1 → y_IINew q.castSucc idx = y_II q.castSucc idx') →
      let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      G k L_I L_II (L' + 1) x y_I y_II y_top I =
        (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
          (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
          G (caseAK k) L_I (caseAL_II L_II) L' xNew y_I y_IINew (Fin.init y_top)
            (caseALabel L_I (L' + 1) I))
    (hF_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 → y_top (Fin.last L') = x 0 (Fin.cast hk.symm (Fin.last k')) + 1 →
      Function.Injective (x 0) →
      ∀ (xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → xNew 0 a = x 0 b) →
      let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
        (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
          (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
          F (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' xNew
            (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top)
            (caseALabelZero (L' + 1) I))
    (hG_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 → y_top (Fin.last L') = x 0 (Fin.cast hk.symm (Fin.last k')) + 1 →
      Function.Injective (x 0) →
      ∀ (xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → xNew 0 a = x 0 b) →
      let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
        (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
          (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
          G (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' xNew
            (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top)
            (caseALabelZero (L' + 1) I)) :
    ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (x : (p : Fin (m + 1)) → Fin (k p) → K)
      (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
      (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II L_top I → (∀ p, Function.Injective (x p)) →
      F k L_I L_II L_top x y_I y_II y_top I = G k L_I L_II L_top x y_I y_II y_top I := by
  classical
  intro m
  induction m with
  | zero =>
    intro k L_I L_II L_top
    induction L_top generalizing k L_I L_II with
    | zero =>
      intro x y_I y_II y_top I hI _
      obtain rfl : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : y_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : y_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      exact h_zero_topZero k x y_top I hI
    | succ L' ihL =>
      intro x y_I y_II y_top I hI hx
      by_cases hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last 0)
      · have hkpos : 1 ≤ k 0 := k_last_pos_of_mem hI hmem
        by_cases hk1 : k 0 = 1
        · obtain rfl : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
          obtain rfl : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
          obtain rfl : y_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
          obtain rfl : y_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
          have hmem' : L' + 1 ∈ I 0 := by simpa [topRightCoord_def] using hmem
          exact h_zero_initCond k hk1 L' x y_top I hI hmem'
        · have hk2 : 2 ≤ k (Fin.last 0) := by change 2 ≤ k 0; omega
          obtain ⟨P, hPdeg, hPeval⟩ := hF_poly k L_I L_II L' x y_I y_II y_top I hI hmem hk2
          obtain ⟨Q, hQdeg, hQeval⟩ := hG_poly k L_I L_II L' x y_I y_II y_top I hI hmem hk2
          have hPdeg' : P.degree < (Finset.univ (α := Fin (k 0))).card := by
            rw [Finset.card_fin]
            by_cases hP0 : P = 0
            · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; exact hPdeg
          have hQdeg' : Q.degree < (Finset.univ (α := Fin (k 0))).card := by
            rw [Finset.card_fin]
            by_cases hQ0 : Q = 0
            · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]; exact hQdeg
          have hv : Set.InjOn (fun j : Fin (k 0) ↦ x 0 j + 1)
              (Finset.univ : Finset (Fin (k 0))) := fun j₁ _ j₂ _ hj ↦
            hx 0 (add_right_cancel hj)
          have hPQ : P = Q := Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hv hPdeg' hQdeg'
            fun j _ ↦ by
              rw [hPeval, hQeval]
              let k' := k 0 - 1
              have hk : k 0 = k' + 1 := by change k 0 = k 0 - 1 + 1; omega
              let y_top' := Function.update y_top (Fin.last L') (x 0 j + 1)
              let σ : Equiv.Perm (Fin (k 0)) := Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
              let x' := Function.update x (Fin.last 0) (x (Fin.last 0) ∘ σ)
              have hx' : ∀ p, Function.Injective (x' p) := fun p ↦ by
                have hp0 : p = 0 := Fin.eq_zero p
                subst hp0
                change Function.Injective (x 0 ∘ σ)
                exact (hx 0).comp σ.injective
              have hy' : y_top' (Fin.last L') = x' 0 (Fin.cast hk.symm (Fin.last k')) + 1 := by
                change Function.update y_top (Fin.last L') (x 0 j + 1) (Fin.last L') =
                  x 0 (σ (Fin.cast hk.symm (Fin.last k'))) + 1
                simp [σ]
              obtain rfl : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
              obtain rfl : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
              obtain rfl : y_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
              obtain rfl : y_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
              have hmem' : L' + 1 ∈ I 0 := by simpa [topRightCoord_def] using hmem
              let xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K :=
                fun _ a ↦ x' 0 ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le _ 1)⟩
              have hxNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)),
                  a.1 = b.1 → xNew 0 a = x' 0 b := fun a b hab ↦
                congrArg (x' 0) (Fin.ext hab)
              have hxNewInj : ∀ p, Function.Injective (xNew p) := fun p a b hab ↦ by
                have hp0 : p = 0 := Fin.eq_zero p
                subst hp0
                have hinj := hx' 0 hab
                exact Fin.ext (by simpa [xNew] using congrArg Fin.val hinj)
              change F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I =
                G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I
              rw [← hF_perm k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I σ,
                ← hG_perm k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I σ]
              change F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x'
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I =
                G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x'
                  (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top' I
              rw [hF_caseA_zero k k' hk L' x' y_top' I hI hmem' hy' (hx' 0) xNew hxNew,
                hG_caseA_zero k k' hk L' x' y_top' I hI hmem' hy' (hx' 0) xNew hxNew]
              have hIL' : IsFodaManabeLabel (fun _ ↦ k 0 - 1) Fin.elim0 Fin.elim0 L'
                  (caseALabelZero (L' + 1) I) := by
                simpa [Nat.succ_sub_one] using
                  isFodaManabeLabel_caseALabelZero (Nat.succ_pos L') hI hmem'
              congr 1
              exact ihL (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) xNew
                (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top')
                (caseALabelZero (L' + 1) I) hIL' hxNewInj
          have hev := congrArg (Polynomial.eval (y_top (Fin.last L'))) hPQ
          rw [hPeval, hQeval, Function.update_eq_self] at hev
          exact hev
      · rw [hF_caseB k L_I L_II L' x y_I y_II y_top I hI hmem,
          hG_caseB k L_I L_II L' x y_I y_II y_top I hI hmem]
        have hIL' : IsFodaManabeLabel k L_I L_II L' (caseBLabel L_I (L' + 1) I) := by
          simpa [Nat.succ_sub_one] using isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem
        rw [ihL k L_I L_II x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I) hIL' hx]
  | succ m' ihm =>
    intro k L_I L_II L_top
    induction L_top generalizing k L_I L_II with
    | zero =>
      intro x y_I y_II y_top I hI hx
      rw [hF_topZero k L_I L_II x y_I y_II y_top I hI,
        hG_topZero k L_I L_II x y_I y_II y_top I hI]
      have hIL' := isFodaManabeLabel_topZeroLabel hI
      have hx' : ∀ q : Fin (m' + 1), Function.Injective
          (fun a : Fin (initK k q) ↦ x q.castSucc (Fin.cast (initK_apply k q) a)) :=
        fun q a b hab ↦ Fin.cast_injective _ (hx q.castSucc hab)
      exact ihm (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) _ _ _ _
        (topZeroLabel I) hIL' hx'
    | succ L' ihL =>
      intro x y_I y_II y_top I hI hx
      by_cases hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))
      · have hkpos : 1 ≤ k (Fin.last (m' + 1)) := k_last_pos_of_mem hI hmem
        by_cases hk1 : k (Fin.last (m' + 1)) = 1
        · rw [hF_initCond k hk1 L_I L_II L' x y_I y_II y_top I hI hmem,
            hG_initCond k hk1 L_I L_II L' x y_I y_II y_top I hI hmem]
          have hIL' := isFodaManabeLabel_initCondLabel (Nat.succ_pos L') hI hk1 hmem
          have hx' : ∀ q : Fin (m' + 1), Function.Injective
              (fun a : Fin (initK k q) ↦ x q.castSucc (Fin.cast (initK_apply k q) a)) :=
            fun q a b hab ↦ Fin.cast_injective _ (hx q.castSucc hab)
          rw [ihm (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) _ _ _ _
            (initCondLabel L_I (L' + 1) I) hIL' hx']
        · have hk2 : 2 ≤ k (Fin.last (m' + 1)) := by omega
          obtain ⟨P, hPdeg, hPeval⟩ := hF_poly k L_I L_II L' x y_I y_II y_top I hI hmem hk2
          obtain ⟨Q, hQdeg, hQeval⟩ := hG_poly k L_I L_II L' x y_I y_II y_top I hI hmem hk2
          have hPdeg' : P.degree < (Finset.univ (α := Fin (k (Fin.last (m' + 1))))).card := by
            rw [Finset.card_fin]
            by_cases hP0 : P = 0
            · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; exact hPdeg
          have hQdeg' : Q.degree < (Finset.univ (α := Fin (k (Fin.last (m' + 1))))).card := by
            rw [Finset.card_fin]
            by_cases hQ0 : Q = 0
            · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]; exact hQdeg
          have hv : Set.InjOn (fun j : Fin (k (Fin.last (m' + 1))) ↦
              x (Fin.last (m' + 1)) j + 1)
              (Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))) := fun j₁ _ j₂ _ hj ↦
            hx (Fin.last (m' + 1)) (add_right_cancel hj)
          have hPQ : P = Q := Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hv hPdeg' hQdeg'
            fun j _ ↦ by
              rw [hPeval, hQeval]
              let k' := k (Fin.last (m' + 1)) - 1
              have hk : k (Fin.last (m' + 1)) = k' + 1 := by omega
              let y_top' := Function.update y_top (Fin.last L') (x (Fin.last (m' + 1)) j + 1)
              let σ : Equiv.Perm (Fin (k (Fin.last (m' + 1)))) :=
                Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
              let x' := Function.update x (Fin.last (m' + 1)) (x (Fin.last (m' + 1)) ∘ σ)
              have hx' : ∀ p, Function.Injective (x' p) := fun p ↦ by
                by_cases hp : p = Fin.last (m' + 1)
                · subst hp
                  simpa [x'] using (hx (Fin.last (m' + 1))).comp σ.injective
                · simpa [x', hp] using hx p
              have hy' : y_top' (Fin.last L') =
                  x' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) + 1 := by
                simp [y_top', x', σ]
              let xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K :=
                Fin.lastCases
                  (fun a ↦ x' (Fin.last (m' + 1))
                    ⟨a.1, Nat.lt_of_lt_of_le (caseAK_last k ▸ a.2) (Nat.sub_le _ 1)⟩)
                  (fun q a ↦ x' q.castSucc (Fin.cast (caseAK_castSucc k q) a))
              have hxNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
                  (b : Fin (k (Fin.last (m' + 1)))),
                  a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x' (Fin.last (m' + 1)) b :=
                fun a b hab ↦ by
                  simp only [xNew, Fin.lastCases_last]
                  exact congrArg (x' (Fin.last (m' + 1))) (Fin.ext hab)
              have hxNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc))
                  (b : Fin (k q.castSucc)), a.1 = b.1 → xNew q.castSucc a = x' q.castSucc b :=
                fun q a b hab ↦ by
                  simp only [xNew, Fin.lastCases_castSucc]
                  exact congrArg (x' q.castSucc) (Fin.ext (by simpa using hab))
              have hxNewInj : ∀ p, Function.Injective (xNew p) := fun p ↦ by
                refine Fin.lastCases (fun a b hab ↦ ?_) (fun q a b hab ↦ ?_) p
                · simp only [xNew, Fin.lastCases_last] at hab
                  exact Fin.ext (by simpa using congrArg Fin.val (hx' (Fin.last (m' + 1)) hab))
                · simp only [xNew, Fin.lastCases_castSucc] at hab
                  exact Fin.cast_injective _ (hx' q.castSucc hab)
              let y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K :=
                Fin.lastCases
                  (fun idx ↦ Fin.cons (α := fun _ ↦ K)
                    (x' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                    (y_II (Fin.last m')) (Fin.cast (caseAL_II_last L_II) idx))
                  (fun q idx ↦ y_II q.castSucc
                    (Fin.cast (caseAL_II_of_ne L_II (Fin.castSucc_lt_last q).ne) idx))
              have hyII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
                  (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
                  y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
                    (x' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                    (y_II (Fin.last m')) idx' := fun idx idx' hidx ↦ by
                simp only [y_IINew, Fin.lastCases_last]
                exact congrArg _ (Fin.ext (by simpa using hidx))
              have hyII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
                  (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
                  y_IINew q.castSucc idx = y_II q.castSucc idx' := fun q idx idx' hidx ↦ by
                simp only [y_IINew, Fin.lastCases_castSucc]
                exact congrArg (y_II q.castSucc) (Fin.ext (by simpa using hidx))
              rw [← hF_perm k L_I L_II (L' + 1) x y_I y_II y_top' I σ,
                ← hG_perm k L_I L_II (L' + 1) x y_I y_II y_top' I σ]
              change F k L_I L_II (L' + 1) x' y_I y_II y_top' I =
                G k L_I L_II (L' + 1) x' y_I y_II y_top' I
              rw [hF_caseA_succ k k' hk L_I L_II L' x' y_I y_II y_top' I hI hmem hy'
                  (hx' (Fin.last (m' + 1))) xNew hxNew_last hxNew_cast y_IINew hyII_last hyII_cast,
                hG_caseA_succ k k' hk L_I L_II L' x' y_I y_II y_top' I hI hmem hy'
                  (hx' (Fin.last (m' + 1))) xNew hxNew_last hxNew_cast y_IINew hyII_last hyII_cast]
              have hIL' : IsFodaManabeLabel (caseAK k) L_I (caseAL_II L_II) L'
                  (caseALabel L_I (L' + 1) I) := by
                simpa [Nat.succ_sub_one] using
                  isFodaManabeLabel_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI
              rw [ihL (caseAK k) L_I (caseAL_II L_II) xNew y_I y_IINew (Fin.init y_top')
                (caseALabel L_I (L' + 1) I) hIL' hxNewInj]
          have hev := congrArg (Polynomial.eval (y_top (Fin.last L'))) hPQ
          rw [hPeval, hQeval, Function.update_eq_self] at hev
          exact hev
      · rw [hF_caseB k L_I L_II L' x y_I y_II y_top I hI hmem,
          hG_caseB k L_I L_II L' x y_I y_II y_top I hI hmem]
        have hIL' : IsFodaManabeLabel k L_I L_II L' (caseBLabel L_I (L' + 1) I) := by
          simpa [Nat.succ_sub_one] using isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem
        rw [ihL k L_I L_II x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I) hIL' hx]

end KorepinUniqueness

end Papers.arxiv_2412_13561
