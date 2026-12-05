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

public import Papers.arxiv_2412_13561.TrigonometricRMatrix
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Trigonometric Partition Function Degree Bound and Korepin Uniqueness

Formalizes the nested Izergin--Korepin characterization of the trigonometric
$\mathfrak{gl}_{M+1}$ partition function `psiTrig` (Section 2.5, Proposition 2.7):
the top-layer polynomial degree bound (`psiTrigTopPoly`, `psiTrig_natDegree_le`,
Proposition 2.7 (1)) and nested Korepin uniqueness (`eq_of_korepin_trig`) via
lexicographic induction on `(m, L_top)` and Lagrange interpolation under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.psiTrigTopPoly`, `Papers.arxiv_2412_13561.psiTrigTopPoly_eval`,
  `Papers.arxiv_2412_13561.psiTrig_natDegree_le`: top-layer spectral polynomial and Case A
  degree bound $\le k_M - 1$ (Proposition 2.7 (1)).
* `Papers.arxiv_2412_13561.eq_of_korepin_trig`: nested trigonometric Korepin uniqueness over
  fields with nonzero `q` and injective layer parameters.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

/-! ### 1. Top-layer polynomial wrapper and Case A degree bound (Proposition 2.7 (1)) -/

section DegreeBound

private theorem topSiteCoord_last_eq_topRight {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem map_trigR_entry {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} (q z w : R) (lam : Fin N → R) (p r : Fin N × Fin N) :
    f (trigR q z w lam p r) = trigR (f q) (f z) (f w) (f ∘ lam) p r := by
  simp only [trigR_apply]; split_ifs <;> simp

private theorem singleCol_map_trigR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} (q : R) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → R) (w : R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
    f (singleCol (trigR (K := R) q) 0 z w lam auxIn bot auxOut top) =
      singleCol (trigR (K := S) (f q)) 0 (f ∘ z) (f w) (f ∘ lam) auxIn bot auxOut top
  | 0, _, _, _, _, bot, _, top => by simp only [singleCol_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, bot, auxOut, top => by
    rw [singleCol_succ, singleCol_succ, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, map_trigR_entry, singleCol_map_trigR]
    simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem layerGrid_map_trigR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N K_aux : ℕ} (q : R) :
    ∀ {N_q : ℕ} (z : Fin K_aux → R) (w : Fin N_q → R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
    f (layerGrid (trigR (K := R) q) 0 z w lam auxIn botIn auxOut topOut) =
      layerGrid (trigR (K := S) (f q)) 0 (f ∘ z) (f ∘ w) (f ∘ lam) auxIn botIn auxOut topOut
  | 0, _, _, _, auxIn, _, auxOut, _ => by simp only [layerGrid_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, layerGrid_succ, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, singleCol_map_trigR, layerGrid_map_trigR]
    simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem lowerLayersWeight_map_trigR {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {N : ℕ} (q : R) :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
    (u : (r : Fin p) → Fin (k r.castSucc) → R) (u_top : Fin (k (Fin.last p)) → R)
    (v_I : (r : Fin p) → Fin (L_I r) → R) (v_II : (r : Fin p) → Fin (L_II r) → R)
    (col_I : (r : Fin p) → Fin (L_I r) → Fin N) (col_II : (r : Fin p) → Fin (L_II r) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → R)
    (bendTop : Fin (k (Fin.last p)) → Fin N),
    f (lowerLayersWeight (trigR (K := R) q) 0 p k L_I L_II u u_top v_I v_II col_I col_II
        rowCol leftInit lamNext bendTop) =
      lowerLayersWeight (trigR (K := S) (f q)) 0 p k L_I L_II
        (fun r a ↦ f (u r a)) (f ∘ u_top) (fun r j ↦ f (v_I r j)) (fun r j ↦ f (v_II r j))
        col_I col_II rowCol leftInit (f ∘ lamNext) bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, leftInit, _, bendTop => by
    simp only [lowerLayersWeight_zero]; split_ifs <;> simp
  | p' + 1, k, L_I, L_II, u, u_top, v_I, v_II, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ, map_sum]
    refine Finset.sum_congr rfl fun bendPrev _ ↦ ?_
    have ih := lowerLayersWeight_map_trigR f q p' (fun r ↦ k r.castSucc)
      (fun r ↦ L_I r.castSucc) (fun r ↦ L_II r.castSucc) (fun r ↦ u r.castSucc)
      (u (Fin.last p')) (fun r ↦ v_I r.castSucc) (fun r ↦ v_II r.castSucc)
      (fun r ↦ col_I r.castSucc) (fun r ↦ col_II r.castSucc) (fun r ↦ rowCol r.castSucc)
      leftInit (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev
    have hlg := layerGrid_map_trigR f q (u (Fin.last p'))
      (mergedVarFin (v_I (Fin.last p')) u_top (v_II (Fin.last p')))
      (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
      (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
    rw [map_mul, ih, hlg]
    simp only [Function.comp_def, Pi.single_zero, Finset.sum_const_zero, add_zero]
    congr 2; ext idx; simp only [mergedVarFin_def]; split_ifs <;> rfl

/-- Polynomial in the last top-layer inhomogeneity `v_top (Fin.last L')` associated with
`psiTrig` over an arbitrary commutative ring `K`. -/
noncomputable def psiTrigTopPoly {K : Type*} [CommRing K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) : Polynomial K :=
  psiTrig (Polynomial.C q) k L_I L_II (L' + 1)
    (fun p a ↦ Polynomial.C (u p a)) (fun r j ↦ Polynomial.C (v_I r j))
    (fun r j ↦ Polynomial.C (v_II r j))
    (Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X) I

theorem psiTrigTopPoly_def {K : Type*} [CommRing K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) :
    psiTrigTopPoly q k L_I L_II L' u v_I v_II v_top I =
      psiTrig (Polynomial.C q) k L_I L_II (L' + 1)
        (fun p a ↦ Polynomial.C (u p a)) (fun r j ↦ Polynomial.C (v_I r j))
        (fun r j ↦ Polynomial.C (v_II r j))
        (Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X) I := by rfl

@[simp]
theorem psiTrigTopPoly_eval {K : Type*} [CommRing K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ) (w : K) :
    (psiTrigTopPoly q k L_I L_II L' u v_I v_II v_top I).eval w =
      psiTrig q k L_I L_II (L' + 1) u v_I v_II (Function.update v_top (Fin.last L') w) I := by
  rw [psiTrigTopPoly_def]
  change Polynomial.evalRingHom w _ = _
  rw [psiTrig_map]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hv : Polynomial.eval w ∘
      Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X =
      Function.update v_top (Fin.last L') w := by
    ext j; by_cases hj : j = Fin.last L' <;> simp [hj]
  rw [hv]

private theorem natDegree_colWeight_trigR_le {K : Type*} [CommRing K] {m : ℕ} (q : K)
    {k_M : ℕ} (u_M : Fin k_M → K) (Λ : Fin (m + 2) → Polynomial K)
    {c : Fin (m + 2)} (hc : c < Fin.last (m + 1)) (l : Fin k_M) :
    (colWeight (trigR (K := Polynomial K) (Polynomial.C q)) 0
        (fun a ↦ Polynomial.C (u_M a)) Polynomial.X Λ c l).natDegree ≤ k_M - 1 := by
  rw [colWeight_def]
  have hdeg : ∀ a : Fin k_M,
      (if a < l then trigR (Polynomial.C q) (Polynomial.C (u_M a)) Polynomial.X
          (Λ - a.1 • Pi.single (Fin.last (m + 1)) 0) (Fin.last (m + 1), c) (Fin.last (m + 1), c)
        else if a = l then trigR (Polynomial.C q) (Polynomial.C (u_M l)) Polynomial.X
          (Λ - l.1 • Pi.single (Fin.last (m + 1)) 0) (Fin.last (m + 1), c) (c, Fin.last (m + 1))
        else trigR (Polynomial.C q) (Polynomial.C (u_M a)) Polynomial.X
          (Λ - (a.1 - 1) • Pi.single (Fin.last (m + 1)) 0 - Pi.single c 0)
          (Fin.last (m + 1), Fin.last (m + 1)) (Fin.last (m + 1), Fin.last (m + 1))).natDegree ≤
        if a = l then 0 else 1 := by
    intro a
    by_cases hal : a < l
    · rw [ite_eq_left hal, ite_eq_right hal.ne, trigR_apply_diag_gt _ _ _ _ hc]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)) Polynomial.natDegree_X_le)
    · rw [ite_eq_right hal]
      by_cases hae : a = l
      · subst hae
        rw [ite_eq_left rfl, ite_eq_left rfl, trigR_apply_swap_gt _ _ _ _ hc, ← Polynomial.C_1,
          ← Polynomial.C_sub, ← Polynomial.C_mul, Polynomial.natDegree_C]
      · rw [ite_eq_right hae, ite_eq_right hae, trigR_apply_same]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
            ((Polynomial.natDegree_mul_le).trans (by
              rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ hdeg a).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter fun a : Fin k_M ↦ a ≠ l) = Finset.univ.erase l := by
    ext a; simp [Finset.mem_erase, eq_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin]

/-- Case A degree bound for `psiTrig` in the last top-layer inhomogeneity `v_top (Fin.last L')`
(Proposition 2.7 (1)). -/
theorem psiTrig_natDegree_le {K : Type*} [CommRing K] {m : ℕ} (q : K)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (psiTrigTopPoly q k L_I L_II L' u v_I v_II v_top I).natDegree ≤ k (Fin.last m) - 1 := by
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m + 1) := by
    rw [topSiteCoord_last_eq_topRight]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  have hlt : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) <
      Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hc
  rw [psiTrigTopPoly_def, psiTrig_def, multiLayerPsi_def,
    multiLayerPsiColor_caseA_sum (isIceVertex_trigR (m + 2) (Polynomial.C q)) k L_I L_II L'
      (fun p a ↦ Polynomial.C (u p a)) (fun r j ↦ Polynomial.C (v_I r j))
      (fun r j ↦ Polynomial.C (v_II r j))
      (Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X) _ _ _ 0 hc]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  have hinit : Fin.init (Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X) =
      Polynomial.C ∘ Fin.init v_top := by
    ext j; simp only [Fin.init_def, Function.comp_apply]
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]; rfl
  have hconst : ∃ c0 : K,
      (∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
        lowerLayersWeight (trigR (K := Polynomial K) (Polynomial.C q)) 0 m k L_I L_II
            (fun r a ↦ Polynomial.C (u r.castSucc a))
            (fun a ↦ Polynomial.C (u (Fin.last m) a))
            (fun r j ↦ Polynomial.C (v_I r j)) (fun r j ↦ Polynomial.C (v_II r j))
            (fun r j ↦ colorOfLabel L_I L_II (L' + 1) I (leftSiteCoord L_I r j))
            (fun r j ↦ colorOfLabel L_I L_II (L' + 1) I (rightSiteCoord L_I L_II (L' + 1) r j))
            (fun r ↦ r.succ.castSucc) (fun _ ↦ 0) 0 bend *
          layerGrid (trigR (K := Polynomial K) (Polynomial.C q)) 0
            (fun a ↦ Polynomial.C (u (Fin.last m) a))
            (Fin.init (Function.update (Polynomial.C ∘ v_top) (Fin.last L') Polynomial.X)) 0 bend
            (fun _ ↦ Fin.last (m + 1))
            (fun a ↦ if a = l then colorOfLabel L_I L_II (L' + 1) I
              (topSiteCoord L_I (Fin.last L')) else Fin.last (m + 1))
            (Fin.init fun j ↦ colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j))) =
        Polynomial.C c0 := by
    refine ⟨∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
      lowerLayersWeight (trigR (K := K) q) 0 m k L_I L_II
          (fun r ↦ u r.castSucc) (u (Fin.last m)) v_I v_II
          (fun r j ↦ colorOfLabel L_I L_II (L' + 1) I (leftSiteCoord L_I r j))
          (fun r j ↦ colorOfLabel L_I L_II (L' + 1) I (rightSiteCoord L_I L_II (L' + 1) r j))
          (fun r ↦ r.succ.castSucc) (fun _ ↦ 0) 0 bend *
        layerGrid (trigR (K := K) q) 0 (u (Fin.last m)) (Fin.init v_top) 0 bend
          (fun _ ↦ Fin.last (m + 1))
          (fun a ↦ if a = l then colorOfLabel L_I L_II (L' + 1) I
            (topSiteCoord L_I (Fin.last L')) else Fin.last (m + 1))
          (Fin.init fun j ↦ colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j)), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun bend _ ↦ ?_
    rw [map_mul, lowerLayersWeight_map_trigR (Polynomial.C : K →+* Polynomial K),
      layerGrid_map_trigR (Polynomial.C : K →+* Polynomial K), hinit]
    have hz : (Polynomial.C : K →+* Polynomial K) ∘ (0 : Fin (m + 2) → K) = 0 :=
      funext fun _ ↦ map_zero _
    rw [hz]; rfl
  rcases hconst with ⟨c0, hc0⟩
  rw [hc0]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add, Function.update_self]
  exact natDegree_colWeight_trigR_le q (u (Fin.last m)) _ hlt l

end DegreeBound

/-! ### 2. Nested Korepin uniqueness (`eq_of_korepin_trig`) -/

section KorepinUniqueness

/-- Nested trigonometric Korepin uniqueness (Section 2.5): over any field `K` with `q ≠ 0`, any
two families `F` and `G` satisfying the degree bound, top-layer permutation symmetry, Case A and
Case B recursions, initial-condition reductions, and empty-top-layer reductions coincide on every
Foda--Manabe label tuple `I` and injective spectral tuple `u`. -/
theorem eq_of_korepin_trig {K : Type*} [Field K] (q : K) (hq : q ≠ 0)
    (F G : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ),
      ((p : Fin (m + 1)) → Fin (k p) → K) →
      ((r : Fin m) → Fin (L_I r) → K) →
      ((r : Fin m) → Fin (L_II r) → K) →
      (Fin L_top → K) → (Fin (m + 1) → Finset ℕ) → K)
    (hF_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (u : (p : Fin (m' + 2)) → Fin (k p) → K) (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
      (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K) (v_top : Fin 0 → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II 0 I →
      F k L_I L_II 0 u v_I v_II v_top I =
        F (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
          (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
          (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
          (mergedVarFin (v_I (Fin.last m')) Fin.elim0 (v_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I))
    (hG_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (u : (p : Fin (m' + 2)) → Fin (k p) → K) (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
      (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K) (v_top : Fin 0 → K)
      (I : Fin (m' + 2) → Finset ℕ), IsFodaManabeLabel k L_I L_II 0 I →
      G k L_I L_II 0 u v_I v_II v_top I =
        G (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
          (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
          (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
          (mergedVarFin (v_I (Fin.last m')) Fin.elim0 (v_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I))
    (hF_zero_topZero : ∀ (k : Fin 1 → ℕ) (u : (p : Fin 1) → Fin (k p) → K)
      (v_top : Fin 0 → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 I →
      F k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I = 1)
    (hG_zero_topZero : ∀ (k : Fin 1 → ℕ) (u : (p : Fin 1) → Fin (k p) → K)
      (v_top : Fin 0 → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 I →
      G k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I = 1)
    (hF_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      F k L_I L_II (L' + 1) u v_I v_II v_top I =
        (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
          F k L_I L_II L' u v_I v_II (Fin.init v_top) (caseBLabel L_I (L' + 1) I))
    (hG_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      G k L_I L_II (L' + 1) u v_I v_II v_top I =
        (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
          G k L_I L_II L' u v_I v_II (Fin.init v_top) (caseBLabel L_I (L' + 1) I))
    (hF_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (u : (p : Fin (m' + 2)) → Fin (k p) → K)
      (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
      (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      F k L_I L_II (L' + 1) u v_I v_II v_top I =
        (1 - q) * u (Fin.last (m' + 1)) a0 *
          (∏ j : Fin L', (u (Fin.last (m' + 1)) a0 - v_top j.castSucc)) *
          F (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
            (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
            (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
            (mergedVarFin (v_I (Fin.last m')) (fun _ : Fin 1 ↦ u (Fin.last (m' + 1)) a0)
              (v_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I))
    (hG_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (u : (p : Fin (m' + 2)) → Fin (k p) → K)
      (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
      (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      G k L_I L_II (L' + 1) u v_I v_II v_top I =
        (1 - q) * u (Fin.last (m' + 1)) a0 *
          (∏ j : Fin L', (u (Fin.last (m' + 1)) a0 - v_top j.castSucc)) *
          G (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
            (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
            (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
            (mergedVarFin (v_I (Fin.last m')) (fun _ : Fin 1 ↦ u (Fin.last (m' + 1)) a0)
              (v_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I))
    (hF_zero_initCond : ∀ (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
      (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I →
      L' + 1 ∈ I 0 →
      let a0 : Fin (k 0) := Fin.cast hk.symm 0
      F k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
        (1 - q) * u 0 a0 * ∏ j : Fin L', (u 0 a0 - v_top j.castSucc))
    (hG_zero_initCond : ∀ (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
      (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I →
      L' + 1 ∈ I 0 →
      let a0 : Fin (k 0) := Fin.cast hk.symm 0
      G k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
        (1 - q) * u 0 a0 * ∏ j : Fin L', (u 0 a0 - v_top j.castSucc))
    (hF_deg : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      ∃ P : Polynomial K, P.natDegree ≤ k (Fin.last m) - 1 ∧
        ∀ w : K, P.eval w =
          F k L_I L_II (L' + 1) u v_I v_II (Function.update v_top (Fin.last L') w) I)
    (hG_deg : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin (L' + 1) → K)
      (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      ∃ P : Polynomial K, P.natDegree ≤ k (Fin.last m) - 1 ∧
        ∀ w : K, P.eval w =
          G k L_I L_II (L' + 1) u v_I v_II (Function.update v_top (Fin.last L') w) I)
    (hF_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin L_top → K)
      (I : Fin (m + 1) → Finset ℕ) (σ : Equiv.Perm (Fin (k (Fin.last m)))),
      F k L_I L_II L_top (Function.update u (Fin.last m) (u (Fin.last m) ∘ σ)) v_I v_II v_top I =
        F k L_I L_II L_top u v_I v_II v_top I)
    (hG_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K) (v_I : (r : Fin m) → Fin (L_I r) → K)
      (v_II : (r : Fin m) → Fin (L_II r) → K) (v_top : Fin L_top → K)
      (I : Fin (m + 1) → Finset ℕ) (σ : Equiv.Perm (Fin (k (Fin.last m)))),
      G k L_I L_II L_top (Function.update u (Fin.last m) (u (Fin.last m) ∘ σ)) v_I v_II v_top I =
        G k L_I L_II L_top u v_I v_II v_top I)
    (hF_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (u : (p : Fin (m' + 2)) → Fin (k p) → K),
      Function.Injective (u (Fin.last (m' + 1))) →
      ∀ (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
        (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
        (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      v_top (Fin.last L') = q⁻¹ * u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) →
      ∀ (uNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1)))) (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → uNew (Fin.last (m' + 1)) a = u (Fin.last (m' + 1)) b) →
      (∀ (r : Fin (m' + 1)) (a : Fin (caseAK k r.castSucc)) (b : Fin (k r.castSucc)),
        a.1 = b.1 → uNew r.castSucc a = u r.castSucc b) →
      ∀ (v_IINew : (r : Fin (m' + 1)) → Fin (caseAL_II L_II r) → K),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
        (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
        v_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
          (u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (v_II (Fin.last m')) idx') →
      (∀ (r : Fin m') (idx : Fin (caseAL_II L_II r.castSucc))
        (idx' : Fin (L_II r.castSucc)), idx.1 = idx'.1 →
        v_IINew r.castSucc idx = v_II r.castSucc idx') →
      let zM : Fin (k' + 1) → K := u (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      F k L_I L_II (L' + 1) u v_I v_II v_top I =
        (1 - q) * zM (Fin.last k') *
          (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
          (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
          F (caseAK k) L_I (caseAL_II L_II) L' uNew v_I v_IINew (Fin.init v_top)
            (caseALabel L_I (L' + 1) I))
    (hG_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (u : (p : Fin (m' + 2)) → Fin (k p) → K),
      Function.Injective (u (Fin.last (m' + 1))) →
      ∀ (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
        (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
        (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      v_top (Fin.last L') = q⁻¹ * u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) →
      ∀ (uNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1)))) (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → uNew (Fin.last (m' + 1)) a = u (Fin.last (m' + 1)) b) →
      (∀ (r : Fin (m' + 1)) (a : Fin (caseAK k r.castSucc)) (b : Fin (k r.castSucc)),
        a.1 = b.1 → uNew r.castSucc a = u r.castSucc b) →
      ∀ (v_IINew : (r : Fin (m' + 1)) → Fin (caseAL_II L_II r) → K),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
        (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
        v_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
          (u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (v_II (Fin.last m')) idx') →
      (∀ (r : Fin m') (idx : Fin (caseAL_II L_II r.castSucc))
        (idx' : Fin (L_II r.castSucc)), idx.1 = idx'.1 →
        v_IINew r.castSucc idx = v_II r.castSucc idx') →
      let zM : Fin (k' + 1) → K := u (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      G k L_I L_II (L' + 1) u v_I v_II v_top I =
        (1 - q) * zM (Fin.last k') *
          (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
          (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
          G (caseAK k) L_I (caseAL_II L_II) L' uNew v_I v_IINew (Fin.init v_top)
            (caseALabel L_I (L' + 1) I))
    (hF_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (u : (p : Fin 1) → Fin (k p) → K), Function.Injective (u 0) →
      ∀ (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I →
      L' + 1 ∈ I 0 →
      v_top (Fin.last L') = q⁻¹ * u 0 (Fin.cast hk.symm (Fin.last k')) →
      ∀ (uNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → uNew 0 a = u 0 b) →
      let zM : Fin (k' + 1) → K := u 0 ∘ Fin.cast hk.symm
      F k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
        (1 - q) * zM (Fin.last k') *
          (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
          (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
          F (fun _ ↦ k 0 - 1) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) L' uNew
            (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (Fin.init v_top)
            (caseALabelZero (L' + 1) I))
    (hG_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (u : (p : Fin 1) → Fin (k p) → K), Function.Injective (u 0) →
      ∀ (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ),
      IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I →
      L' + 1 ∈ I 0 →
      v_top (Fin.last L') = q⁻¹ * u 0 (Fin.cast hk.symm (Fin.last k')) →
      ∀ (uNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → uNew 0 a = u 0 b) →
      let zM : Fin (k' + 1) → K := u 0 ∘ Fin.cast hk.symm
      G k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
        (1 - q) * zM (Fin.last k') *
          (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
          (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
          G (fun _ ↦ k 0 - 1) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) L' uNew
            (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (Fin.init v_top)
            (caseALabelZero (L' + 1) I))
    {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II L_top I) (hu : ∀ p, Function.Injective (u p)) :
    F k L_I L_II L_top u v_I v_II v_top I = G k L_I L_II L_top u v_I v_II v_top I := by
  suffices hmain : ∀ (m L_top : ℕ) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
      (u : (p : Fin (m + 1)) → Fin (k p) → K)
      (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
      (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ),
      IsFodaManabeLabel k L_I L_II L_top I → (∀ p, Function.Injective (u p)) →
      F k L_I L_II L_top u v_I v_II v_top I = G k L_I L_II L_top u v_I v_II v_top I from
    hmain m L_top k L_I L_II u v_I v_II v_top I hI hu
  intro m
  induction m with
  | zero =>
    intro L_top
    induction L_top with
    | zero =>
      intro k L_I L_II u v_I v_II v_top I hI _
      obtain rfl : L_I = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : L_II = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : v_I = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : v_II = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      rw [hF_zero_topZero k u v_top I hI, hG_zero_topZero k u v_top I hI]
    | succ L' ihL =>
      intro k L_I L_II u v_I v_II v_top I hI hu
      obtain rfl : L_I = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : L_II = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : v_I = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      obtain rfl : v_II = fun r ↦ Fin.elim0 r := funext fun r ↦ Fin.elim0 r
      by_cases hmem : topRightCoord (fun r ↦ Fin.elim0 r) (L' + 1) ∈ I (Fin.last 0)
      · have hmem0 : L' + 1 ∈ I 0 := by simpa [topRightCoord_def] using hmem
        have hkpos := k_last_pos_of_mem hI hmem
        change 1 ≤ k 0 at hkpos
        by_cases hk1 : k 0 = 1
        · rw [hF_zero_initCond k hk1 L' u v_top I hI hmem0,
            hG_zero_initCond k hk1 L' u v_top I hI hmem0]
        · obtain ⟨PF, hPF_deg, hPF_ev⟩ := hF_deg k _ _ L' u _ _ v_top I hI hmem
          obtain ⟨PG, hPG_deg, hPG_ev⟩ := hG_deg k _ _ L' u _ _ v_top I hI hmem
          have hdeg_F : PF.degree < ((Finset.univ : Finset (Fin (k 0))).card : WithBot ℕ) := by
            rw [Finset.card_fin]
            by_cases hP0 : PF = 0
            · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]
              exact hPF_deg.trans_lt (Nat.sub_lt hkpos zero_lt_one)
          have hdeg_G : PG.degree < ((Finset.univ : Finset (Fin (k 0))).card : WithBot ℕ) := by
            rw [Finset.card_fin]
            by_cases hQ0 : PG = 0
            · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]
              exact hPG_deg.trans_lt (Nat.sub_lt hkpos zero_lt_one)
          let nodes : Fin (k 0) → K := fun j ↦ q⁻¹ * u 0 j
          have hnodes : Set.InjOn nodes (Finset.univ : Finset (Fin (k 0))) := fun a _ b _ hab ↦
            hu 0 (mul_left_cancel₀ (inv_ne_zero hq) hab)
          have heval : ∀ j ∈ (Finset.univ : Finset (Fin (k 0))),
              PF.eval (nodes j) = PG.eval (nodes j) := by
            intro j _
            rw [hPF_ev, hPG_ev]
            let k' := k 0 - 1
            have hk : k 0 = k' + 1 := by omega
            let σ : Equiv.Perm (Fin (k 0)) := Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
            let u' := Function.update u 0 (u 0 ∘ σ)
            let v_top' := Function.update v_top (Fin.last L') (nodes j)
            have hu'0 : Function.Injective (u' 0) := by
              simpa [u'] using (hu 0).comp σ.injective
            have hv : v_top' (Fin.last L') =
                q⁻¹ * u' 0 (Fin.cast hk.symm (Fin.last k')) := by
              simp [v_top', nodes, u', σ]
            let uNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K := fun _ a ↦
              u' 0 ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le (k 0) 1)⟩
            have huNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)),
                a.1 = b.1 → uNew 0 a = u' 0 b := fun a b hab ↦
              congrArg (u' 0) (Fin.ext hab)
            have huNew_inj : ∀ p : Fin 1, Function.Injective (uNew p) := fun p a b hab ↦ by
              rw [Fin.eq_zero p] at a b hab
              exact Fin.ext (by simpa [Fin.eq_zero p] using Fin.mk.inj (hu'0 hab))
            have hI_red := isFodaManabeLabel_caseALabelZero (Nat.succ_pos L') hI hmem0
            let z0 : Fin 0 → ℕ := fun r ↦ Fin.elim0 r
            let v0 : (r : Fin 0) → Fin (z0 r) → K := fun r ↦ Fin.elim0 r
            have hu' : Function.update u (Fin.last 0) (u (Fin.last 0) ∘ σ) = u' := rfl
            rw [← hF_perm k z0 z0 (L' + 1) u v0 v0 v_top' I σ,
              ← hG_perm k z0 z0 (L' + 1) u v0 v0 v_top' I σ, hu']
            rw [hF_caseA_zero k k' hk L' u' hu'0 v_top' I hI hmem0 hv uNew huNew,
              hG_caseA_zero k k' hk L' u' hu'0 v_top' I hI hmem0 hv uNew huNew]
            congr 1
            exact ihL (fun _ ↦ k 0 - 1) z0 z0 uNew v0 v0 (Fin.init v_top')
              (caseALabelZero (L' + 1) I) hI_red huNew_inj
          have hPeq := Polynomial.eq_of_degrees_lt_of_eval_index_eq
            Finset.univ hnodes hdeg_F hdeg_G heval
          have hev_top := congrArg (Polynomial.eval (v_top (Fin.last L'))) hPeq
          rw [hPF_ev, hPG_ev, Function.update_eq_self] at hev_top
          exact hev_top
      · rw [hF_caseB k _ _ L' u _ _ v_top I hI hmem, hG_caseB k _ _ L' u _ _ v_top I hI hmem]
        congr 1
        exact ihL k _ _ u _ _ (Fin.init v_top) (caseBLabel _ (L' + 1) I)
          (isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem) hu
  | succ m' ihm =>
    intro L_top
    induction L_top with
    | zero =>
      intro k L_I L_II u v_I v_II v_top I hI hu
      rw [hF_topZero k L_I L_II u v_I v_II v_top I hI,
        hG_topZero k L_I L_II u v_I v_II v_top I hI]
      refine ihm _ _ _ _ _ _ _ _ _ (isFodaManabeLabel_topZeroLabel hI) fun r a b hab ↦ ?_
      exact Fin.ext (by simpa using congrArg Fin.val (hu r.castSucc hab))
    | succ L' ihL =>
      intro k L_I L_II u v_I v_II v_top I hI hu
      by_cases hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))
      · have hkpos := k_last_pos_of_mem hI hmem
        by_cases hk1 : k (Fin.last (m' + 1)) = 1
        · rw [hF_initCond k hk1 L_I L_II L' u v_I v_II v_top I hI hmem,
            hG_initCond k hk1 L_I L_II L' u v_I v_II v_top I hI hmem]
          congr 1
          refine ihm _ _ _ _ _ _ _ _ _
            (isFodaManabeLabel_initCondLabel (Nat.succ_pos L') hI hk1 hmem) fun r a b hab ↦ ?_
          exact Fin.ext (by simpa using congrArg Fin.val (hu r.castSucc hab))
        · obtain ⟨PF, hPF_deg, hPF_ev⟩ := hF_deg k L_I L_II L' u v_I v_II v_top I hI hmem
          obtain ⟨PG, hPG_deg, hPG_ev⟩ := hG_deg k L_I L_II L' u v_I v_II v_top I hI hmem
          have hdeg_F : PF.degree <
              ((Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))).card : WithBot ℕ) := by
            rw [Finset.card_fin]
            by_cases hP0 : PF = 0
            · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]
              exact hPF_deg.trans_lt (Nat.sub_lt hkpos zero_lt_one)
          have hdeg_G : PG.degree <
              ((Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))).card : WithBot ℕ) := by
            rw [Finset.card_fin]
            by_cases hQ0 : PG = 0
            · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]
              exact hPG_deg.trans_lt (Nat.sub_lt hkpos zero_lt_one)
          let nodes : Fin (k (Fin.last (m' + 1))) → K := fun j ↦ q⁻¹ * u (Fin.last (m' + 1)) j
          have hnodes : Set.InjOn nodes
              (Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))) := fun a _ b _ hab ↦
            hu (Fin.last (m' + 1)) (mul_left_cancel₀ (inv_ne_zero hq) hab)
          have heval : ∀ j ∈ (Finset.univ : Finset (Fin (k (Fin.last (m' + 1))))),
              PF.eval (nodes j) = PG.eval (nodes j) := by
            intro j _
            rw [hPF_ev, hPG_ev]
            let k' := k (Fin.last (m' + 1)) - 1
            have hk : k (Fin.last (m' + 1)) = k' + 1 := by omega
            let σ : Equiv.Perm (Fin (k (Fin.last (m' + 1)))) :=
              Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
            let u' := Function.update u (Fin.last (m' + 1)) (u (Fin.last (m' + 1)) ∘ σ)
            let v_top' := Function.update v_top (Fin.last L') (nodes j)
            have hu'_last : Function.Injective (u' (Fin.last (m' + 1))) := by
              simpa [u'] using (hu (Fin.last (m' + 1))).comp σ.injective
            have hv : v_top' (Fin.last L') =
                q⁻¹ * u' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) := by
              simp [v_top', nodes, u', σ]
            let uNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K :=
              Fin.lastCases
                (fun a ↦ u' (Fin.last (m' + 1))
                  ⟨a.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq a.2 (caseAK_last k))
                    (Nat.sub_le _ 1)⟩)
                (fun r a ↦ u' r.castSucc (Fin.cast (caseAK_castSucc k r) a))
            have huNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
                (b : Fin (k (Fin.last (m' + 1)))),
                a.1 = b.1 → uNew (Fin.last (m' + 1)) a = u' (Fin.last (m' + 1)) b := by
              intro a b hab; simp only [uNew, Fin.lastCases_last]
              exact congrArg (u' (Fin.last (m' + 1))) (Fin.ext hab)
            have huNew_cast : ∀ (r : Fin (m' + 1)) (a : Fin (caseAK k r.castSucc))
                (b : Fin (k r.castSucc)), a.1 = b.1 → uNew r.castSucc a = u' r.castSucc b := by
              intro r a b hab; simp only [uNew, Fin.lastCases_castSucc]
              exact congrArg (u' r.castSucc) (Fin.ext (by simpa using hab))
            have huNew_inj : ∀ p : Fin (m' + 2), Function.Injective (uNew p) := by
              refine Fin.lastCases (fun a b hab ↦ ?_) (fun r a b hab ↦ ?_)
              · simp only [uNew, Fin.lastCases_last] at hab
                exact Fin.ext (Fin.mk.inj (hu'_last hab))
              · simp only [uNew, Fin.lastCases_castSucc] at hab
                have hu'r : u' r.castSucc = u r.castSucc :=
                  Function.update_of_ne (Fin.castSucc_lt_last r).ne _ _
                rw [hu'r] at hab
                exact Fin.cast_injective _ (hu r.castSucc hab)
            let v_IINew : (r : Fin (m' + 1)) → Fin (caseAL_II L_II r) → K :=
              Fin.lastCases
                (fun idx ↦ Fin.cons (α := fun _ ↦ K)
                  (u' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                  (v_II (Fin.last m')) (Fin.cast (caseAL_II_last L_II) idx))
                (fun r idx ↦ v_II r.castSucc
                  (Fin.cast (caseAL_II_of_ne L_II (Fin.castSucc_lt_last r).ne) idx))
            have hvII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
                (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
                v_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
                  (u' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                  (v_II (Fin.last m')) idx' := by
              intro idx idx' hidx; simp only [v_IINew, Fin.lastCases_last]
              exact congrArg _ (Fin.ext (by simpa using hidx))
            have hvII_cast : ∀ (r : Fin m') (idx : Fin (caseAL_II L_II r.castSucc))
                (idx' : Fin (L_II r.castSucc)), idx.1 = idx'.1 →
                v_IINew r.castSucc idx = v_II r.castSucc idx' := by
              intro r idx idx' hidx; simp only [v_IINew, Fin.lastCases_castSucc]
              exact congrArg (v_II r.castSucc) (Fin.ext (by simpa using hidx))
            have hI_red := isFodaManabeLabel_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI
            rw [← hF_perm k L_I L_II (L' + 1) u v_I v_II v_top' I σ,
              ← hG_perm k L_I L_II (L' + 1) u v_I v_II v_top' I σ]
            change F k L_I L_II (L' + 1) u' v_I v_II v_top' I =
              G k L_I L_II (L' + 1) u' v_I v_II v_top' I
            rw [hF_caseA_succ k k' hk L_I L_II L' u' hu'_last v_I v_II v_top' I hI hmem hv
                uNew huNew_last huNew_cast v_IINew hvII_last hvII_cast,
              hG_caseA_succ k k' hk L_I L_II L' u' hu'_last v_I v_II v_top' I hI hmem hv
                uNew huNew_last huNew_cast v_IINew hvII_last hvII_cast]
            congr 1
            exact ihL (caseAK k) L_I (caseAL_II L_II) uNew v_I v_IINew (Fin.init v_top')
              (caseALabel L_I (L' + 1) I) hI_red huNew_inj
          have hPeq := Polynomial.eq_of_degrees_lt_of_eval_index_eq
            Finset.univ hnodes hdeg_F hdeg_G heval
          have hev_top := congrArg (Polynomial.eval (v_top (Fin.last L'))) hPeq
          rw [hPF_ev, hPG_ev, Function.update_eq_self] at hev_top
          exact hev_top
      · rw [hF_caseB k L_I L_II L' u v_I v_II v_top I hI hmem,
          hG_caseB k L_I L_II L' u v_I v_II v_top I hI hmem]
        congr 1
        exact ihL k L_I L_II u v_I v_II (Fin.init v_top) (caseBLabel L_I (L' + 1) I)
          (isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem) hu

end KorepinUniqueness

end Papers.arxiv_2412_13561
