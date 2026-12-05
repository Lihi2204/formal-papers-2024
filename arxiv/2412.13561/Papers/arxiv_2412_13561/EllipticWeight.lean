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

public import Papers.arxiv_2412_13561.EllipticRMatrix
public import Papers.arxiv_2412_13561.LayerRecursions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elliptic Multi-Layer Partition Function and Proposition 3.2 Recursions

Formalizes the elliptic $\mathfrak{gl}_{M+1}$ vertex partition function `psiEll` (Section 3.2,
eq. `\eqref{ellipticwavefunction}`) and Proposition 3.2 of Gerrard--Motegi--Sakai
(`arXiv:2412.13561v1`), under standard Lean axioms:

* `psiEll`, `psiEll_def`: multi-layer vertex partition function built from `ellipticR`.
* `psiEll_continuous_top`, `psiEll_continuous_wTop`: single-entry continuity in the top-layer
  spectral parameters `z (Fin.last m) a` and `w_top j`.
* `psiEll_swap_top`, `psiEll_perm_top`: unconditional permutation symmetry in `z (Fin.last m)` on
  `IsGenericDynParam τ γ lam` (Proposition 3.2(2)).
* `psiEllTopAlpha`, `psiEllTopChar`, `psiEll_mem_thetaSpace`, `psiEll_add_one`, `psiEll_add_tau`:
  theta-space membership and quasi-periodicity in $w^{(M)}_{L_M}$ (Proposition 3.2(1)).
* `psiEll_caseB`, `psiEll_caseA_succ`, `psiEll_caseA_zero`, `psiEll_initCond`,
  `psiEll_zero_initCond`, `psiEll_topZero`, `psiEll_zero_topZero`: Case B, Case A, initial
  condition, and empty-top-layer recursions (Proposition 3.2(3)--(5)).
-/

public section

open Complex Filter Topology
open scoped BigOperators Matrix Real

namespace Papers.arxiv_2412_13561

/-! ### 1. Elliptic multi-layer partition function `psiEll` and continuity -/

section DefinitionAndContinuity

/-- Elliptic multi-layer $\mathfrak{gl}_{m+2}$ vertex partition function
(Section 3.2, eq. `\eqref{ellipticwavefunction}`). -/
noncomputable def psiEll (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  multiLayerPsi (@ellipticR τ γ (m + 2)) γ k L_I L_II L_top z w_I w_II w_top I lam

theorem psiEll_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam =
      multiLayerPsi (@ellipticR τ γ (m + 2)) γ k L_I L_II L_top z w_I w_II w_top I lam := by
  rfl

private theorem continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hfin : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hfin Finset.univ

private theorem continuous_singleCol_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] :
    ∀ {K_aux : ℕ} (fz : X → Fin K_aux → ℂ) (fw : X → ℂ) (lam : Fin N → ℂ)
      (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
      (∀ a, Continuous fun x ↦ fz x a) → Continuous fw →
      Continuous fun x ↦
        singleCol (@ellipticR τ γ N) γ (fz x) (fw x) lam auxIn bot auxOut top
  | 0, _, _, _, _, _, _, _, _, _ => by simp_rw [singleCol_zero]; exact continuous_const
  | _ + 1, fz, fw, lam, auxIn, bot, auxOut, top, hfz, hfw => by
    simp_rw [singleCol_succ]
    refine continuous_sum_univ _ fun v ↦ ?_
    exact (ellipticR_continuous_entry τ γ lam (auxOut 0, top) (auxIn 0, v)
      (hfz 0) hfw).mul (continuous_singleCol_ellipticR (fun x a ↦ fz x a.succ) fw
        (lam - Pi.single (auxIn 0) γ) (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v
        (fun a ↦ hfz a.succ) hfw)

private theorem continuous_layerGrid_ellipticR {τ γ : ℂ} {N K_aux : ℕ} {X : Type*}
    [TopologicalSpace X] :
    ∀ {N_q : ℕ} (fz : X → Fin K_aux → ℂ) (fw : X → Fin N_q → ℂ) (lam : Fin N → ℂ)
      (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
      (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
      (∀ a, Continuous fun x ↦ fz x a) → (∀ c, Continuous fun x ↦ fw x c) →
      Continuous fun x ↦
        layerGrid (@ellipticR τ γ N) γ (fz x) (fw x) lam auxIn botIn auxOut topOut
  | 0, _, _, _, _, _, _, _, _, _ => by simp_rw [layerGrid_zero]; exact continuous_const
  | _ + 1, fz, fw, lam, auxIn, botIn, auxOut, topOut, hfz, hfw => by
    simp_rw [layerGrid_succ]
    refine continuous_sum_univ _ fun mid ↦ ?_
    exact (continuous_singleCol_ellipticR fz (fun x ↦ fw x 0) lam auxIn (botIn 0) mid
      (topOut 0) hfz (hfw 0)).mul (continuous_layerGrid_ellipticR fz (fun x c ↦ fw x c.succ)
        (lam - Pi.single (topOut 0) γ) mid (fun c ↦ botIn c.succ) auxOut
        (fun c ↦ topOut c.succ) hfz (fun c ↦ hfw c.succ))

private theorem continuous_mergedVarFin {L₁ K₂ L₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {fI : X → Fin L₁ → ℂ} {fu : X → Fin K₂ → ℂ} {fII : X → Fin L₂ → ℂ}
    (hfI : ∀ i, Continuous fun x ↦ fI x i) (hfu : ∀ j, Continuous fun x ↦ fu x j)
    (hfII : ∀ k, Continuous fun x ↦ fII x k) (idx : Fin (L₁ + K₂ + L₂)) :
    Continuous fun x ↦ mergedVarFin (fI x) (fu x) (fII x) idx := by
  simp_rw [mergedVarFin_def]
  split_ifs
  · exact hfI _
  · exact hfu _
  · exact hfII _

private theorem continuous_lowerLayersWeight_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
      (fx : X → (q : Fin p) → Fin (k q.castSucc) → ℂ) (fxt : X → Fin (k (Fin.last p)) → ℂ)
      (fyI : X → (q : Fin p) → Fin (L_I q) → ℂ) (fyII : X → (q : Fin p) → Fin (L_II q) → ℂ)
      (col_I : (q : Fin p) → Fin (L_I q) → Fin N)
      (col_II : (q : Fin p) → Fin (L_II q) → Fin N)
      (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → ℂ)
      (bendTop : Fin (k (Fin.last p)) → Fin N),
      (∀ q a, Continuous fun x ↦ fx x q a) → (∀ a, Continuous fun x ↦ fxt x a) →
      (∀ q j, Continuous fun x ↦ fyI x q j) → (∀ q j, Continuous fun x ↦ fyII x q j) →
      Continuous fun x ↦
        lowerLayersWeight (@ellipticR τ γ N) γ p k L_I L_II (fx x) (fxt x) (fyI x) (fyII x)
          col_I col_II rowCol leftInit lamNext bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp_rw [lowerLayersWeight_zero]; exact continuous_const
  | p' + 1, k, L_I, L_II, fx, fxt, fyI, fyII, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop, hfx, hfxt, hfyI, hfyII => by
    simp_rw [lowerLayersWeight_succ]
    refine continuous_sum_univ _ fun bendPrev ↦ ?_
    have hlow := continuous_lowerLayersWeight_ellipticR (τ := τ) (γ := γ) p'
      (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc)
      (fun x q ↦ fx x q.castSucc) (fun x ↦ fx x (Fin.last p')) (fun x q ↦ fyI x q.castSucc)
      (fun x q ↦ fyII x q.castSucc) (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc)
      (fun q ↦ rowCol q.castSucc) leftInit
      (lamNext + ∑ j : Fin (L_I (Fin.last p')),
        (Pi.single (col_I (Fin.last p') j) γ : Fin N → ℂ))
      bendPrev (fun q a ↦ hfx q.castSucc a) (hfx (Fin.last p'))
      (fun q j ↦ hfyI q.castSucc j) (fun q j ↦ hfyII q.castSucc j)
    have hlg := continuous_layerGrid_ellipticR (τ := τ) (γ := γ)
      (fun x ↦ fx x (Fin.last p'))
      (fun x ↦ mergedVarFin (fyI x (Fin.last p')) (fxt x) (fyII x (Fin.last p')))
      (lamNext + ∑ j : Fin (L_I (Fin.last p')),
        (Pi.single (col_I (Fin.last p') j) γ : Fin N → ℂ))
      bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
      (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
      (hfx (Fin.last p'))
      (continuous_mergedVarFin (hfyI (Fin.last p')) hfxt (hfyII (Fin.last p')))
    exact hlow.mul hlg

private theorem continuous_psiEll_of {τ γ : ℂ} {m : ℕ} {X : Type*} [TopologicalSpace X]
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (fz : X → (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (fwI : X → (q : Fin m) → Fin (L_I q) → ℂ) (fwII : X → (q : Fin m) → Fin (L_II q) → ℂ)
    (fwTop : X → Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hfz : ∀ p a, Continuous fun x ↦ fz x p a) (hfwI : ∀ q j, Continuous fun x ↦ fwI x q j)
    (hfwII : ∀ q j, Continuous fun x ↦ fwII x q j)
    (hfwTop : ∀ j, Continuous fun x ↦ fwTop x j) :
    Continuous fun x ↦
      psiEll τ γ k L_I L_II L_top (fz x) (fwI x) (fwII x) (fwTop x) I lam := by
  simp_rw [psiEll_def, multiLayerPsi_def, multiLayerPsiColor_def]
  refine continuous_sum_univ _ fun bend ↦ ?_
  have hlow := continuous_lowerLayersWeight_ellipticR (τ := τ) (γ := γ) m k L_I L_II
    (fun x q ↦ fz x q.castSucc) (fun x ↦ fz x (Fin.last m)) fwI fwII
    (fun q j ↦ colorOfLabel L_I L_II L_top I (leftSiteCoord L_I q j))
    (fun q j ↦ colorOfLabel L_I L_II L_top I (rightSiteCoord L_I L_II L_top q j))
    (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend
    (fun q a ↦ hfz q.castSucc a) (hfz (Fin.last m)) hfwI hfwII
  have hlg := continuous_layerGrid_ellipticR (τ := τ) (γ := γ)
    (fun x ↦ fz x (Fin.last m)) fwTop lam bend
    (fun _ ↦ Fin.last (m + 1)) (fun _ ↦ Fin.last (m + 1))
    (fun j ↦ colorOfLabel L_I L_II L_top I (topSiteCoord L_I j))
    (hfz (Fin.last m)) hfwTop
  exact hlow.mul hlg

/-- Continuity of `psiEll` in a single top-layer auxiliary spectral parameter
`z (Fin.last m) a`. -/
theorem psiEll_continuous_top (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (a : Fin (k (Fin.last m))) :
    Continuous fun t : ℂ ↦
      psiEll τ γ k L_I L_II L_top
        (Function.update z (Fin.last m) (Function.update (z (Fin.last m)) a t))
        w_I w_II w_top I lam := by
  refine continuous_psiEll_of k L_I L_II L_top _ _ _ _ I lam (fun p b ↦ ?_)
    (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const) (fun _ ↦ continuous_const)
  by_cases hp : p = Fin.last m
  · subst hp
    simp only [Function.update_self]
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hb]; exact continuous_const
  · simp only [Function.update_of_ne hp]; exact continuous_const

/-- Continuity of `psiEll` in a single top-layer quantum spectral parameter `w_top j`. -/
theorem psiEll_continuous_wTop (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (j : Fin L_top) :
    Continuous fun w : ℂ ↦
      psiEll τ γ k L_I L_II L_top z w_I w_II (Function.update w_top j w) I lam := by
  refine continuous_psiEll_of k L_I L_II L_top _ _ _ _ I lam (fun _ _ ↦ continuous_const)
    (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const) fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [Function.update_self]; exact continuous_id
  · simp only [Function.update_of_ne hi]; exact continuous_const

end DefinitionAndContinuity

/-! ### 2. Unconditional top-layer permutation symmetry (Proposition 3.2(2)) -/

section TopSymmetry

private theorem ellipticR_eq_zero_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im) (γ : ℂ) {N : ℕ}
    (z w : ℂ) (lam : Fin N → ℂ) : ellipticR τ γ z w lam = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [ellipticR_def, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;>
    simp [ellipticAlpha_def, ellipticBeta_def, ellipticTheta_eq_zero_of_not_im_pos hτ]

private theorem singleCol_ellipticR_indep_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im) (γ : ℂ)
    {N : ℕ} :
    ∀ {K_aux : ℕ} (z₁ z₂ : Fin K_aux → ℂ) (w₁ w₂ : ℂ) (lam : Fin N → ℂ)
      (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
      singleCol (@ellipticR τ γ N) γ z₁ w₁ lam auxIn bot auxOut top =
        singleCol (@ellipticR τ γ N) γ z₂ w₂ lam auxIn bot auxOut top
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [singleCol_zero]
  | _ + 1, z₁, z₂, w₁, w₂, lam, auxIn, bot, auxOut, top => by
    simp only [singleCol_succ, ellipticR_eq_zero_of_not_im_pos hτ, Matrix.zero_apply, zero_mul]

private theorem layerGrid_ellipticR_indep_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im) (γ : ℂ)
    {N K_aux : ℕ} :
    ∀ {N_q : ℕ} (z₁ z₂ : Fin K_aux → ℂ) (w₁ w₂ : Fin N_q → ℂ) (lam : Fin N → ℂ)
      (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
      (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
      layerGrid (@ellipticR τ γ N) γ z₁ w₁ lam auxIn botIn auxOut topOut =
        layerGrid (@ellipticR τ γ N) γ z₂ w₂ lam auxIn botIn auxOut topOut
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [layerGrid_zero]
  | _ + 1, z₁, z₂, w₁, w₂, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, layerGrid_succ]
    refine Finset.sum_congr rfl fun mid _ ↦ congrArg₂ (· * ·)
      (singleCol_ellipticR_indep_of_not_im_pos hτ γ z₁ z₂ (w₁ 0) (w₂ 0) lam auxIn (botIn 0) mid
        (topOut 0))
      (layerGrid_ellipticR_indep_of_not_im_pos hτ γ z₁ z₂ (fun c ↦ w₁ c.succ)
        (fun c ↦ w₂ c.succ) (lam - Pi.single (topOut 0) γ) mid (fun c ↦ botIn c.succ) auxOut
        (fun c ↦ topOut c.succ))

private theorem lowerLayersWeight_ellipticR_indep_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im)
    (γ : ℂ) {N : ℕ} :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
      (x₁ x₂ : (q : Fin p) → Fin (k q.castSucc) → ℂ)
      (xt₁ xt₂ : Fin (k (Fin.last p)) → ℂ)
      (yI : (q : Fin p) → Fin (L_I q) → ℂ) (yII : (q : Fin p) → Fin (L_II q) → ℂ)
      (col_I : (q : Fin p) → Fin (L_I q) → Fin N)
      (col_II : (q : Fin p) → Fin (L_II q) → Fin N)
      (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → ℂ)
      (bendTop : Fin (k (Fin.last p)) → Fin N),
      lowerLayersWeight (@ellipticR τ γ N) γ p k L_I L_II x₁ xt₁ yI yII col_I col_II
          rowCol leftInit lamNext bendTop =
        lowerLayersWeight (@ellipticR τ γ N) γ p k L_I L_II x₂ xt₂ yI yII col_I col_II
          rowCol leftInit lamNext bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [lowerLayersWeight_zero]
  | p' + 1, k, L_I, L_II, x₁, x₂, xt₁, xt₂, yI, yII, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ]
    refine Finset.sum_congr rfl fun bendPrev _ ↦ congrArg₂ (· * ·)
      (lowerLayersWeight_ellipticR_indep_of_not_im_pos hτ γ p' (fun q ↦ k q.castSucc)
        (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc) (fun q ↦ x₁ q.castSucc)
        (fun q ↦ x₂ q.castSucc) (x₁ (Fin.last p')) (x₂ (Fin.last p')) (fun q ↦ yI q.castSucc)
        (fun q ↦ yII q.castSucc) (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc)
        (fun q ↦ rowCol q.castSucc) leftInit _ bendPrev)
      (layerGrid_ellipticR_indep_of_not_im_pos hτ γ (x₁ (Fin.last p')) (x₂ (Fin.last p'))
        (mergedVarFin (yI (Fin.last p')) xt₁ (yII (Fin.last p')))
        (mergedVarFin (yI (Fin.last p')) xt₂ (yII (Fin.last p'))) _ bendPrev
        (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
        (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p'))))

private theorem psiEll_eq_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im) (γ : ℂ) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (z₁ z₂ : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    psiEll τ γ k L_I L_II L_top z₁ w_I w_II w_top I lam =
      psiEll τ γ k L_I L_II L_top z₂ w_I w_II w_top I lam := by
  rw [psiEll_def, psiEll_def, multiLayerPsi_def, multiLayerPsi_def,
    multiLayerPsiColor_def, multiLayerPsiColor_def]
  refine Finset.sum_congr rfl fun bend _ ↦ congrArg₂ (· * ·)
    (lowerLayersWeight_ellipticR_indep_of_not_im_pos hτ γ m k L_I L_II
      (fun q ↦ z₁ q.castSucc) (fun q ↦ z₂ q.castSucc) (z₁ (Fin.last m)) (z₂ (Fin.last m))
      w_I w_II _ _ (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend)
    (layerGrid_ellipticR_indep_of_not_im_pos hτ γ (z₁ (Fin.last m)) (z₂ (Fin.last m))
      w_top w_top lam bend (fun _ ↦ Fin.last (m + 1)) (fun _ ↦ Fin.last (m + 1)) _)

private theorem countable_sub_periodLattice {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) :
    {w : ℂ | w - c ∈ EllipticGamma.periodLattice τ}.Countable := by
  have heq : {w : ℂ | w - c ∈ EllipticGamma.periodLattice τ} =
      (fun x ↦ x + c) '' (EllipticGamma.periodLattice τ : Set ℂ) := by
    ext w; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun hw ↦ ⟨w - c, hw, sub_add_cancel w c⟩,
      fun ⟨x, hx, hxw⟩ ↦ by simpa [← hxw] using hx⟩
  rw [heq]; exact (countable_periodLattice hτ).image _

private theorem perm_fin_induction_ell {n : ℕ} {P : Equiv.Perm (Fin n) → Prop}
    (hone : P 1) (hmul : ∀ τ₁ τ₂, P τ₁ → P τ₂ → P (τ₁ * τ₂))
    (hadj : ∀ (a : Fin n) (ha : a.1 + 1 < n), P (Equiv.swap a ⟨a.1 + 1, ha⟩))
    (σ : Equiv.Perm (Fin n)) : P σ := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1]; exact hone
  | succ n' =>
    have hmem :
        σ ∈ Submonoid.closure (Set.range fun i : Fin n' ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ n']; trivial
    refine Submonoid.closure_induction ?_ hone (fun _ _ _ _ h₁ h₂ ↦ hmul _ _ h₁ h₂) hmem
    rintro _ ⟨i, rfl⟩
    have hi : i.castSucc.1 + 1 < n' + 1 := Nat.succ_lt_succ i.2
    have heq : (⟨i.castSucc.1 + 1, hi⟩ : Fin (n' + 1)) = i.succ := Fin.ext rfl
    dsimp only; rw [← heq]; exact hadj i.castSucc hi

/-- Unconditional adjacent transposition symmetry in the top-layer spectral parameters
`z (Fin.last m)` for `psiEll` on `IsGenericDynParam τ γ lam`. -/
theorem psiEll_swap_top {τ γ : ℂ} {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (a : Fin (k (Fin.last m)))
    (ha : a.1 + 1 < k (Fin.last m)) :
    let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
    psiEll τ γ k L_I L_II L_top
        (Function.update z (Fin.last m) (z (Fin.last m) ∘ Equiv.swap a j))
        w_I w_II w_top I lam =
      psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam := by
  dsimp only
  let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
  by_cases hτ : 0 < τ.im
  · have haj : a ≠ j := Fin.ne_of_val_ne (by simp [j])
    let zAt : ℂ → (p : Fin (m + 1)) → Fin (k p) → ℂ :=
      fun t ↦ Function.update z (Fin.last m) (Function.update (z (Fin.last m)) a t)
    let L : ℂ → ℂ := fun t ↦
      psiEll τ γ k L_I L_II L_top
        (Function.update (zAt t) (Fin.last m) ((zAt t) (Fin.last m) ∘ Equiv.swap a j))
        w_I w_II w_top I lam
    let R : ℂ → ℂ := fun t ↦ psiEll τ γ k L_I L_II L_top (zAt t) w_I w_II w_top I lam
    have hcontL : Continuous L := by
      refine continuous_psiEll_of k L_I L_II L_top _ _ _ _ I lam (fun p b ↦ ?_)
        (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const) (fun _ ↦ continuous_const)
      by_cases hp : p = Fin.last m
      · subst hp
        simp only [Function.update_self, Function.comp_apply, zAt]
        by_cases hba : Equiv.swap a j b = a
        · simp_rw [hba, Function.update_self]; exact continuous_id
        · simp_rw [Function.update_of_ne hba]; exact continuous_const
      · simp only [Function.update_of_ne hp, zAt]; exact continuous_const
    have hcontR : Continuous R :=
      psiEll_continuous_top τ γ k L_I L_II L_top z w_I w_II w_top I lam a
    have hdense :
        Dense {t : ℂ | t - (z (Fin.last m) j + γ) ∈ EllipticGamma.periodLattice τ}ᶜ :=
      (countable_sub_periodLattice hτ (z (Fin.last m) j + γ)).dense_compl ℂ
    have hoff : ∀ t ∈ {t : ℂ | t - (z (Fin.last m) j + γ) ∈ EllipticGamma.periodLattice τ}ᶜ,
        L t = R t := fun t ht ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sub_add_eq_sub_sub] at ht
      have hswap := multiLayerPsi_swap_top (P := IsGenericDynParam τ γ)
        (R := @ellipticR τ γ (m + 2)) (γ := γ) (fun z₁ z₂ ↦ ellipticTheta τ (z₁ - z₂ - γ))
        (isIceVertex_ellipticR τ γ (m + 2)) (ellipticR_dybe τ γ (m + 2))
        (fun _ μ h ↦ h.sub_single μ)
        (fun z₁ z₂ Λ c _ ↦ ellipticR_apply_diag_same τ γ z₁ z₂ Λ c)
        k L_I L_II L_top (zAt t) w_I w_II w_top I lam hlam a ha
      dsimp only at hswap
      have hza : zAt t (Fin.last m) a = t := by simp [zAt]
      have hzj : zAt t (Fin.last m) j = z (Fin.last m) j := by
        simp [zAt, Function.update_of_ne haj.symm]
      have hne : ellipticTheta τ (zAt t (Fin.last m) a - zAt t (Fin.last m) j - γ) ≠ 0 := by
        rw [hza, hzj]; exact ellipticTheta_ne_zero_of_notMem hτ ht
      rw [← psiEll_def, ← psiEll_def] at hswap
      exact mul_right_cancel₀ hne (hswap.symm.trans (mul_comm _ _))
    have hev := congrFun (hcontL.ext_on hdense hcontR hoff) (z (Fin.last m) a)
    have hza : zAt (z (Fin.last m) a) = z := by simp [zAt]
    simpa [L, R, hza] using hev
  · exact psiEll_eq_of_not_im_pos hτ γ k L_I L_II L_top _ z w_I w_II w_top I lam

/-- Unconditional permutation symmetry in the top-layer spectral parameters `z (Fin.last m)`
for `psiEll` on `IsGenericDynParam τ γ lam` (Proposition 3.2(2)). -/
theorem psiEll_perm_top {τ γ : ℂ} {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (σ : Equiv.Perm (Fin (k (Fin.last m)))) :
    psiEll τ γ k L_I L_II L_top
        (Function.update z (Fin.last m) (z (Fin.last m) ∘ σ)) w_I w_II w_top I lam =
      psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam := by
  have hgen : ∀ τp : Equiv.Perm (Fin (k (Fin.last m))),
      ∀ zTop : Fin (k (Fin.last m)) → ℂ,
      psiEll τ γ k L_I L_II L_top (Function.update z (Fin.last m) (zTop ∘ τp))
          w_I w_II w_top I lam =
        psiEll τ γ k L_I L_II L_top (Function.update z (Fin.last m) zTop)
          w_I w_II w_top I lam := by
    refine perm_fin_induction_ell (fun _ ↦ rfl) (fun τ₁ τ₂ h₁ h₂ zTop ↦ ?_)
      (fun a ha zTop ↦ ?_)
    · exact (h₂ (zTop ∘ τ₁)).trans (h₁ zTop)
    · have hs := psiEll_swap_top k L_I L_II L_top (Function.update z (Fin.last m) zTop)
        w_I w_II w_top I hlam a ha
      dsimp only at hs; rwa [Function.update_self, Function.update_idem] at hs
  simpa [Function.update_eq_self] using hgen σ (z (Fin.last m))

end TopSymmetry

/-! ### 3. Theta-space membership and quasi-periodicity (Proposition 3.2(1)) -/

section ThetaMembership

/-- Shift sum $\alpha$ determining the quasi-periodicity character of `psiEll` in $w^{(M)}_{L_M}$
(Proposition 3.2(1), eqs. (21)--(22)). -/
noncomputable def psiEllTopAlpha (_τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
  (∑ i : Fin (k (Fin.last m)), z (Fin.last m) i) - lam c + lam (Fin.last (m + 1)) -
    γ * (((L' + 1 : ℕ) : ℂ) -
      (colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last m) (topRightCoord L_I (L' + 1)) c : ℂ))

theorem psiEllTopAlpha_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (I : Fin (m + 1) → Finset ℕ)
    (lam : Fin (m + 2) → ℂ) :
    psiEllTopAlpha τ γ k L_I L_II L' z I lam =
      let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
      (∑ i : Fin (k (Fin.last m)), z (Fin.last m) i) - lam c + lam (Fin.last (m + 1)) -
        γ * (((L' + 1 : ℕ) : ℂ) -
          (colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
            (Fin.last m) (topRightCoord L_I (L' + 1)) c : ℂ)) := by
  rfl

/-- Period-lattice character $\chi$ associated with `psiEll` as a function of $w^{(M)}_{L_M}$. -/
noncomputable def psiEllTopChar (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) (hτ : 0 < τ.im) :
    AddChar (EllipticGamma.periodLattice τ) ℂˣ :=
  EllipticGamma.mkPeriodLatticeChar hτ.ne' ((-1 : ℂˣ) ^ k (Fin.last m))
    ((-1 : ℂˣ) ^ k (Fin.last m) *
      Units.mk0 (cexp (2 * π * Complex.I * psiEllTopAlpha τ γ k L_I L_II L' z I lam))
        (Complex.exp_ne_zero _))

@[simp, grind =]
theorem psiEllTopChar_one (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (I : Fin (m + 1) → Finset ℕ)
    (lam : Fin (m + 2) → ℂ) (hτ : 0 < τ.im) :
    (psiEllTopChar τ γ k L_I L_II L' z I lam hτ
      ⟨1, EllipticGamma.one_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ k (Fin.last m) := by
  simp [psiEllTopChar]

@[simp, grind =]
theorem psiEllTopChar_tau (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (I : Fin (m + 1) → Finset ℕ)
    (lam : Fin (m + 2) → ℂ) (hτ : 0 < τ.im) :
    (psiEllTopChar τ γ k L_I L_II L' z I lam hτ
      ⟨τ, EllipticGamma.tau_mem_periodLattice τ⟩ : ℂ) =
      (-1 : ℂ) ^ k (Fin.last m) *
        cexp (2 * π * Complex.I * psiEllTopAlpha τ γ k L_I L_II L' z I lam) := by
  simp [psiEllTopChar]

private theorem topSiteCoord_last_eq_topRightCoord {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem card_fin_gt {n : ℕ} (l : Fin n) :
    (Finset.univ.filter fun a : Fin n ↦ l < a).card = n - 1 - l.1 := by
  have heq : Finset.univ.filter (fun a : Fin n ↦ l < a) =
      (Finset.Ico (l.1 + 1) n).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico, Fin.lt_def]
    exact ⟨fun ha ↦ ⟨a.1, ⟨ha, a.2⟩, rfl⟩, fun ⟨_, ⟨h1, _⟩, ha⟩ ↦ by subst ha; exact h1⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico]
  omega

private theorem topPrefixLambda_diff {m : ℕ} (L_I L_II : Fin m → ℕ) (L' : ℕ)
    {k : Fin (m + 1) → ℕ} (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) (lam : Fin (m + 2) → ℂ) (γ : ℂ) :
    let M1 := Fin.last (m + 1)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let Λ : Fin (m + 2) → ℂ :=
      lam - ∑ j : Fin L',
        (Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) γ :
          Fin (m + 2) → ℂ)
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last m) (topRightCoord L_I (L' + 1)) c
    Λ M1 - Λ c =
      lam M1 - lam c +
        γ * ((k (Fin.last m) : ℂ) - ((L' + 1 : ℕ) : ℂ) + (C : ℂ) - 1) := by
  dsimp only
  set col := colorOfLabel L_I L_II (L' + 1) I
  set M1 : Fin (m + 2) := Fin.last (m + 1)
  set c := col (topSiteCoord L_I (Fin.last L'))
  have hc : c ≠ M1 := by
    dsimp only [c]; rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  have hM1 := topPrefixLambda_apply L_I L_II L' col lam γ M1
  have hc_eq := topPrefixLambda_apply L_I L_II L' col lam γ c
  rw [ite_eq_right hc.symm, add_zero,
    colorCount_last_topRightCoord_last (L_top := L' + 1) hI] at hM1
  rw [ite_eq_left rfl] at hc_eq
  have hkle : k (Fin.last m) ≤ L' + 1 := k_last_le hI
  rw [hM1, hc_eq, Nat.cast_sub hkle]
  push_cast
  ring

/-- Theta-space membership $\psi \in \Theta_{k_M}(\chi)$ as a function of $w^{(M)}_{L_M}$ in Case A
(Proposition 3.2(1)). -/
theorem psiEll_mem_thetaSpace {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (fun w : ℂ ↦ psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') w) I lam) ∈
      EllipticGamma.thetaSpace τ (k (Fin.last m))
        (psiEllTopChar τ γ k L_I L_II L' z I lam hτ) := by
  set col := colorOfLabel L_I L_II (L' + 1) I
  set M1 : Fin (m + 2) := Fin.last (m + 1)
  set c := col (topSiteCoord L_I (Fin.last L'))
  have hc : c ≠ M1 := by
    dsimp only [c]; rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
      (not_not.mpr hmem)
  set Λ : Fin (m + 2) → ℂ :=
    lam - ∑ j : Fin L', (Pi.single (col (topSiteCoord L_I j.castSucc)) γ : Fin (m + 2) → ℂ)
  let A : Fin (k (Fin.last m)) → ℂ := fun l ↦
    ∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
      lowerLayersWeight (@ellipticR τ γ (m + 2)) γ m k L_I L_II (fun q ↦ z q.castSucc)
          (z (Fin.last m)) w_I w_II (fun q j ↦ col (leftSiteCoord L_I q j))
          (fun q j ↦ col (rightSiteCoord L_I L_II (L' + 1) q j))
          (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend *
        layerGrid (@ellipticR τ γ (m + 2)) γ (z (Fin.last m)) (Fin.init w_top) lam bend
          (fun _ ↦ M1) (fun a ↦ if a = l then c else M1)
          (Fin.init fun j ↦ col (topSiteCoord L_I j))
  have hinit : ∀ w : ℂ, Fin.init (Function.update w_top (Fin.last L') w) = Fin.init w_top :=
    fun w ↦ funext fun j ↦ by simp [Fin.init_def, (Fin.castSucc_lt_last j).ne]
  have hexp : (fun w : ℂ ↦ psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') w) I lam) =
      ∑ l ∈ (Finset.univ : Finset (Fin (k (Fin.last m)))), fun w : ℂ ↦
        A l * colWeight (@ellipticR τ γ (m + 2)) γ (z (Fin.last m)) w Λ c l := by
    ext w
    rw [Finset.sum_apply, psiEll_def, multiLayerPsi_def,
      multiLayerPsiColor_caseA_sum (isIceVertex_ellipticR τ γ (m + 2)) k L_I L_II L' z w_I
        w_II (Function.update w_top (Fin.last L') w) _ _ _ lam hc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hinit w, Function.update_self, A, Λ, c, M1, col]
  rw [hexp]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  let roots : Fin (k (Fin.last m)) → ℂ := fun a ↦
    if a < l then z (Fin.last m) a
    else if a = l then z (Fin.last m) l + (Λ M1 - (l.1 : ℂ) * γ - Λ c)
    else z (Fin.last m) a - γ
  let coeff : Fin (k (Fin.last m)) → ℂ := fun a ↦
    if a < l then
      -(ellipticTheta τ (Λ M1 - (a.1 : ℂ) * γ - Λ c + γ) /
        ellipticTheta τ (Λ M1 - (a.1 : ℂ) * γ - Λ c))
    else if a = l then
      ellipticTheta τ γ / ellipticTheta τ (Λ M1 - (l.1 : ℂ) * γ - Λ c)
    else (-1 : ℂ)
  have hfac : ∀ (w : ℂ) (a : Fin (k (Fin.last m))),
      (if a < l then
          ellipticR τ γ (z (Fin.last m) a) w
            (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (M1, c)
        else if a = l then
          ellipticR τ γ (z (Fin.last m) l) w
            (Λ - l.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (c, M1)
        else
          ellipticR τ γ (z (Fin.last m) a) w
            (Λ - (a.1 - 1) • (Pi.single M1 γ : Fin (m + 2) → ℂ) -
              (Pi.single c γ : Fin (m + 2) → ℂ)) (M1, M1) (M1, M1)) =
        coeff a * EllipticGamma.jacobiOddSeries τ (w - roots a) := fun w a ↦ by
    have hptM : ∀ n : ℕ, (Λ - n • (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 -
        (Λ - n • (Pi.single M1 γ : Fin (m + 2) → ℂ)) c = Λ M1 - (n : ℂ) * γ - Λ c := fun n ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp [nsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc]
    by_cases hal : a < l
    · rw [ite_eq_left hal, ellipticR_apply_diag_ne _ _ _ _ _ hc.symm, ellipticAlpha_def,
        hptM a.1]
      dsimp only [coeff, roots]
      rw [ite_eq_left hal, ite_eq_left hal, ← ellipticTheta_def,
        show z (Fin.last m) a - w = -(w - z (Fin.last m) a) by ring, ellipticTheta_neg]
      ring
    · rw [ite_eq_right hal]
      by_cases heq : a = l
      · subst heq
        rw [ite_eq_left rfl, ellipticR_apply_swap _ _ _ _ _ hc.symm, ellipticBeta_def, hptM a.1]
        dsimp only [coeff, roots]
        rw [ite_eq_right hal, ite_eq_right hal, ite_eq_left rfl, ite_eq_left rfl,
          ← ellipticTheta_def,
          show z (Fin.last m) a - w + (Λ M1 - (a.1 : ℂ) * γ - Λ c) =
            -(w - (z (Fin.last m) a + (Λ M1 - (a.1 : ℂ) * γ - Λ c))) by ring,
          ellipticTheta_neg]
        ring
      · rw [ite_eq_right heq, ellipticR_apply_diag_same]
        dsimp only [coeff, roots]
        rw [ite_eq_right hal, ite_eq_right hal, ite_eq_right heq, ite_eq_right heq,
          ← ellipticTheta_def,
          show z (Fin.last m) a - w - γ = -(w - (z (Fin.last m) a - γ)) by ring,
          ellipticTheta_neg]
        ring
  have hcw_eq : (fun w : ℂ ↦
        A l * colWeight (@ellipticR τ γ (m + 2)) γ (z (Fin.last m)) w Λ c l) =
      (A l * ∏ a : Fin (k (Fin.last m)), coeff a) •
        fun w : ℂ ↦ ∏ a : Fin (k (Fin.last m)),
          EllipticGamma.jacobiOddSeries τ (w - roots a) := by
    ext w
    rw [colWeight_def]
    have hprod :
        (∏ a : Fin (k (Fin.last m)),
          if a < l then
            ellipticR τ γ (z (Fin.last m) a) w
              (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (M1, c)
          else if a = l then
            ellipticR τ γ (z (Fin.last m) l) w
              (Λ - l.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (c, M1)
          else
            ellipticR τ γ (z (Fin.last m) a) w
              (Λ - (a.1 - 1) • (Pi.single M1 γ : Fin (m + 2) → ℂ) -
                (Pi.single c γ : Fin (m + 2) → ℂ)) (M1, M1) (M1, M1)) =
        ∏ a : Fin (k (Fin.last m)),
          coeff a * EllipticGamma.jacobiOddSeries τ (w - roots a) :=
      Finset.prod_congr rfl fun a _ ↦ hfac w a
    change A l * _ = _
    rw [hprod, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum_roots : ∑ a : Fin (k (Fin.last m)), roots a =
      psiEllTopAlpha τ γ k L_I L_II L' z I lam := by
    have hsplit : ∀ a : Fin (k (Fin.last m)), roots a =
        z (Fin.last m) a + (if a = l then Λ M1 - (l.1 : ℂ) * γ - Λ c else 0) +
          (if l < a then -γ else 0) := fun a ↦ by
      dsimp only [roots]
      by_cases hal : a < l
      · have hne : a ≠ l := hal.ne
        have hngt : ¬ l < a := not_lt_of_gt hal
        simp [hal, hne, hngt]
      · by_cases heq : a = l
        · subst heq; simp
        · have hgt : l < a := lt_of_le_of_ne (le_of_not_gt hal) (Ne.symm heq)
          simp [hal, heq, hgt, sub_eq_add_neg]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin (k (Fin.last m)), if a = l then Λ M1 - (l.1 : ℂ) * γ - Λ c else 0) =
        Λ M1 - (l.1 : ℂ) * γ - Λ c := by
      rw [Finset.sum_eq_single l (fun _ _ h ↦ ite_eq_right h)
        (fun h ↦ absurd (Finset.mem_univ l) h)]
      simp
    have h2 : (∑ a : Fin (k (Fin.last m)), if l < a then -γ else 0) =
        ((k (Fin.last m) : ℂ) - 1 - (l.1 : ℂ)) * (-γ) := by
      rw [← Finset.sum_filter, Finset.sum_const, card_fin_gt l, nsmul_eq_mul]
      have hk1 : 1 ≤ k (Fin.last m) := l.pos
      have hlk : l.1 ≤ k (Fin.last m) - 1 := Nat.le_pred_of_lt l.isLt
      rw [Nat.cast_sub hlk, Nat.cast_sub hk1]
      push_cast; rfl
    have hdiff := topPrefixLambda_diff L_I L_II L' I hI hmem lam γ
    dsimp only at hdiff
    have hsum_eq :
        (∑ x : Fin (k (Fin.last m)), z (Fin.last m) x) + (Λ M1 - (l.1 : ℂ) * γ - Λ c) +
            ((k (Fin.last m) : ℂ) - 1 - (l.1 : ℂ)) * -γ =
          (∑ x : Fin (k (Fin.last m)), z (Fin.last m) x) + (Λ M1 - Λ c) -
            ((k (Fin.last m) : ℂ) - 1) * γ := by ring
    rw [h1, h2, hsum_eq, hdiff, psiEllTopAlpha_def]
    ring
  rw [hcw_eq]
  refine (EllipticGamma.thetaSpace τ (k (Fin.last m))
    (psiEllTopChar τ γ k L_I L_II L' z I lam hτ)).smul_mem _ ?_
  exact EllipticGamma.prod_jacobiOddSeries_sub_mem_thetaSpace hτ roots
    (psiEllTopChar_one τ γ k L_I L_II L' z I lam hτ)
    (by rw [hsum_roots, psiEllTopChar_tau])

private theorem psiEll_eq_zero_of_not_im_pos_of_pos {τ γ : ℂ} (hτ : ¬ 0 < τ.im) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (hk : 1 ≤ k (Fin.last m)) (hL : 1 ≤ L_top)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam = 0 := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [psiEll_def, multiLayerPsi_def, multiLayerPsiColor_def]
  refine Finset.sum_eq_zero fun bend _ ↦ mul_eq_zero_of_right _ ?_
  have hlg : ∀ (z0 : Fin (k' + 1) → ℂ) (w0 : Fin (L' + 1) → ℂ) (lam0 : Fin (m + 2) → ℂ)
      (aIn : Fin (k' + 1) → Fin (m + 2)) (bIn : Fin (L' + 1) → Fin (m + 2))
      (aOut : Fin (k' + 1) → Fin (m + 2)) (tOut : Fin (L' + 1) → Fin (m + 2)),
      layerGrid (@ellipticR τ γ (m + 2)) γ z0 w0 lam0 aIn bIn aOut tOut = 0 := by
    intro z0 w0 lam0 aIn bIn aOut tOut
    rw [layerGrid_succ]
    refine Finset.sum_eq_zero fun mid _ ↦ mul_eq_zero_of_left ?_ _
    rw [singleCol_succ]
    exact Finset.sum_eq_zero fun v _ ↦ by
      rw [ellipticR_eq_zero_of_not_im_pos hτ, Matrix.zero_apply, zero_mul]
  have hcast := layerGrid_cast_left (R := @ellipticR τ γ (m + 2)) (γ := γ) hk'.symm hL'.symm
    (z (Fin.last m)) w_top lam bend (fun _ ↦ Fin.last (m + 1)) (fun _ ↦ Fin.last (m + 1))
    (fun j ↦ colorOfLabel L_I L_II L_top I (topSiteCoord L_I j))
  rw [← hcast]
  exact hlg _ _ _ _ _ _ _

/-- First quasi-periodicity $\psi(w^{(M)}_{L_M} + 1) = (-1)^{k_M} \psi(w^{(M)}_{L_M})$ in Case A
(Proposition 3.2(1), eq. (21)). -/
theorem psiEll_add_one (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) (w : ℂ) :
    psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') (w + 1)) I lam =
      (-1 : ℂ) ^ k (Fin.last m) *
        psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
          (Function.update w_top (Fin.last L') w) I lam := by
  by_cases hτ : 0 < τ.im
  · have hmemθ := psiEll_mem_thetaSpace (γ := γ) hτ k L_I L_II L' z w_I w_II w_top I lam hI hmem
    have h1 := EllipticGamma.add_one_of_mem_thetaSpace hmemθ w
    rwa [psiEllTopChar_one] at h1
  · have hk := k_last_pos_of_mem hI hmem
    rw [psiEll_eq_zero_of_not_im_pos_of_pos hτ k L_I L_II (L' + 1) hk (Nat.succ_pos L'),
      psiEll_eq_zero_of_not_im_pos_of_pos hτ k L_I L_II (L' + 1) hk (Nat.succ_pos L'), mul_zero]

/-- Second quasi-periodicity of $\psi$ in $w^{(M)}_{L_M}$ by $+\tau$ in Case A
(Proposition 3.2(1), eq. (22)). -/
theorem psiEll_add_tau (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) (w : ℂ) :
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') (w + τ)) I lam =
      (-1 : ℂ) ^ k (Fin.last m) *
        cexp (-2 * π * Complex.I * ((k (Fin.last m) : ℂ) * w -
            (∑ i : Fin (k (Fin.last m)), z (Fin.last m) i) + lam c -
            lam (Fin.last (m + 1)) +
            γ * (((L' + 1 : ℕ) : ℂ) -
              (colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
                (Fin.last m) (topRightCoord L_I (L' + 1)) c : ℂ))) -
          π * Complex.I * (k (Fin.last m) : ℂ) * τ) *
        psiEll τ γ k L_I L_II (L' + 1) z w_I w_II
          (Function.update w_top (Fin.last L') w) I lam := by
  dsimp only
  by_cases hτ : 0 < τ.im
  · have hmemθ := psiEll_mem_thetaSpace (γ := γ) hτ k L_I L_II L' z w_I w_II w_top I lam hI hmem
    have hτeq := EllipticGamma.add_tau_of_mem_thetaSpace hmemθ w
    rw [psiEllTopChar_tau, mul_assoc ((-1 : ℂ) ^ k (Fin.last m)), ← Complex.exp_add] at hτeq
    rw [hτeq, psiEllTopAlpha_def]
    congr 3; ring
  · have hk := k_last_pos_of_mem hI hmem
    rw [psiEll_eq_zero_of_not_im_pos_of_pos hτ k L_I L_II (L' + 1) hk (Nat.succ_pos L'),
      psiEll_eq_zero_of_not_im_pos_of_pos hτ k L_I L_II (L' + 1) hk (Nat.succ_pos L'), mul_zero]

end ThetaMembership

/-! ### 4. Case B, Case A, initial condition, and top-zero recursions (Prop 3.2(3)--(5)) -/

section Recursions

/-- Case B rightmost-column freezing for `psiEll` (Proposition 3.2(4)). -/
theorem psiEll_caseB (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    psiEll τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (∏ a : Fin (k (Fin.last m)),
          ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ)) *
        psiEll τ γ k L_I L_II L' z w_I w_II (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam := by
  rw [psiEll_def, multiLayerPsi_caseB (isIceVertex_ellipticR τ γ (m + 2)) k L_I L_II L'
    z w_I w_II w_top I lam hI hnot, psiEll_def]
  congr 1; exact Finset.prod_congr rfl fun a _ ↦ ellipticR_apply_diag_same _ _ _ _ _ _

private theorem prod_ratio_asc (f : ℕ → ℂ) (hf : ∀ n : ℕ, f n ≠ 0) :
    ∀ n : ℕ, (∏ j : Fin n, f (j.1 + 1) / f j.1) = f n / f 0
  | 0 => by simp [div_self (hf 0)]
  | n + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_ratio_asc f hf n]
    have hfn : f n ≠ 0 := hf n
    field_simp

private theorem prod_ratio_desc (f : ℕ → ℂ) (hf : ∀ n : ℕ, f n ≠ 0) :
    ∀ n : ℕ, (∏ a : Fin n, f a.1 / f (a.1 + 1)) = f 0 / f n
  | 0 => by simp [div_self (hf 0)]
  | n + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_ratio_desc f hf n]
    have hfn : f n ≠ 0 := hf n
    field_simp

private theorem elliptic_caseA_prefactor {τ γ : ℂ} (hτ : 0 < τ.im) {m k' L' : ℕ}
    (k : Fin (m + 1) → ℕ) (hk : k (Fin.last m) = k' + 1) (L_I L_II : Fin m → ℕ)
    (zM : Fin (k' + 1) → ℂ) (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ)
    {lam : Fin (m + 2) → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m))
    (hw : w_top (Fin.last L') = zM (Fin.last k') - γ) :
    let M1 := Fin.last (m + 1)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let Λ : Fin (m + 2) → ℂ :=
      lam - ∑ j : Fin L',
        (Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) γ :
          Fin (m + 2) → ℂ)
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last m) (topRightCoord L_I (L' + 1)) c
    (∏ j : Fin L',
        ellipticR τ γ (zM (Fin.last k')) (w_top j.castSucc)
          (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • (Pi.single M1 γ : Fin (m + 2) → ℂ))
          (c, M1) (c, M1)) *
      (∏ a : Fin k',
        ellipticR τ γ (zM a.castSucc) (w_top (Fin.last L'))
          (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (M1, c)) *
      ellipticR τ γ (zM (Fin.last k')) (w_top (Fin.last L'))
        (Λ - k' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (c, M1) =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam M1 - lam c +
            γ * (((k (Fin.last m) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) := by
  dsimp only
  set M1 : Fin (m + 2) := Fin.last (m + 1)
  set c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
  set Λ : Fin (m + 2) → ℂ :=
    lam - ∑ j : Fin L',
      (Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) γ :
        Fin (m + 2) → ℂ)
  set C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
    (Fin.last m) (topRightCoord L_I (L' + 1)) c
  have hc : c ≠ M1 := by
    dsimp only [c]; rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
      (not_not.mpr hmem)
  set δ : ℂ := Λ M1 - Λ c
  have hδ : δ = lam M1 - lam c + γ * (((k' : ℤ) - (L' : ℤ) + (C : ℤ) - 1 : ℤ) : ℂ) := by
    dsimp only [δ]
    rw [topPrefixLambda_diff L_I L_II L' I hI hmem lam γ, hk]
    push_cast; ring
  let f₁ : ℕ → ℂ := fun n ↦
    ellipticTheta τ (δ + (((L' : ℤ) - (k' : ℤ) - (n : ℤ) : ℤ) : ℂ) * γ)
  let f₂ : ℕ → ℂ := fun n ↦ ellipticTheta τ (δ + ((1 - (n : ℤ) : ℤ) : ℂ) * γ)
  have hf₁_ne : ∀ n : ℕ, f₁ n ≠ 0 := fun n ↦ by
    dsimp only [f₁]
    have harg : δ + (((L' : ℤ) - (k' : ℤ) - (n : ℤ) : ℤ) : ℂ) * γ =
        lam M1 - lam c + (((C : ℤ) - 1 - (n : ℤ) : ℤ) : ℂ) * γ := by
      rw [hδ]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      ring
    rw [harg]
    exact hlam.theta_sub_add_int_mul_ne_zero hτ hc.symm _
  have hf₂_ne : ∀ n : ℕ, f₂ n ≠ 0 := fun n ↦ by
    dsimp only [f₂]
    have harg : δ + ((1 - (n : ℤ) : ℤ) : ℂ) * γ =
        lam M1 - lam c + (((k' : ℤ) - (L' : ℤ) + (C : ℤ) - (n : ℤ) : ℤ) : ℂ) * γ := by
      rw [hδ]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      ring
    rw [harg]
    exact hlam.theta_sub_add_int_mul_ne_zero hτ hc.symm _
  have hP1 : (∏ j : Fin L',
      ellipticR τ γ (zM (Fin.last k')) (w_top j.castSucc)
        (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • (Pi.single M1 γ : Fin (m + 2) → ℂ))
        (c, M1) (c, M1)) =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (f₁ L' / f₁ 0) := by
    have hterm : ∀ j : Fin L',
        ellipticR τ γ (zM (Fin.last k')) (w_top j.castSucc)
          (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • (Pi.single M1 γ : Fin (m + 2) → ℂ))
          (c, M1) (c, M1) =
          ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc) * (f₁ (j.1 + 1) / f₁ j.1) := by
      intro j
      rw [ellipticR_apply_diag_ne _ _ _ _ _ hc, ellipticAlpha_def]
      have harg : (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) •
            (Pi.single M1 γ : Fin (m + 2) → ℂ)) c -
          (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) •
            (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 =
          -(δ + (((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * γ) := by
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [zsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc, mul_zero, add_zero]
        dsimp only [δ]; push_cast; ring
      have harg1 : -(δ + (((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * γ) + γ =
          -(δ + (((L' : ℤ) - (k' : ℤ) - ((j.1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) * γ) := by
        push_cast; ring
      rw [harg, harg1, ellipticTheta_neg, ellipticTheta_neg]
      dsimp only [f₁]
      rw [mul_neg, neg_div_neg_eq, mul_div_assoc]
    simp_rw [hterm, Finset.prod_mul_distrib, prod_ratio_asc f₁ hf₁_ne L']
  have hP2 : (∏ a : Fin k',
      ellipticR τ γ (zM a.castSucc) (w_top (Fin.last L'))
        (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (M1, c)) =
      (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (f₂ 0 / f₂ k') := by
    have hterm : ∀ a : Fin k',
        ellipticR τ γ (zM a.castSucc) (w_top (Fin.last L'))
          (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (M1, c) =
          ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ) *
            (f₂ a.1 / f₂ (a.1 + 1)) := by
      intro a
      rw [ellipticR_apply_diag_ne _ _ _ _ _ hc.symm, ellipticAlpha_def, hw]
      have harg : (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 -
          (Λ - a.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) c =
          δ + ((1 - ((a.1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) * γ := by
        simp only [Pi.sub_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc, mul_zero, sub_zero]
        dsimp only [δ]; push_cast; ring
      have harg1 : δ + ((1 - ((a.1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) * γ + γ =
          δ + ((1 - (a.1 : ℤ) : ℤ) : ℂ) * γ := by
        push_cast; ring
      rw [harg, show zM a.castSucc - (zM (Fin.last k') - γ) =
          zM a.castSucc - zM (Fin.last k') + γ by ring, harg1]
      dsimp only [f₂]; rw [mul_div_assoc]
    simp_rw [hterm, Finset.prod_mul_distrib, prod_ratio_desc f₂ hf₂_ne k']
  have hP3 : ellipticR τ γ (zM (Fin.last k')) (w_top (Fin.last L'))
        (Λ - k' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (c, M1) =
      -(f₂ k' * ellipticTheta τ γ / f₁ L') := by
    rw [ellipticR_apply_swap _ _ _ _ _ hc.symm, ellipticBeta_def, hw]
    have harg : (Λ - k' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 -
        (Λ - k' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) c =
        δ + (((L' : ℤ) - (k' : ℤ) - (L' : ℤ) : ℤ) : ℂ) * γ := by
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc, mul_zero, sub_zero]
      dsimp only [δ]; push_cast; ring
    have harg1 : zM (Fin.last k') - (zM (Fin.last k') - γ) +
        (δ + (((L' : ℤ) - (k' : ℤ) - (L' : ℤ) : ℤ) : ℂ) * γ) =
        δ + ((1 - (k' : ℤ) : ℤ) : ℂ) * γ := by
      push_cast; ring
    rw [harg, harg1]
  have hf10 : f₁ 0 = -ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ)) := by
    dsimp only [f₁]
    have harg0 : δ + (((L' : ℤ) - (k' : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℂ) * γ =
        -(lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ)) := by
      rw [hδ]; push_cast; ring
    rw [harg0, ellipticTheta_neg]
  have hf20 : f₂ 0 = ellipticTheta τ (lam M1 - lam c +
      γ * (((k (Fin.last m) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) := by
    dsimp only [f₂]
    have harg0 : δ + ((1 - ((0 : ℕ) : ℤ) : ℤ) : ℂ) * γ =
        lam M1 - lam c +
          γ * (((k (Fin.last m) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ) := by
      rw [hδ, hk]; push_cast; ring
    rw [harg0]
  have hf1L_ne : f₁ L' ≠ 0 := hf₁_ne L'
  have hf2k_ne : f₂ k' ≠ 0 := hf₂_ne k'
  have hf10_ne : ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ)) ≠ 0 := by
    have h := hf₁_ne 0
    rwa [hf10, neg_ne_zero] at h
  rw [hP1, hP2, hP3, hf10, hf20]
  field_simp [hf1L_ne, hf2k_ne, hf10_ne]

/-- Case A hook-freezing recursion for `psiEll` with `m = m' + 1` layers (Proposition 3.2(3)). -/
theorem psiEll_caseA_succ {τ γ : ℂ} (hτ : 0 < τ.im) {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hw : w_top (Fin.last L') = z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) - γ)
    (zNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → ℂ)
    (hzNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → zNew (Fin.last (m' + 1)) a = z (Fin.last (m' + 1)) b)
    (hzNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → zNew q.castSucc a = z q.castSucc b)
    (w_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → ℂ)
    (hwII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      w_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ ℂ)
        (z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (w_II (Fin.last m')) idx')
    (hwII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
      (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
      w_IINew q.castSucc idx = w_II q.castSucc idx') :
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let zM : Fin (k' + 1) → ℂ := z (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last (m' + 1)) (topRightCoord L_I (L' + 1)) c
    psiEll τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam M1 - lam c +
            γ * (((k (Fin.last (m' + 1)) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        psiEll τ γ (caseAK k) L_I (caseAL_II L_II) L' zNew w_I w_IINew (Fin.init w_top)
          (caseALabel L_I (L' + 1) I) lam := by
  dsimp only
  have hvan : ∀ Λ' : Fin (m' + 3) → ℂ,
      ellipticR τ γ (z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
        (w_top (Fin.last L')) Λ' (Fin.last (m' + 2), Fin.last (m' + 2))
        (Fin.last (m' + 2), Fin.last (m' + 2)) = 0 := fun Λ' ↦ by
    rw [ellipticR_apply_diag_same, hw]; simp
  rw [psiEll_def, multiLayerPsi_caseA_succ (isIceVertex_ellipticR τ γ (m' + 3)) k k' hk L_I
    L_II L' z w_I w_II w_top I lam hI hmem hvan zNew hzNew_last hzNew_cast w_IINew hwII_last
    hwII_cast, psiEll_def]
  congr 1
  exact elliptic_caseA_prefactor hτ k hk L_I L_II (z (Fin.last (m' + 1)) ∘ Fin.cast hk.symm)
    w_top I hlam hI hmem hw

/-- Case A hook-freezing recursion for `psiEll` with `m = 0` (`1` layer, $\mathfrak{gl}_2$,
Proposition 3.2(3)). -/
theorem psiEll_caseA_zero {τ γ : ℂ} (hτ : 0 < τ.im) (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1)
    (L' : ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (I : Fin 1 → Finset ℕ) {lam : Fin 2 → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hw : w_top (Fin.last L') = z 0 (Fin.cast hk.symm (Fin.last k')) - γ)
    (zNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → ℂ)
    (hzNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → zNew 0 a = z 0 b) :
    let zM : Fin (k' + 1) → ℂ := z 0 ∘ Fin.cast hk.symm
    let C := colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
      (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I) 0 (L' + 1) 0
    psiEll τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam 1 - lam 0 +
            γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        psiEll τ γ (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init w_top)
          (caseALabelZero (L' + 1) I) lam := by
  dsimp only
  have hmem' : topRightCoord (fun q ↦ Fin.elim0 q) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hc : colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
      (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L')) = 0 := by
    have hne : colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
        (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L')) ≠ Fin.last 1 := by
      rw [topSiteCoord_last_eq_topRightCoord]
      exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
        (not_not.mpr hmem')
    exact Fin.ext (by
      have h2 := (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
          (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L'))).2
      have h1 : (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
          (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L'))).1 ≠ 1 :=
        fun hv ↦ hne (Fin.ext hv)
      simp only [Fin.val_zero]; omega)
  have hvan : ∀ Λ' : Fin 2 → ℂ,
      ellipticR τ γ (z 0 (Fin.cast hk.symm (Fin.last k'))) (w_top (Fin.last L')) Λ'
        (1, 1) (1, 1) = 0 := fun Λ' ↦ by
    rw [ellipticR_apply_diag_same, hw]; simp
  rw [psiEll_def, multiLayerPsi_caseA_zero (isIceVertex_ellipticR τ γ 2) k k' hk L' z w_top I lam
    hI hmem hvan zNew hzNew, psiEll_def]
  have hpre := elliptic_caseA_prefactor hτ k hk (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q)
    (z 0 ∘ Fin.cast hk.symm) w_top I hlam hI hmem' hw
  dsimp only at hpre
  have htopR : topRightCoord (fun q : Fin 0 ↦ Fin.elim0 q) (L' + 1) = L' + 1 := by
    simp [topRightCoord_def]
  have hC_eq : colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
      (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
      (Fin.last 0) (L' + 1) 0 =
      colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
        (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I) 0 (L' + 1) 0 :=
    rfl
  have hk0 : k (Fin.last 0) = k 0 := rfl
  rw [show (Fin.last 1 : Fin 2) = 1 from rfl, htopR, hc, hC_eq, hk0] at hpre
  rw [hc, hpre]

private theorem elliptic_initCond_prefactor {τ γ : ℂ} (hτ : 0 < τ.im) {m L' : ℕ}
    (z1 wL : ℂ) (w_top : Fin L' → ℂ) {lam : Fin (m + 2) → ℂ} (hlam : IsGenericDynParam τ γ lam)
    {c : Fin (m + 2)} (hc : c ≠ Fin.last (m + 1)) :
    (∏ j : Fin L',
        ellipticR τ γ z1 (w_top j)
          (lam - j.1 • (Pi.single (Fin.last (m + 1)) γ : Fin (m + 2) → ℂ))
          (c, Fin.last (m + 1)) (c, Fin.last (m + 1))) *
      ellipticR τ γ z1 wL (lam - L' • (Pi.single (Fin.last (m + 1)) γ : Fin (m + 2) → ℂ))
        (Fin.last (m + 1), c) (c, Fin.last (m + 1)) =
      (ellipticTheta τ γ *
          ellipticTheta τ (z1 - wL + lam (Fin.last (m + 1)) - lam c - γ * (L' : ℂ)) /
          ellipticTheta τ (lam c - lam (Fin.last (m + 1)))) *
        ∏ j : Fin L', ellipticTheta τ (z1 - w_top j) := by
  set M1 : Fin (m + 2) := Fin.last (m + 1)
  let g : ℕ → ℂ := fun n ↦ ellipticTheta τ (lam c - lam M1 + (n : ℂ) * γ)
  have hg_ne : ∀ n : ℕ, g n ≠ 0 := fun n ↦ hlam.theta_sub_add_int_mul_ne_zero hτ hc n
  have hP1 : (∏ j : Fin L',
      ellipticR τ γ z1 (w_top j) (lam - j.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ))
        (c, M1) (c, M1)) =
      (∏ j : Fin L', ellipticTheta τ (z1 - w_top j)) * (g L' / g 0) := by
    have hterm : ∀ j : Fin L',
        ellipticR τ γ z1 (w_top j) (lam - j.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ))
          (c, M1) (c, M1) = ellipticTheta τ (z1 - w_top j) * (g (j.1 + 1) / g j.1) := fun j ↦ by
      rw [ellipticR_apply_diag_ne _ _ _ _ _ hc, ellipticAlpha_def]
      have harg : (lam - j.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) c -
          (lam - j.1 • (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 = lam c - lam M1 + (j.1 : ℂ) * γ := by
        simp only [Pi.sub_apply, Pi.smul_apply]
        simp [nsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc]
        ring
      rw [harg, show lam c - lam M1 + (j.1 : ℂ) * γ + γ =
          lam c - lam M1 + ((j.1 + 1 : ℕ) : ℂ) * γ by push_cast; ring]
      dsimp only [g]; rw [mul_div_assoc]
    simp_rw [hterm, Finset.prod_mul_distrib, prod_ratio_asc g hg_ne L']
  have hP2 : ellipticR τ γ z1 wL (lam - L' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) (M1, c) (c, M1) =
      ellipticTheta τ (z1 - wL + lam M1 - lam c - γ * (L' : ℂ)) * ellipticTheta τ γ / g L' := by
    rw [ellipticR_apply_swap _ _ _ _ _ hc.symm, ellipticBeta_def]
    have harg : (lam - L' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) M1 -
        (lam - L' • (Pi.single M1 γ : Fin (m + 2) → ℂ)) c =
        -(lam c - lam M1 + (L' : ℂ) * γ) := by
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp [nsmul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hc]
      ring
    rw [harg, ellipticTheta_neg,
      show z1 - wL + -(lam c - lam M1 + (L' : ℂ) * γ) =
        z1 - wL + lam M1 - lam c - γ * (L' : ℂ) by ring]
    dsimp only [g]; rw [div_neg, neg_neg]
  have hg0_eq : g 0 = ellipticTheta τ (lam c - lam M1) := by simp [g]
  have hg0_ne : g 0 ≠ 0 := hg_ne 0
  have hgL_ne : g L' ≠ 0 := hg_ne L'
  rw [hP1, hP2, ← hg0_eq]
  field_simp [hg0_ne, hgL_ne]

/-- Initial-condition reduction for `psiEll` with `m = m' + 1` layers and
`k (Fin.last (m' + 1)) = 1` (Proposition 3.2(5)). -/
theorem psiEll_initCond {τ γ : ℂ} (hτ : 0 < τ.im) {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) = 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let lamNext : Fin (m' + 2) → ℂ :=
      Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
        (Fin.last m').castSucc)
    psiEll τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (ellipticTheta τ γ *
          ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top (Fin.last L') +
            lam M1 - lam c - γ * (L' : ℂ)) /
          ellipticTheta τ (lam c - lam M1)) *
        (∏ j : Fin L', ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top j.castSucc)) *
        psiEll τ γ (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (w_I (Fin.last m')) (fun _ : Fin 1 ↦ z (Fin.last (m' + 1)) a0)
            (w_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) lamNext := by
  dsimp only
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
      (not_not.mpr hmem)
  rw [psiEll_def, multiLayerPsi_initCond (isIceVertex_ellipticR τ γ (m' + 3)) k hk L_I L_II L'
    z w_I w_II w_top I lam hI hmem, restrictR_ellipticR, ← psiEll_def]
  have hlamN : (fun j : Fin (m' + 2) ↦
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
        (Fin.last m').castSucc j.castSucc) =
      Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
        (Fin.last m').castSucc) := rfl
  rw [hlamN]
  congr 1
  exact elliptic_initCond_prefactor hτ (z (Fin.last (m' + 1)) (Fin.cast hk.symm 0))
    (w_top (Fin.last L')) (fun j ↦ w_top j.castSucc) hlam hc

/-- Initial-condition evaluation for `psiEll` with `m = 0` (`1` layer, $\mathfrak{gl}_2$) and
`k 0 = 1` (Proposition 3.2(5)). -/
theorem psiEll_zero_initCond {τ γ : ℂ} (hτ : 0 < τ.im) (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (z : (p : Fin 1) → Fin (k p) → ℂ) (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ)
    {lam : Fin 2 → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    psiEll τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
      (ellipticTheta τ γ *
          ellipticTheta τ (z 0 a0 - w_top (Fin.last L') + lam 1 - lam 0 - γ * (L' : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1)) *
        ∏ j : Fin L', ellipticTheta τ (z 0 a0 - w_top j.castSucc) := by
  dsimp only
  rw [psiEll_def, multiLayerPsi_zero_initCond (isIceVertex_ellipticR τ γ 2) k hk L' z w_top I lam
    hI hmem]
  exact elliptic_initCond_prefactor hτ (z 0 (Fin.cast hk.symm 0)) (w_top (Fin.last L'))
    (fun j ↦ w_top j.castSucc) hlam (Fin.zero_lt_one).ne

/-- Empty-top-layer reduction for `psiEll` with `m = m' + 1` layers and `L_top = 0`. -/
theorem psiEll_topZero (τ γ : ℂ) {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin 0 → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    let lamNext : Fin (m' + 2) → ℂ :=
      Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam (Fin.last m').castSucc)
    psiEll τ γ k L_I L_II 0 z w_I w_II w_top I lam =
      psiEll τ γ (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (w_I (Fin.last m')) Fin.elim0 (w_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) lamNext := by
  dsimp only
  rw [psiEll_def, multiLayerPsi_topZero (isIceVertex_ellipticR τ γ (m' + 3)) k L_I L_II z w_I
    w_II w_top I lam hI, restrictR_ellipticR, ← psiEll_def]
  rfl

/-- Empty-top-layer evaluation for `psiEll` with `m = 0` (`1` layer, $\mathfrak{gl}_2$) and
`L_top = 0`. -/
theorem psiEll_zero_topZero (τ γ : ℂ) (k : Fin 1 → ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ)
    (w_top : Fin 0 → ℂ) (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I) :
    psiEll τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 z
      (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam = 1 := by
  rw [psiEll_def, multiLayerPsi_zero_topZero k z w_top I lam hI]

end Recursions

end Papers.arxiv_2412_13561
