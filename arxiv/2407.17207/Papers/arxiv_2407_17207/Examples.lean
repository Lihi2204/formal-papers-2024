module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Goswami, Gagan Anekonda Veereshi,
   Peter Schmelcher, Rick Mukherjee, "Solving The Travelling Salesman Problem Using A Single
   Qubit", arXiv:2407.17207v1, https://arxiv.org/abs/2407.17207, DOI:
   https://doi.org/10.1088/2058-9565/ae1e9a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17207.SuperpositionAndGram
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix Cost Matrices, Exact Optimal Tours, and Non-Vacuity Witnesses

Formalizes the concrete 4-, 5-, and 8-city TSP instances in the Appendix of *Solving The
Travelling Salesman Problem Using A Single Qubit* (`arXiv:2407.17207v1`, `main.tex:451–496`,
Eqs. `cm4`, `cm1`, `cm2`, `cm8`) and provides unconditional non-degenerate joint-hypothesis
non-vacuity witnesses for the headline theorems.

## Main results

* `isSymmetricCost_costMatrix4S`, `isSymmetricCost_costMatrix5S`, `isAsymmetricCost_costMatrix5A`,
  `isSymmetricCost_costMatrix8S`: symmetry/asymmetry of all four Appendix cost matrices.
* `tspOptCost_costMatrix4S`, `optTour4S_attains`: exact optimal cost `1.83` (`183 / 100`) for
  `B^{4S}`, attained by `1 → 2 → 3 → 4 → 1` and its reversal `1 → 4 → 3 → 2 → 1` (`main.tex:111`).
* `tspOptCost_costMatrix5S`, `optTour5S_attains`: exact optimal cost `1.68` (`168 / 100`) for
  `B^{5S}`, attained by `1 → 3 → 2 → 5 → 4 → 1` and its reversal `1 → 4 → 5 → 2 → 3 → 1`.
* `tspOptCost_costMatrix5A`, `optTour5A_attains`: exact optimal cost `1.22` (`122 / 100`) for
  `B^{5A}`, attained by `1 → 4 → 3 → 5 → 2 → 1`.
* `tspOptCost_costMatrix8S`, `optTour8S_attains`: exact optimal cost `2.37` (`237 / 100`) for
  `B^{8S}`, verified via an assignment-dual residual branch-and-bound certificate (`169` nodes),
  attained by `1 → 5 → 6 → 3 → 8 → 2 → 4 → 7 → 1` and its reversal.
* `fig5a_caption_tour_suboptimal`: formal verification that the tour printed in the caption of
  Fig. 5a (`main.tex:389`) has cost `3.56 > 2.37` on `B^{8S}`.
* `nonvacuity_brachistochrone_and_bloch`, `nonvacuity_gram_nondeterminism_4city`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

open Cslib.Algorithms.Lean.TSP Matrix

namespace Papers.arxiv_2407_17207

/-! ### Exact Scaling Bridge Between `ℕ`-Valued and `ℝ`-Valued `heldKarp` -/

private theorem walkCost_nat_div {α : Type*} (d : α → α → ℕ) (c : ℝ) (a b : α) :
    ∀ L : List α,
      walkCost (fun i j => (d i j : ℝ) / c) a L b = ((walkCost d a L b : ℕ) : ℝ) / c
  | [] => rfl
  | x :: xs => by
    simp only [walkCost, walkCost_nat_div d c x b xs, Nat.cast_add]
    ring

/-- Exact scaling bridge: `heldKarp` on `(d i j : ℝ) / c` (`c > 0`) equals
`(heldKarp d : ℝ) / c`. -/
theorem heldKarp_nat_div {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) {c : ℝ} (hc : 0 < c) :
    heldKarp (fun i j => (d i j : ℝ) / c) = ((heldKarp d : ℕ) : ℝ) / c := by
  have hR := isLeast_heldKarp_permutations (fun i j => (d i j : ℝ) / c)
  have hN := isLeast_heldKarp_permutations d
  refine hR.unique ⟨?_, ?_⟩
  · rcases hN.1 with ⟨L, hL, hval⟩
    exact ⟨L, hL, by rw [walkCost_nat_div, hval]⟩
  · rintro y ⟨L, hL, rfl⟩
    rw [walkCost_nat_div]
    have hle : heldKarp d ≤ walkCost d 0 (L.map Fin.succ) 0 := hN.2 ⟨L, hL, rfl⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hle) hc.le

private theorem tourCost_nat_div {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (c : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    tourCost (fun i j => (d i j : ℝ) / c) σ =
      ((walkCost d 0 ((tourPermList σ).map Fin.succ) 0 : ℕ) : ℝ) / c := by
  rw [tourCost_eq_walkCost, walkCost_nat_div]

/-! ### Symmetry, Asymmetry, and Off-Diagonal Bounds for Appendix Matrices -/

/-- `B^{4S}` (`main.tex:456`, Eq. `cm4`) is symmetric. -/
theorem isSymmetricCost_costMatrix4S : IsSymmetricCost costMatrix4S := by
  rw [isSymmetricCost_iff]
  intro i j
  simp only [costMatrix4S_apply]
  congr 1
  exact_mod_cast (by decide : ∀ a b : Fin 4, costMatrix4SNat a b = costMatrix4SNat b a) i j

/-- `B^{5S}` (`main.tex:466`, Eq. `cm1`) is symmetric. -/
theorem isSymmetricCost_costMatrix5S : IsSymmetricCost costMatrix5S := by
  rw [isSymmetricCost_iff]
  intro i j
  simp only [costMatrix5S_apply]
  congr 1
  exact_mod_cast (by decide : ∀ a b : Fin 5, costMatrix5SNat a b = costMatrix5SNat b a) i j

/-- `B^{5A}` (`main.tex:475`, Eq. `cm2`) is asymmetric (`B^{5A}_{01} = 0.58 ≠ 0.44`). -/
theorem isAsymmetricCost_costMatrix5A : IsAsymmetricCost costMatrix5A := by
  rw [isAsymmetricCost_iff]
  refine ⟨0, 1, ?_⟩
  simp only [costMatrix5A_apply]
  have h01 : costMatrix5ANat 0 1 = 58 := by decide
  have h10 : costMatrix5ANat 1 0 = 44 := by decide
  rw [h01, h10]
  norm_num

/-- `B^{8S}` (`main.tex:486`, Eq. `cm8`) is symmetric. -/
theorem isSymmetricCost_costMatrix8S : IsSymmetricCost costMatrix8S := by
  rw [isSymmetricCost_iff]
  intro i j
  simp only [costMatrix8S_apply]
  congr 1
  exact_mod_cast (by decide : ∀ a b : Fin 8, costMatrix8SNat a b = costMatrix8SNat b a) i j

/-- Off-diagonal entries of `B^{4S}` lie in `[0.30, π/2]`. -/
theorem costMatrix4S_bounds :
    ∀ i j : Fin 4, i ≠ j → 30 / 100 ≤ costMatrix4S i j ∧ costMatrix4S i j ≤ Real.pi / 2 := by
  intro i j hij
  have hnat : 30 ≤ costMatrix4SNat i j ∧ costMatrix4SNat i j ≤ 150 := by
    revert i j hij; decide
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [costMatrix4S_apply]
  constructor
  · have : (30 : ℝ) ≤ (costMatrix4SNat i j : ℝ) := by exact_mod_cast hnat.1
    linarith
  · have : (costMatrix4SNat i j : ℝ) ≤ 150 := by exact_mod_cast hnat.2
    linarith

/-- Off-diagonal entries of `B^{5S}` lie in `[0.13, π/2]`. -/
theorem costMatrix5S_bounds :
    ∀ i j : Fin 5, i ≠ j → 13 / 100 ≤ costMatrix5S i j ∧ costMatrix5S i j ≤ Real.pi / 2 := by
  intro i j hij
  have hnat : 13 ≤ costMatrix5SNat i j ∧ costMatrix5SNat i j ≤ 150 := by
    revert i j hij; decide
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [costMatrix5S_apply]
  constructor
  · have : (13 : ℝ) ≤ (costMatrix5SNat i j : ℝ) := by exact_mod_cast hnat.1
    linarith
  · have : (costMatrix5SNat i j : ℝ) ≤ 150 := by exact_mod_cast hnat.2
    linarith

/-- Off-diagonal entries of `B^{5A}` lie in `[0.02, π/2]`. -/
theorem costMatrix5A_bounds :
    ∀ i j : Fin 5, i ≠ j → 2 / 100 ≤ costMatrix5A i j ∧ costMatrix5A i j ≤ Real.pi / 2 := by
  intro i j hij
  have hnat : 2 ≤ costMatrix5ANat i j ∧ costMatrix5ANat i j ≤ 150 := by
    revert i j hij; decide
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [costMatrix5A_apply]
  constructor
  · have : (2 : ℝ) ≤ (costMatrix5ANat i j : ℝ) := by exact_mod_cast hnat.1
    linarith
  · have : (costMatrix5ANat i j : ℝ) ≤ 150 := by exact_mod_cast hnat.2
    linarith

/-- Off-diagonal entries of `B^{8S}` lie in `[0.15, π/2]`. -/
theorem costMatrix8S_bounds :
    ∀ i j : Fin 8, i ≠ j → 15 / 100 ≤ costMatrix8S i j ∧ costMatrix8S i j ≤ Real.pi / 2 := by
  intro i j hij
  have hnat : 15 ≤ costMatrix8SNat i j ∧ costMatrix8SNat i j ≤ 150 := by
    revert i j hij; decide
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [costMatrix8S_apply]
  constructor
  · have : (15 : ℝ) ≤ (costMatrix8SNat i j : ℝ) := by exact_mod_cast hnat.1
    linarith
  · have : (costMatrix8SNat i j : ℝ) ≤ 150 := by exact_mod_cast hnat.2
    linarith

/-! ### Exact Optimal Tours for `B^{4S}`, `B^{5S}`, and `B^{5A}` -/

/-- Exact optimal TSP cost of `B^{4S}` (`main.tex:456`): `D = 1.83` (`183 / 100`). -/
theorem tspOptCost_costMatrix4S : tspOptCost costMatrix4S = 183 / 100 := by
  rw [tspOptCost_eq_heldKarp]
  have hfun : costMatrix4S = fun i j => (costMatrix4SNat i j : ℝ) / 100 :=
    funext fun i => funext fun j => costMatrix4S_apply i j
  rw [hfun, heldKarp_nat_div costMatrix4SNat (by norm_num : (0 : ℝ) < 100)]
  have hval : heldKarp costMatrix4SNat = 183 := by decide
  rw [hval]
  norm_num

/-- The tour `1 → 2 → 3 → 4 → 1` (`Equiv.refl (Fin 3)`) and its reversal `1 → 4 → 3 → 2 → 1`
attain the exact minimum cost `1.83` of `B^{4S}` (`main.tex:111, 316`). -/
theorem optTour4S_attains :
    tourCost costMatrix4S (Equiv.refl (Fin 3)) = 183 / 100 ∧
      tourCost costMatrix4S (revTour (Equiv.refl (Fin 3))) = 183 / 100 := by
  have h1 : tourCost costMatrix4S (Equiv.refl (Fin 3)) = 183 / 100 := by
    have hfun : costMatrix4S = fun i j => (costMatrix4SNat i j : ℝ) / 100 :=
      funext fun i => funext fun j => costMatrix4S_apply i j
    rw [hfun, tourCost_nat_div]
    have hval : walkCost costMatrix4SNat 0
        ((tourPermList (Equiv.refl (Fin 3))).map Fin.succ) 0 = 183 := by
      rw [tourPermList_eq]
      decide
    rw [hval]
    norm_num
  exact ⟨h1, by rw [tourCost_revTour isSymmetricCost_costMatrix4S, h1]⟩

/-- Exact optimal TSP cost of `B^{5S}` (`main.tex:466`): `D = 1.68` (`168 / 100`). -/
theorem tspOptCost_costMatrix5S : tspOptCost costMatrix5S = 168 / 100 := by
  rw [tspOptCost_eq_heldKarp]
  have hfun : costMatrix5S = fun i j => (costMatrix5SNat i j : ℝ) / 100 :=
    funext fun i => funext fun j => costMatrix5S_apply i j
  rw [hfun, heldKarp_nat_div costMatrix5SNat (by norm_num : (0 : ℝ) < 100)]
  have hval : heldKarp costMatrix5SNat = 168 := by decide
  rw [hval]
  norm_num

/-- Optimal tour permutation `1 → 3 → 2 → 5 → 4 → 1` for `B^{5S}`
(non-initial cities `[1, 0, 3, 2]`). -/
def optPerm5S : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The tour `1 → 3 → 2 → 5 → 4 → 1` and its reversal `1 → 4 → 5 → 2 → 3 → 1` attain the exact
optimal cost `1.68` of `B^{5S}` (matching the optimal route ordering in Fig. 3a). -/
theorem optTour5S_attains :
    tourCost costMatrix5S optPerm5S = 168 / 100 ∧
      tourCost costMatrix5S (revTour optPerm5S) = 168 / 100 := by
  have h1 : tourCost costMatrix5S optPerm5S = 168 / 100 := by
    have hfun : costMatrix5S = fun i j => (costMatrix5SNat i j : ℝ) / 100 :=
      funext fun i => funext fun j => costMatrix5S_apply i j
    rw [hfun, tourCost_nat_div]
    have hval : walkCost costMatrix5SNat 0 ((tourPermList optPerm5S).map Fin.succ) 0 = 168 := by
      rw [tourPermList_eq]
      decide
    rw [hval]
    norm_num
  exact ⟨h1, by rw [tourCost_revTour isSymmetricCost_costMatrix5S, h1]⟩

/-- Exact optimal TSP cost of `B^{5A}` (`main.tex:475`): `D = 1.22` (`122 / 100`). -/
theorem tspOptCost_costMatrix5A : tspOptCost costMatrix5A = 122 / 100 := by
  rw [tspOptCost_eq_heldKarp]
  have hfun : costMatrix5A = fun i j => (costMatrix5ANat i j : ℝ) / 100 :=
    funext fun i => funext fun j => costMatrix5A_apply i j
  rw [hfun, heldKarp_nat_div costMatrix5ANat (by norm_num : (0 : ℝ) < 100)]
  have hval : heldKarp costMatrix5ANat = 122 := by decide
  rw [hval]
  norm_num

/-- Optimal tour permutation `1 → 4 → 3 → 5 → 2 → 1` for `B^{5A}`
(non-initial cities `[2, 1, 3, 0]`). -/
def optPerm5A : Equiv.Perm (Fin 4) where
  toFun := ![2, 1, 3, 0]
  invFun := ![3, 1, 0, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The tour `1 → 4 → 3 → 5 → 2 → 1` attains the exact optimal cost `1.22` of `B^{5A}` (matching
the optimal route ordering in Fig. 3b). -/
theorem optTour5A_attains : tourCost costMatrix5A optPerm5A = 122 / 100 := by
  have hfun : costMatrix5A = fun i j => (costMatrix5ANat i j : ℝ) / 100 :=
    funext fun i => funext fun j => costMatrix5A_apply i j
  rw [hfun, tourCost_nat_div]
  have hval : walkCost costMatrix5ANat 0 ((tourPermList optPerm5A).map Fin.succ) 0 = 122 := by
    rw [tourPermList_eq]
    decide
  rw [hval]
  norm_num

/-! ### Certified Exact Optimality for `B^{8S}` and Fig. 5a Caption Note -/

private def u8S : Fin 8 → ℕ := ![36, 20, 15, 27, 20, 15, 26, 20]
private def v8S : Fin 8 → ℕ := ![14, 0, 0, 12, 0, 0, 4, 0]
private def R8S (i j : Fin 8) : ℕ := costMatrix8SNat i j - u8S i - v8S j

private theorem r8s_add_uv (i j : Fin 8) (hij : i ≠ j) :
    u8S i + v8S j + R8S i j = costMatrix8SNat i j := by
  have hle : u8S i + v8S j ≤ costMatrix8SNat i j := by
    revert i j hij; decide
  simp only [R8S]
  omega

private theorem walkCost_shift_8S (a : Fin 8) :
    ∀ (L : List (Fin 7)) (_hnd : L.Nodup) (_ha : ∀ x ∈ L, a ≠ x.succ) (_ha0 : L = [] → a ≠ 0),
      walkCost costMatrix8SNat a (L.map Fin.succ) 0 =
        u8S a + v8S 0 + (L.map (fun x => u8S x.succ + v8S x.succ)).sum +
          walkCost R8S a (L.map Fin.succ) 0
  | [], _, _, ha0 => by
      have h := r8s_add_uv a 0 (ha0 rfl)
      simp only [List.map_nil, walkCost, List.sum_nil, add_zero]
      omega
  | x :: xs, hnd, ha, _ => by
      have hne_ax : a ≠ x.succ := ha x List.mem_cons_self
      have hnd_xs : xs.Nodup := (List.nodup_cons.1 hnd).2
      have hx_notin : x ∉ xs := (List.nodup_cons.1 hnd).1
      have hne_xs : ∀ y ∈ xs, x.succ ≠ y.succ := fun y hy heq =>
        hx_notin (Fin.succ_injective _ heq ▸ hy)
      have ih := walkCost_shift_8S x.succ xs hnd_xs hne_xs (fun _ => Fin.succ_ne_zero x)
      have hstep := r8s_add_uv a x.succ hne_ax
      simp only [List.map_cons, walkCost, List.sum_cons, ih]
      omega

private def bnbCheck8S (fuel : ℕ) (last : Fin 8) (rem : List (Fin 7)) (acc : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match rem with
    | [] => decide (28 ≤ acc + R8S last 0)
    | _ =>
      if 28 ≤ acc then true
      else rem.all fun j => bnbCheck8S fuel' j.succ (rem.erase j) (acc + R8S last j.succ)

private theorem bnbCheck8S_sound :
    ∀ (fuel : ℕ) (last : Fin 8) (rem : List (Fin 7)) (acc : ℕ),
      bnbCheck8S fuel last rem acc = true →
        ∀ L : List (Fin 7), L.Perm rem → 28 ≤ acc + walkCost R8S last (L.map Fin.succ) 0
  | 0, _, _, _, h => by simp [bnbCheck8S] at h
  | fuel' + 1, last, rem, acc, h => by
      intro L hL
      cases rem with
      | nil =>
          have hLnil : L = [] := (List.Perm.nil_eq hL.symm).symm
          subst hLnil
          simp only [bnbCheck8S, decide_eq_true_eq] at h
          simpa [walkCost] using h
      | cons r rs =>
          simp only [bnbCheck8S] at h
          split_ifs at h with hacc
          · omega
          · cases L with
            | nil =>
                have := hL.length_eq
                simp at this
            | cons j js =>
                have hj_mem : j ∈ r :: rs := hL.subset List.mem_cons_self
                have hball := List.all_eq_true.1 h j hj_mem
                have hperm_js : js.Perm ((r :: rs).erase j) := by
                  have h1 : (j :: js).Perm (j :: (r :: rs).erase j) :=
                    hL.trans (List.perm_cons_erase hj_mem)
                  exact (List.perm_cons j).1 h1
                have ih := bnbCheck8S_sound fuel' j.succ ((r :: rs).erase j)
                  (acc + R8S last j.succ) hball js hperm_js
                simp only [List.map_cons, walkCost]
                omega

private theorem bnbCheck8S_root : bnbCheck8S 8 0 (List.finRange 7) 0 = true := by
  decide

/-- Optimal tour permutation `1 → 5 → 6 → 3 → 8 → 2 → 4 → 7 → 1` for `B^{8S}` (non-initial
cities `[3, 4, 1, 6, 0, 2, 5]`). -/
def optPerm8S : Equiv.Perm (Fin 7) where
  toFun := ![3, 4, 1, 6, 0, 2, 5]
  invFun := ![4, 2, 5, 0, 1, 6, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Exact optimal TSP cost of `B^{8S}` (`main.tex:486`): `D = 2.37` (`237 / 100`), proved via the
assignment-dual residual branch-and-bound certificate (`bnbCheck8S_root`). -/
theorem tspOptCost_costMatrix8S : tspOptCost costMatrix8S = 237 / 100 := by
  rw [tspOptCost_eq_heldKarp]
  have hfun : costMatrix8S = fun i j => (costMatrix8SNat i j : ℝ) / 100 :=
    funext fun i => funext fun j => costMatrix8S_apply i j
  rw [hfun, heldKarp_nat_div costMatrix8SNat (by norm_num : (0 : ℝ) < 100)]
  have hhk : heldKarp costMatrix8SNat = 237 := by
    have hleast := isLeast_heldKarp_permutations costMatrix8SNat
    have hupper : heldKarp costMatrix8SNat ≤ 237 := by
      have hmem : walkCost costMatrix8SNat 0 ((tourPermList optPerm8S).map Fin.succ) 0 = 237 := by
        rw [tourPermList_eq]
        decide
      rw [← hmem]
      exact hleast.2 ⟨tourPermList optPerm8S, tourPermList_mem_permutations optPerm8S, rfl⟩
    have hlower : 237 ≤ heldKarp costMatrix8SNat := by
      rcases hleast.1 with ⟨L, hL, hval⟩
      rw [← hval]
      have hperm : L.Perm (List.finRange 7) := List.mem_permutations.1 hL
      have hnd : L.Nodup := hperm.nodup_iff.2 (List.nodup_finRange 7)
      have hne_nil : L = [] → (0 : Fin 8) ≠ 0 := by
        intro hnil
        have := hperm.length_eq
        simp [hnil] at this
      have hshift := walkCost_shift_8S 0 L hnd (fun x _ => (Fin.succ_ne_zero x).symm) hne_nil
      have hsum_uv :
          u8S 0 + v8S 0 + (L.map (fun x => u8S x.succ + v8S x.succ)).sum = 209 := by
        have hperm_map :
            (L.map (fun x => u8S x.succ + v8S x.succ)).Perm
              ((List.finRange 7).map (fun x => u8S x.succ + v8S x.succ)) :=
          hperm.map _
        rw [hperm_map.sum_eq]
        decide
      have hres := bnbCheck8S_sound 8 0 (List.finRange 7) 0 bnbCheck8S_root L hperm
      omega
    omega
  rw [hhk]
  norm_num

/-- The tour `1 → 5 → 6 → 3 → 8 → 2 → 4 → 7 → 1` and its reversal attain the exact optimal cost
`2.37` of `B^{8S}`. -/
theorem optTour8S_attains :
    tourCost costMatrix8S optPerm8S = 237 / 100 ∧
      tourCost costMatrix8S (revTour optPerm8S) = 237 / 100 := by
  have h1 : tourCost costMatrix8S optPerm8S = 237 / 100 := by
    have hfun : costMatrix8S = fun i j => (costMatrix8SNat i j : ℝ) / 100 :=
      funext fun i => funext fun j => costMatrix8S_apply i j
    rw [hfun, tourCost_nat_div]
    have hval : walkCost costMatrix8SNat 0 ((tourPermList optPerm8S).map Fin.succ) 0 = 237 := by
      rw [tourPermList_eq]
      decide
    rw [hval]
    norm_num
  exact ⟨h1, by rw [tourCost_revTour isSymmetricCost_costMatrix8S, h1]⟩

/-- Tour `1 → 2 → 8 → 6 → 4 → 3 → 7 → 5 → 1` (cyclic rotation of the route
`c_2 → c_8 → c_6 → c_4 → c_3 → c_7 → c_5 → c_1 → c_2` printed in the caption of Fig. 5a,
`main.tex:389`). -/
def fig5aCaptionPerm : Equiv.Perm (Fin 7) where
  toFun := ![0, 6, 4, 2, 1, 5, 3]
  invFun := ![0, 4, 3, 6, 2, 5, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- **Formalization note (`main.tex:389`, Fig. 5a caption)**: the route
`c_2 → c_8 → c_6 → c_4 → c_3 → c_7 → c_5 → c_1 → c_2` stated in the caption of Fig. 5a has exact
cost `3.56` (`356 / 100`) on `B^{8S}`, strictly greater than the optimal cost `2.37`. -/
theorem fig5a_caption_tour_suboptimal :
    tourCost costMatrix8S fig5aCaptionPerm = 356 / 100 ∧
      tspOptCost costMatrix8S < tourCost costMatrix8S fig5aCaptionPerm := by
  have h1 : tourCost costMatrix8S fig5aCaptionPerm = 356 / 100 := by
    have hfun : costMatrix8S = fun i j => (costMatrix8SNat i j : ℝ) / 100 :=
      funext fun i => funext fun j => costMatrix8S_apply i j
    rw [hfun, tourCost_nat_div]
    have hval :
        walkCost costMatrix8SNat 0 ((tourPermList fig5aCaptionPerm).map Fin.succ) 0 = 356 := by
      rw [tourPermList_eq]
      decide
    rw [hval]
    norm_num
  refine ⟨h1, ?_⟩
  rw [tspOptCost_costMatrix8S, h1]
  norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness showing that all hypotheses of
`brachistochroneOptTime_eq_div`, `blochOptTime_eq_div`, `isMin_blochTourTime_iff`, and
`blochTourTime_eq_brachistochrone_mul` hold simultaneously on the concrete 4-city symmetric
matrix `B^{4S}` (`costMatrix4S`) with `Δx = 1/10`, `v = 1`, `ω = 1`, yielding exact values
`D = Q = 1.83` and `T = 0.915`. -/
theorem nonvacuity_brachistochrone_and_bloch :
    tspOptCost costMatrix4S = 183 / 100 ∧
      brachistochroneOptTime costMatrix4S (1 / 10) 1 = 183 / 100 ∧
      blochOptTime costMatrix4S 1 = 183 / 200 ∧
      blochTourTime costMatrix4S 1 (Equiv.refl (Fin 3)) = 183 / 200 := by
  have hΔx : (0 : ℝ) < 1 / 10 := by norm_num
  have hv : (0 : ℝ) < 1 := by norm_num
  have hω : (1 : ℝ) ≠ 0 := by norm_num
  have hBΔx : ∀ i j : Fin 4, i ≠ j → (1 / 10 : ℝ) ≤ costMatrix4S i j := fun i j hij =>
    le_trans (by norm_num) (costMatrix4S_bounds i j hij).1
  have hB0 : ∀ i j : Fin 4, i ≠ j → 0 ≤ costMatrix4S i j ∧ costMatrix4S i j ≤ Real.pi / 2 :=
    fun i j hij => ⟨le_trans (by norm_num) (costMatrix4S_bounds i j hij).1,
      (costMatrix4S_bounds i j hij).2⟩
  refine ⟨tspOptCost_costMatrix4S, ?_, ?_, ?_⟩
  · rw [brachistochroneOptTime_eq_div (by omega) hΔx hv hBΔx, tspOptCost_costMatrix4S]
    norm_num
  · rw [blochOptTime_eq_div (by omega) hω hB0, tspOptCost_costMatrix4S]
    norm_num
  · rw [blochTourTime_eq_div (by omega) 1 hB0, optTour4S_attains.1]
    norm_num

/-- Unconditional non-degenerate joint-hypothesis witness showing that all hypotheses of
`gram_ordering_not_determined` and `down_rotation_off_meridian` hold simultaneously on the
concrete 4-city matrix `B^{4S}` (`costMatrix4S`) with the non-collinear penultimate state
`|0⟩` (`blochState 0 0`). -/
theorem nonvacuity_gram_nondeterminism_4city :
    (penultimateGramMatrix costMatrix4S).det = 0 ∧
      (∀ ξ : ℝ,
        blochVector (WithLp.toLp 2
          (pauliRotOp (Real.pi / 2) ![-Real.sin (costMatrix4S 0 1), 0, Real.cos (costMatrix4S 0 1)]
            *ᵥ (cityState costMatrix4S 0 2).ofLp)) ≠
          blochVector (blochState ξ (equatorAzimuth 4 1))) ∧
      ((∃ X : Fin 3 → ℂ,
          penultimateGramMatrix costMatrix4S *ᵥ X =
            penultimateOverlapVec costMatrix4S (blochState 0 0) ∧
          ‖X 1‖ ^ 2 < ‖X 0‖ ^ 2) ∧
       (∃ X' : Fin 3 → ℂ,
          penultimateGramMatrix costMatrix4S *ᵥ X' =
            penultimateOverlapVec costMatrix4S (blochState 0 0) ∧
          ‖X' 0‖ ^ 2 < ‖X' 1‖ ^ 2)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hB : ∀ j : Fin 3, 0 ≤ costMatrix4S j.succ 0 ∧ costMatrix4S j.succ 0 < Real.pi / 2 := by
    intro j
    have hb := costMatrix4S_bounds j.succ 0 (Fin.succ_ne_zero j)
    have hnat : costMatrix4SNat j.succ 0 ≤ 90 :=
      (by decide : ∀ k : Fin 3, costMatrix4SNat k.succ 0 ≤ 90) j
    have hle : costMatrix4S j.succ 0 ≤ 90 / 100 := by
      rw [costMatrix4S_apply]
      have : (costMatrix4SNat j.succ 0 : ℝ) ≤ 90 := by exact_mod_cast hnat
      linarith
    exact ⟨le_trans (by norm_num) hb.1, by linarith⟩
  have hnoncol : ∀ (j : Fin 3) (c : ℂ), blochState 0 0 ≠ c • cityState costMatrix4S j.succ 0 := by
    intro j c heq
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) heq
    simp only [blochState_apply_one, zero_div, Real.sin_zero, Complex.ofReal_zero, mul_zero,
      PiLp.smul_apply, smul_eq_mul, cityState_ne costMatrix4S (Fin.succ_ne_zero j)] at h1
    have hsin : Real.sin ((Real.pi / 2 - costMatrix4S j.succ 0) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hB j).2])
        (by linarith [(hB j).1, Real.pi_pos])).ne'
    have hexp_ne : Complex.exp (Complex.I * ↑(equatorAzimuth 4 j.succ)) ≠ 0 := Complex.exp_ne_zero _
    have hsinC : (↑(Real.sin ((Real.pi / 2 - costMatrix4S j.succ 0) / 2)) : ℂ) ≠ 0 := by
      exact_mod_cast hsin
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h1.symm with hc | hprod
      · exact hc
      · exact absurd hprod (mul_ne_zero hexp_ne hsinC)
    rw [hc0, zero_smul] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 0) heq
    simp [blochState_apply_zero] at h0
  have h01 : costMatrix4SNat 0 1 = 57 := by decide
  have h02 : costMatrix4SNat 0 2 = 78 := by decide
  refine ⟨det_penultimateGramMatrix_eq_zero (by omega) costMatrix4S, ?_, ?_⟩
  · refine down_rotation_off_meridian costMatrix4S (by decide : (0 : Fin 4) ≠ 2) ?_ ?_ ?_ ?_ ?_
    · rw [costMatrix4S_apply, h01]; norm_num
    · rw [costMatrix4S_apply, h01]; norm_num; linarith
    · rw [costMatrix4S_apply, h02]; norm_num
    · rw [costMatrix4S_apply, h02]; norm_num; linarith
    · rw [costMatrix4S_apply, costMatrix4S_apply, h01, h02]; norm_num
  · exact gram_ordering_not_determined (by omega) costMatrix4S hB (blochState 0 0) hnoncol
      (by decide : (0 : Fin 3) ≠ 1)

end Papers.arxiv_2407_17207
