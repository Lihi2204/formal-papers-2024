module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08501.AddingMachine
public import Papers.arxiv_2402_08501.ParityHom
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2402_08501.PermFullCycles

/-!
# The Derived Subgroup of `Aut T`

This module formalizes Section 3 (lines 335–439) of Delizia, Garciarena, and Noce
(*On verbal subgroups of the group of automorphisms of regular rooted trees*, `arXiv:2402.08501`):

1. **Theorem 5 (`Theorem: (AutT)'=ker(P)`)**: $(\mathrm{Aut}\,\mathcal{T}_d)' = \ker P$
   (`commutator_eq_ker_parityHom`), factorization into two spherically transitive automorphisms
   (`exists_mul_isSphericallyTransitive_of_mem_commutator`), and single-commutator representation
   (`exists_paperComm_of_mem_commutator`).
2. **Line 401 characterizations**: `mem_commutator_iff_exists_mul_isSphericallyTransitive` and
   `mem_commutator_iff_exists_paperComm_addingMachine`.
3. **Corollary 6 (binary tree)**: every element of $(\mathrm{Aut}\,\mathcal{T}_2)'$ has the form
   $[t^{-1}, h]$ (`exists_paperComm_addingMachine_inv_of_mem_commutator`).
4. **Remark 7 (`Remark: Description of AutT'`)**: `mem_commutator_wreathPair_iff` and
   $(\mathrm{Aut}\,\mathcal{T}_d)' = ((\mathrm{Aut}\,\mathcal{T}_d)' \cap \mathrm{St}(1)) \cdot
   \mathrm{Alt}(d)$ (`commutator_eq_inter_st1_mul_alt`).
5. **Lemma 8 restatement and quotient isomorphism**: `exists_orderOf_two_in_coset_commutator` and
   `quotientCommutatorEquiv`, plus Theorem 5 proof note witness `counterexample_theorem5_proof`.

All results hold under standard Lean axioms.

## Source correspondence

- `survey.tex`, Section 3 (First results, lines 335–439):
  Theorem 5, Corollary 6, Remark 7, and Lemma 8.

## Formalization notes

- Proof of Theorem 5 (`survey.tex` lines 350–358, 365–392): line 350 sets
  $k_i = (\beta \alpha^{-1})(i)$ and line 351 writes
  $(\alpha^{-1} \beta \alpha^{-1})(i) = (\beta \alpha^{-1})(\alpha^{-1}(i)) = k_{\alpha^{-1}(i)}$,
  which does not hold when $\alpha$ and $\beta$ do not commute (already occurring for
  $d = 3, \sigma = 1$). Line 358 also omits the first-level permutation
  $\alpha \alpha^\beta = \sigma$ on the RHS of $u u^y$ and substitutes $k_{\alpha^{-1}(i)}$ in
  place of $(\alpha^{-1}\beta\alpha^{-1})(i)$, propagating into lines 365–392 and $y_1 = x_{k_d}$.
  The proof here repairs all steps via `qEquiv`, $(\alpha^{-1} * \beta * \alpha^{-1})\, i$, and
  `sIdx`/`nextH`/`stepX`; see `counterexample_theorem5_proof`.
- Proof of Lemma 8 (`survey.tex` lines 430–438): omits the trivial coset
  $(\mathrm{Aut}\,\mathcal{T})'$ (handled via `tauPair d` in `ParityHom.lean`).
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Length-Bounded Equivalence Helpers and Full-Cycle Bookkeeping -/

section Helpers

private lemma subsingleton_treeAut_of_le_one {d : ℕ} (hd : d ≤ 1) :
    Subsingleton (TreeAut (Fin d)) :=
  ⟨fun g h ↦ TreeAut.ext fun w ↦ List.ext_getElem (by simp [TreeAut.length_apply]) fun k _ _ ↦ by
    have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd
    exact Subsingleton.elim _ _⟩

private lemma isSphericallyTransitive_one_of_le_one {d : ℕ} (hd : d ≤ 1) :
    (1 : TreeAut (Fin d)).IsSphericallyTransitive := by
  have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd
  rw [TreeAut.isSphericallyTransitive_iff]
  intro n
  refine ⟨fun u v ↦ ⟨1, ?_⟩⟩
  rw [one_smul]
  exact List.Vector.eq _ _ (List.ext_getElem (by simp) fun k _ _ ↦ Subsingleton.elim _ _)

private lemma eq_inv_on_length_le {X : Type*} {a b : TreeAut X} {n : ℕ}
    (h : ∀ v : List X, v.length ≤ n → a v = b v) :
    ∀ v : List X, v.length ≤ n → a⁻¹ v = b⁻¹ v := fun v hv ↦ by
  have hav : (a⁻¹ v).length ≤ n := by simpa [TreeAut.length_apply] using hv
  have h1 : b (a⁻¹ v) = v := by rw [← h (a⁻¹ v) hav, TreeAut.apply_inv_self]
  calc a⁻¹ v = b⁻¹ (b (a⁻¹ v)) := by simp
    _ = b⁻¹ v := by rw [h1]

private lemma eq_mul_on_length_le {X : Type*} {a₁ a₂ b₁ b₂ : TreeAut X} {n : ℕ}
    (ha : ∀ v : List X, v.length ≤ n → a₁ v = a₂ v)
    (hb : ∀ v : List X, v.length ≤ n → b₁ v = b₂ v) :
    ∀ v : List X, v.length ≤ n → (a₁ * b₁) v = (a₂ * b₂) v := fun v hv ↦ by
  simp only [TreeAut.mul_apply, hb v hv]
  exact ha (b₂ v) (by simpa [TreeAut.length_apply] using hv)

private noncomputable def chooseAlphaBeta (d : ℕ) (hd : 2 ≤ d) (ρ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) × Equiv.Perm (Fin d) := by
  classical
  exact if h : ρ ∈ alternatingGroup (Fin d) then
    let ex := exists_fullCycle_mul_paperConj_eq hd h
    (ex.choose, ex.choose_spec.choose)
  else (finRotate d, 1)

private noncomputable def stepAlpha (d : ℕ) (hd : 2 ≤ d) (ρ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) := (chooseAlphaBeta d hd ρ).1

private noncomputable def stepBeta (d : ℕ) (hd : 2 ≤ d) (ρ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) := (chooseAlphaBeta d hd ρ).2

private lemma stepAlpha_isCycle (d : ℕ) (hd : 2 ≤ d) (ρ : Equiv.Perm (Fin d)) :
    (stepAlpha d hd ρ).IsCycle := by
  classical
  dsimp [stepAlpha, chooseAlphaBeta]
  split_ifs with h
  · exact (exists_fullCycle_mul_paperConj_eq hd h).choose_spec.choose_spec.1
  · exact isCycle_finRotate_of_le hd

private lemma stepAlpha_support (d : ℕ) (hd : 2 ≤ d) (ρ : Equiv.Perm (Fin d)) :
    (stepAlpha d hd ρ).support = Finset.univ := by
  classical
  dsimp [stepAlpha, chooseAlphaBeta]
  split_ifs with h
  · exact (exists_fullCycle_mul_paperConj_eq hd h).choose_spec.choose_spec.2.1
  · exact support_finRotate_of_le hd

private lemma stepAlpha_mul_paperConj {d : ℕ} (hd : 2 ≤ d) {ρ : Equiv.Perm (Fin d)}
    (hρ : ρ ∈ alternatingGroup (Fin d)) :
    stepAlpha d hd ρ * paperConj (stepAlpha d hd ρ) (stepBeta d hd ρ) = ρ := by
  classical
  dsimp [stepAlpha, stepBeta, chooseAlphaBeta]; split_ifs
  exact (exists_fullCycle_mul_paperConj_eq hd hρ).choose_spec.choose_spec.2.2

private def lastFin (d : ℕ) (hd : 2 ≤ d) : Fin d := ⟨d - 1, by omega⟩

private lemma val_add_one_eq_iff_eq_lastFin {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    i.1 + 1 = d ↔ i = lastFin d hd :=
  ⟨fun h ↦ Fin.ext (by dsimp [lastFin]; omega), fun h ↦ by subst h; dsimp [lastFin]; omega⟩

private def cycleVertex (d : ℕ) (hd : 2 ≤ d) (α : Equiv.Perm (Fin d)) (r : ℕ) : Fin d :=
  (α⁻¹ ^ r) (lastFin d hd)

private lemma orderOf_inv_eq_of_fullCycle {d : ℕ} {α : Equiv.Perm (Fin d)}
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) : orderOf α⁻¹ = d := by
  rw [orderOf_inv, hαc.orderOf, hαs, Finset.card_univ, Fintype.card_fin]

private lemma inv_pow_card_of_fullCycle {d : ℕ} {α : Equiv.Perm (Fin d)}
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) : α⁻¹ ^ d = 1 := by
  calc α⁻¹ ^ d = α⁻¹ ^ orderOf α⁻¹ := by rw [orderOf_inv_eq_of_fullCycle hαc hαs]
    _ = 1 := pow_orderOf_eq_one _

private lemma cycleVertex_zero (d : ℕ) (hd : 2 ≤ d) (α : Equiv.Perm (Fin d)) :
    cycleVertex d hd α 0 = lastFin d hd := by simp [cycleVertex]

private lemma cycleVertex_card {d : ℕ} (hd : 2 ≤ d) {α : Equiv.Perm (Fin d)}
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) :
    cycleVertex d hd α d = lastFin d hd := by
  simp [cycleVertex, inv_pow_card_of_fullCycle hαc hαs]

private lemma inv_cycleVertex {d : ℕ} (hd : 2 ≤ d) (α : Equiv.Perm (Fin d)) (r : ℕ) :
    α⁻¹ (cycleVertex d hd α r) = cycleVertex d hd α (r + 1) := by
  simp [cycleVertex, pow_succ', Equiv.Perm.mul_apply]

private lemma cycleVertex_inj {d : ℕ} (hd : 2 ≤ d) {α : Equiv.Perm (Fin d)}
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) :
    Function.Injective (fun r : Fin d ↦ cycleVertex d hd α r.1) := by
  intro r₁ r₂ heq
  wlog hle : r₁.1 ≤ r₂.1 generalizing r₁ r₂
  · exact (this heq.symm (Nat.le_of_not_ge hle)).symm
  let m := r₂.1 - r₁.1
  have hm_fix : (α⁻¹ ^ m) (lastFin d hd) = lastFin d hd := (α⁻¹ ^ r₁.1).injective <| by
    rw [← Equiv.Perm.mul_apply, ← pow_add, show r₁.1 + m = r₂.1 by omega]; exact heq.symm
  have hall : α⁻¹ ^ m = 1 := by
    ext1 x; rw [Equiv.Perm.one_apply]
    obtain ⟨_, _, hx₀⟩ := hαc.inv
    have hsupp_inv : α⁻¹.support = Finset.univ := by simpa using hαs
    have hlast_ne : α⁻¹ (lastFin d hd) ≠ lastFin d hd :=
      Equiv.Perm.mem_support.mp (hsupp_inv ▸ Finset.mem_univ _)
    have hx_ne : α⁻¹ x ≠ x := Equiv.Perm.mem_support.mp (hsupp_inv ▸ Finset.mem_univ _)
    obtain ⟨k, hk⟩ := (hx₀ hlast_ne).symm.trans (hx₀ hx_ne)
    rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast α⁻¹ m, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, hm_fix]
  have hdvd : d ∣ m :=
    (orderOf_inv_eq_of_fullCycle hαc hαs) ▸ (orderOf_dvd_of_pow_eq_one hall)
  exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)

private noncomputable def cycleEquiv (d : ℕ) (hd : 2 ≤ d) (α : Equiv.Perm (Fin d))
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) : Fin d ≃ Fin d :=
  Equiv.ofBijective (fun r : Fin d ↦ cycleVertex d hd α r.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cycleVertex_inj hd hαc hαs, rfl⟩)

private noncomputable def qEquiv (d : ℕ) (hd : 2 ≤ d) (α β : Equiv.Perm (Fin d))
    (hαc : α.IsCycle) (hαs : α.support = Finset.univ) : Fin d ≃ Fin d :=
  (cycleEquiv d hd α hαc hαs).trans (β⁻¹.trans α)

end Helpers

/-! ### 2. Recursive Construction Solving `u * paperConj u y = H` -/

section RecursiveFactorization

private def hSec {d : ℕ} (H : TreeAut (Fin d)) (i : Fin d) : TreeAut (Fin d) :=
  H.restrictLetter (H.firstLevelPerm.symm i)

private noncomputable def qFun (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) (r : ℕ) :
    TreeAut (Fin d) :=
  let α := stepAlpha d hd H.firstLevelPerm
  let β := stepBeta d hd H.firstLevelPerm
  hSec H (α (β⁻¹ (cycleVertex d hd α r)))

private noncomputable def segProd (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) (a b : ℕ) :
    TreeAut (Fin d) :=
  ((List.range (b - a)).map (fun k ↦ qFun d hd H (a + k))).prod

private noncomputable def sIdx (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) : Fin d :=
  let α := stepAlpha d hd H.firstLevelPerm
  let β := stepBeta d hd H.firstLevelPerm
  let eC := cycleEquiv d hd α (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
  eC.symm (β (α⁻¹ (lastFin d hd)))

private noncomputable def nextH (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) : TreeAut (Fin d) :=
  let s := (sIdx d hd H).1
  segProd d hd H s d * segProd d hd H 0 s

private lemma segProd_self (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) (a : ℕ) :
    segProd d hd H a a = 1 := by simp [segProd]

private lemma segProd_succ {d : ℕ} (hd : 2 ≤ d) (H : TreeAut (Fin d)) {a b : ℕ} (hab : a ≤ b) :
    segProd d hd H a (b + 1) = segProd d hd H a b * qFun d hd H b := by
  rw [segProd, segProd, show b + 1 - a = (b - a) + 1 by omega, List.range_succ,
    List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, show a + (b - a) = b by omega]

private lemma segProd_mul_segProd {d : ℕ} (hd : 2 ≤ d) (H : TreeAut (Fin d)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    segProd d hd H a b * segProd d hd H b c = segProd d hd H a c := by
  induction hbc with
  | refl => rw [segProd_self, mul_one]
  | step hbc' ih =>
    rw [segProd_succ hd H hbc', ← mul_assoc, ih, ← segProd_succ hd H (hab.trans hbc')]

private lemma segProd_zero_card_eq_list_ofFn_prod (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) :
    segProd d hd H 0 d = (List.ofFn (fun r : Fin d ↦ qFun d hd H r.1)).prod := by
  rw [segProd, Nat.sub_zero]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i _ _ ↦ by simp)

private lemma nextH_mem_ker {d : ℕ} (hd : 2 ≤ d) {H : TreeAut (Fin d)}
    (hH : H ∈ (parityHom d).ker) : nextH d hd H ∈ (parityHom d).ker := by
  have hrec : H = wreathPair (hSec H) H.firstLevelPerm := (wreathPair_firstLevelPerm_inv H).symm
  have hker := (mem_ker_parityHom_wreathPair_iff (f := hSec H) (σ := H.firstLevelPerm)).mp
    (hrec ▸ hH)
  let α := stepAlpha d hd H.firstLevelPerm
  let β := stepBeta d hd H.firstLevelPerm
  let e := qEquiv d hd α β (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
  let s := (sIdx d hd H).1
  have hsplit : segProd d hd H 0 s * segProd d hd H s d = segProd d hd H 0 d :=
    segProd_mul_segProd hd H (Nat.zero_le s) (sIdx d hd H).2.le
  rw [nextH, MonoidHom.mem_ker, map_mul, mul_comm, ← map_mul, hsplit,
    segProd_zero_card_eq_list_ofFn_prod]
  have hmem := MonoidHom.mem_ker.mp hker.1
  calc parityHom d (List.ofFn (fun r : Fin d ↦ hSec H (e r))).prod
      = (List.ofFn (fun r : Fin d ↦ parityHom d (hSec H (e r)))).prod := by
        rw [map_list_prod, List.map_ofFn]; rfl
    _ = ∏ r : Fin d, parityHom d (hSec H (e r)) := List.prod_ofFn
    _ = ∏ i : Fin d, parityHom d (hSec H i) := Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    _ = (List.ofFn (fun i : Fin d ↦ parityHom d (hSec H i))).prod := List.prod_ofFn.symm
    _ = parityHom d (List.ofFn (hSec H)).prod := by rw [map_list_prod, List.map_ofFn]; rfl
    _ = 1 := hmem

private noncomputable def stepX (d : ℕ) (hd : 2 ≤ d) (u₁ w₁ H : TreeAut (Fin d))
    (j : Fin d) : TreeAut (Fin d) :=
  let α := stepAlpha d hd H.firstLevelPerm
  let eC := cycleEquiv d hd α (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
  let s := (sIdx d hd H).1
  let A := segProd d hd H 0 s
  let r := eC.symm j
  if r.1 = 0 then w₁ * A⁻¹
  else if r.1 ≤ s then u₁⁻¹ * w₁ * A⁻¹ * segProd d hd H 0 r.1
  else u₁⁻¹ * w₁ * u₁⁻¹ * segProd d hd H s r.1

private noncomputable def uApprox (d : ℕ) (hd : 2 ≤ d) :
    ℕ → TreeAut (Fin d) → TreeAut (Fin d)
  | 0, _ => 1
  | n + 1, H =>
    wreathPair
      (fun i : Fin d ↦ if i.1 + 1 = d then uApprox d hd n (nextH d hd H) else 1)
      (stepAlpha d hd H.firstLevelPerm)

private noncomputable def yApprox (d : ℕ) (hd : 2 ≤ d) :
    ℕ → TreeAut (Fin d) → TreeAut (Fin d)
  | 0, _ => 1
  | n + 1, H =>
    let H' := nextH d hd H
    wreathPair
      (stepX d hd (uApprox d hd n H') (yApprox d hd n H') H)
      (stepBeta d hd H.firstLevelPerm)

private lemma stepX_eq_on_length_le {d : ℕ} (hd : 2 ≤ d) {u₁ u₂ w₁ w₂ : TreeAut (Fin d)}
    {m : ℕ}
    (hu : ∀ v : List (Fin d), v.length ≤ m → u₁ v = u₂ v)
    (hw : ∀ v : List (Fin d), v.length ≤ m → w₁ v = w₂ v)
    (H : TreeAut (Fin d)) (j : Fin d) :
    ∀ v : List (Fin d), v.length ≤ m → stepX d hd u₁ w₁ H j v = stepX d hd u₂ w₂ H j v := by
  have hu_inv := eq_inv_on_length_le hu
  dsimp only [stepX]
  intro v hv
  split_ifs
  · exact eq_mul_on_length_le hw (fun _ _ ↦ rfl) v hv
  · exact eq_mul_on_length_le
      (eq_mul_on_length_le (eq_mul_on_length_le hu_inv hw) (fun _ _ ↦ rfl))
      (fun _ _ ↦ rfl) v hv
  · exact eq_mul_on_length_le
      (eq_mul_on_length_le (eq_mul_on_length_le hu_inv hw) hu_inv)
      (fun _ _ ↦ rfl) v hv

private lemma approx_coherent (d : ℕ) (hd : 2 ≤ d) :
    ∀ ⦃m n : ℕ⦄ (H : TreeAut (Fin d)) ⦃w : List (Fin d)⦄, m ≤ n → w.length ≤ m →
      uApprox d hd n H w = uApprox d hd m H w ∧ yApprox d hd n H w = yApprox d hd m H w := by
  intro m
  induction m with
  | zero =>
    intro n H w _ hw
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    simp
  | succ m ih =>
    intro n H w hmn hw
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [show m + 1 + k = (m + k) + 1 by omega]
    cases w with
    | nil => simp
    | cons x v =>
      have hv : v.length ≤ m := Nat.le_of_succ_le_succ hw
      have hrec : ∀ ⦃u : List (Fin d)⦄, u.length ≤ m →
          uApprox d hd (m + k) (nextH d hd H) u = uApprox d hd m (nextH d hd H) u ∧
            yApprox d hd (m + k) (nextH d hd H) u = yApprox d hd m (nextH d hd H) u :=
        fun u hu ↦ ih (nextH d hd H) (by omega) hu
      constructor
      · simp only [uApprox, wreathPair_cons]
        congr 1; split_ifs <;> [exact (hrec hv).1; rfl]
      · simp only [yApprox, wreathPair_cons]
        congr 1
        exact stepX_eq_on_length_le hd (fun _ h ↦ (hrec h).1) (fun _ h ↦ (hrec h).2)
          H _ v hv

private lemma stepX_zero {d : ℕ} (hd : 2 ≤ d) (u₁ w₁ H : TreeAut (Fin d)) {r : Fin d}
    (hr : r.1 = 0) :
    let α := stepAlpha d hd H.firstLevelPerm
    let eC := cycleEquiv d hd α (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
    stepX d hd u₁ w₁ H (eC r) = w₁ * (segProd d hd H 0 (sIdx d hd H).1)⁻¹ := by
  dsimp only [stepX]; rw [Equiv.symm_apply_apply]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hr h)

private lemma stepX_le {d : ℕ} (hd : 2 ≤ d) (u₁ w₁ H : TreeAut (Fin d)) {r : Fin d}
    (hr : r.1 ≠ 0) (hle : r.1 ≤ (sIdx d hd H).1) :
    let α := stepAlpha d hd H.firstLevelPerm
    let eC := cycleEquiv d hd α (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
    stepX d hd u₁ w₁ H (eC r) =
      u₁⁻¹ * w₁ * (segProd d hd H 0 (sIdx d hd H).1)⁻¹ * segProd d hd H 0 r.1 := by
  dsimp only [stepX]; rw [Equiv.symm_apply_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]

private lemma stepX_gt {d : ℕ} (hd : 2 ≤ d) (u₁ w₁ H : TreeAut (Fin d)) {r : Fin d}
    (hr : r.1 ≠ 0) (hgt : ¬ r.1 ≤ (sIdx d hd H).1) :
    let α := stepAlpha d hd H.firstLevelPerm
    let eC := cycleEquiv d hd α (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
    stepX d hd u₁ w₁ H (eC r) = u₁⁻¹ * w₁ * u₁⁻¹ * segProd d hd H (sIdx d hd H).1 r.1 := by
  dsimp only [stepX]; rw [Equiv.symm_apply_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]

private lemma approx_coord_eq {d : ℕ} (hd : 2 ≤ d) (u₁ w₁ H : TreeAut (Fin d))
    (n : ℕ)
    (hn : ∀ ⦃v : List (Fin d)⦄, v.length ≤ n → (u₁ * paperConj u₁ w₁) v = nextH d hd H v)
    (r : Fin d) {v : List (Fin d)} (hv : v.length ≤ n) :
    let α := stepAlpha d hd H.firstLevelPerm
    let β := stepBeta d hd H.firstLevelPerm
    let f_u : Fin d → TreeAut (Fin d) := fun i ↦ if i.1 + 1 = d then u₁ else 1
    let x := stepX d hd u₁ w₁ H
    let i := α (β⁻¹ (cycleVertex d hd α r.1))
    (f_u i * (x (β (α⁻¹ i)))⁻¹ * f_u (β (α⁻¹ i)) * x ((α⁻¹ * β * α⁻¹) i)) v = hSec H i v := by
  intro α β f_u x i
  have hαc : α.IsCycle := stepAlpha_isCycle d hd _
  have hαs : α.support = Finset.univ := stepAlpha_support d hd _
  let eC := cycleEquiv d hd α hαc hαs
  let sFin := sIdx d hd H
  let s := sFin.1
  let A := segProd d hd H 0 s
  let z₀ : Fin d := ⟨0, by omega⟩
  have hk_eq : β (α⁻¹ i) = eC r := by
    change β (α⁻¹ (α (β⁻¹ (cycleVertex d hd α r.1)))) = cycleVertex d hd α r.1
    simp
  have hfu_i_eq : r.1 = s → f_u i = u₁ := fun hrs ↦ by
    have hi : i = lastFin d hd := by
      have hsr : r = sFin := Fin.ext hrs
      have he : eC r = β (α⁻¹ (lastFin d hd)) := by rw [hsr]; exact eC.apply_symm_apply _
      change α (β⁻¹ (eC r)) = lastFin d hd; rw [he]; simp
    exact ite_eq_left_iff.mpr (fun h ↦ absurd ((val_add_one_eq_iff_eq_lastFin hd i).mpr hi) h)
  have hfu_i_ne : r.1 ≠ s → f_u i = 1 := fun hrs ↦ by
    have hni : i ≠ lastFin d hd := fun hi ↦ hrs (congrArg Fin.val <| by
      have he : eC r = β (α⁻¹ (lastFin d hd)) := by
        change α (β⁻¹ (eC r)) = lastFin d hd at hi; rw [← hi]; simp
      exact eC.eq_symm_apply.mpr he)
    exact ite_eq_right_iff.mpr fun h ↦ absurd ((val_add_one_eq_iff_eq_lastFin hd i).mp h) hni
  have hfu_k_eq : r.1 = 0 →
      f_u (cycleEquiv d hd α hαc hαs r) = u₁ := fun hr0 ↦ by
    have hl : (eC r).1 + 1 = d := (val_add_one_eq_iff_eq_lastFin hd _).mpr <| by
      rw [show r = z₀ from Fin.ext hr0]; exact cycleVertex_zero d hd α
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hl h)
  have hfu_k_ne : r.1 ≠ 0 →
      f_u (cycleEquiv d hd α hαc hαs r) = 1 := fun hr0 ↦ by
    have hnl : ¬ (eC r).1 + 1 = d := fun hl ↦ hr0 <| by
      have he : eC r = eC z₀ :=
        ((val_add_one_eq_iff_eq_lastFin hd _).mp hl).trans (cycleVertex_zero d hd α).symm
      exact congrArg Fin.val (eC.injective he)
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)
  by_cases hnext : r.1 + 1 < d
  · let r' : Fin d := ⟨r.1 + 1, hnext⟩
    have hr'0 : r'.1 ≠ 0 := by dsimp [r']; omega
    have hk_next : (α⁻¹ * β * α⁻¹) i = eC r' := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk_eq]
      exact inv_cycleVertex hd α r.1
    suffices hProd :
        f_u i * (x (β (α⁻¹ i)))⁻¹ * f_u (β (α⁻¹ i)) * x ((α⁻¹ * β * α⁻¹) i) = hSec H i by
      rw [hProd]
    change _ = qFun d hd H r.1
    rw [hk_eq, hk_next]
    dsimp only [eC, x]
    by_cases hr0 : r.1 = 0
    · by_cases hs0 : s = 0
      · have hnot : ¬ r'.1 ≤ (sIdx d hd H).1 := by
          change ¬ (r.1 + 1) ≤ s; omega
        rw [hfu_i_eq (by omega), stepX_zero hd u₁ w₁ H hr0, hfu_k_eq hr0,
          stepX_gt hd u₁ w₁ H hr'0 hnot]
        dsimp only [r']
        simp [show (sIdx d hd H).1 = 0 from hs0, hr0, segProd_succ hd H (Nat.zero_le 0),
          segProd_self, mul_assoc]
      · have hle' : r'.1 ≤ (sIdx d hd H).1 := by change r.1 + 1 ≤ s; omega
        rw [hfu_i_ne (by omega), stepX_zero hd u₁ w₁ H hr0, hfu_k_eq hr0,
          stepX_le hd u₁ w₁ H hr'0 hle']
        dsimp only [r']
        simp [hr0, segProd_succ hd H (Nat.zero_le 0), segProd_self, mul_assoc]
    · by_cases hle' : r'.1 ≤ (sIdx d hd H).1
      · have hle'' : r.1 + 1 ≤ s := hle'
        have hle : r.1 ≤ (sIdx d hd H).1 := by change r.1 ≤ s; omega
        have hrs : r.1 ≠ s := by omega
        rw [hfu_i_ne hrs, stepX_le hd u₁ w₁ H hr0 hle, hfu_k_ne hr0,
          stepX_le hd u₁ w₁ H hr'0 hle', segProd_succ hd H (Nat.zero_le r.1)]
        simp [mul_assoc]
      · have hnot' : ¬ r.1 + 1 ≤ s := hle'
        by_cases hrs : r.1 = s
        · have hle : r.1 ≤ (sIdx d hd H).1 := hrs.le
          rw [hfu_i_eq hrs, stepX_le hd u₁ w₁ H hr0 hle, hfu_k_ne hr0,
            stepX_gt hd u₁ w₁ H hr'0 hle']
          have hB1 : segProd d hd H (sIdx d hd H).1 (r.1 + 1) = qFun d hd H r.1 := by
            change segProd d hd H s (r.1 + 1) = _
            rw [← hrs, segProd_succ hd H le_rfl, segProd_self, one_mul]
          dsimp only [r']
          rw [hB1]
          simp [show (sIdx d hd H).1 = r.1 from hrs.symm, mul_assoc]
        · have hs_le : s ≤ r.1 := by omega
          have hnot : ¬ r.1 ≤ (sIdx d hd H).1 := fun h ↦ hrs (le_antisymm h hs_le)
          rw [hfu_i_ne hrs, stepX_gt hd u₁ w₁ H hr0 hnot, hfu_k_ne hr0,
            stepX_gt hd u₁ w₁ H hr'0 hle', segProd_succ hd H hs_le]
          dsimp only [s, sFin]
          simp [mul_assoc]
  · have hrd : r.1 + 1 = d := by omega
    have hr0 : r.1 ≠ 0 := by omega
    have hs_le : s ≤ r.1 := by have hs_lt : s < d := sFin.2; omega
    have hk_next : (α⁻¹ * β * α⁻¹) i = eC z₀ := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk_eq]
      change α⁻¹ (cycleVertex d hd α r.1) = cycleVertex d hd α z₀.1
      rw [inv_cycleVertex, hrd, cycleVertex_card hd hαc hαs, cycleVertex_zero]
    have hB : segProd d hd H s d = segProd d hd H s r.1 * qFun d hd H r.1 := by
      have hB' := segProd_succ hd H hs_le; rwa [hrd] at hB'
    have hmid : f_u i * (x (β (α⁻¹ i)))⁻¹ * f_u (β (α⁻¹ i)) * x ((α⁻¹ * β * α⁻¹) i) =
        (segProd d hd H s r.1)⁻¹ * (u₁ * paperConj u₁ w₁) * A⁻¹ := by
      rw [hk_eq, hk_next]
      dsimp only [eC, x]
      rw [stepX_zero hd u₁ w₁ H (rfl : z₀.1 = 0), hfu_k_ne hr0]
      by_cases hrs : r.1 = s
      · rw [hfu_i_eq hrs, stepX_le hd u₁ w₁ H hr0 hrs.le]
        dsimp only [A, s, sFin]
        simp [show (sIdx d hd H).1 = r.1 from hrs.symm, segProd_self, paperConj_def, mul_assoc]
      · have hnot : ¬ r.1 ≤ (sIdx d hd H).1 := fun h ↦ hrs (le_antisymm h hs_le)
        rw [hfu_i_ne hrs, stepX_gt hd u₁ w₁ H hr0 hnot]
        dsimp only [A, s, sFin]
        simp [paperConj_def, mul_assoc]
    rw [hmid, TreeAut.mul_apply, TreeAut.mul_apply]
    have hlen : (A⁻¹ v).length ≤ n := by simpa [TreeAut.length_apply] using hv
    rw [hn hlen, nextH]
    change (segProd d hd H s r.1)⁻¹ ((segProd d hd H s d * A) (A⁻¹ v)) = qFun d hd H r.1 v
    calc (segProd d hd H s r.1)⁻¹ ((segProd d hd H s d * A) (A⁻¹ v))
        = (segProd d hd H s r.1)⁻¹ (segProd d hd H s d (A (A⁻¹ v))) := by simp [TreeAut.mul_apply]
      _ = (segProd d hd H s r.1)⁻¹ (segProd d hd H s d v) := by simp
      _ = ((segProd d hd H s r.1)⁻¹ * segProd d hd H s d) v := by rw [TreeAut.mul_apply]
      _ = qFun d hd H r.1 v := by rw [hB, inv_mul_cancel_left]

private lemma approx_spec (d : ℕ) (hd : 2 ≤ d) :
    ∀ (n : ℕ) {H : TreeAut (Fin d)}, H ∈ (parityHom d).ker →
      ∀ ⦃w : List (Fin d)⦄, w.length ≤ n →
        (uApprox d hd n H * paperConj (uApprox d hd n H) (yApprox d hd n H)) w = H w := by
  intro n
  induction n with
  | zero =>
    intro H _ w hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hnil
    simp
  | succ n ih =>
    intro H hH w hw
    cases w with
    | nil => simp
    | cons z v =>
      have hv : v.length ≤ n := Nat.le_of_succ_le_succ hw
      let H' := nextH d hd H
      have hH' : H' ∈ (parityHom d).ker := nextH_mem_ker hd hH
      have hrec : ∀ ⦃u : List (Fin d)⦄, u.length ≤ n →
          (uApprox d hd n H' * paperConj (uApprox d hd n H') (yApprox d hd n H')) u = H' u :=
        fun u hu ↦ ih hH' hu
      let ρ := H.firstLevelPerm
      have hrecH : H = wreathPair (hSec H) ρ := (wreathPair_firstLevelPerm_inv H).symm
      have hρ_alt : ρ ∈ alternatingGroup (Fin d) :=
        ((mem_ker_parityHom_wreathPair_iff (f := hSec H) (σ := ρ)).mp (hrecH ▸ hH)).2
      let α := stepAlpha d hd ρ
      let β := stepBeta d hd ρ
      have hαβ : α * paperConj α β = ρ := stepAlpha_mul_paperConj hd hρ_alt
      let u₁ := uApprox d hd n H'
      let y₁ := yApprox d hd n H'
      let f_u : Fin d → TreeAut (Fin d) := fun i ↦ if i.1 + 1 = d then u₁ else 1
      have hu_eq : uApprox d hd (n + 1) H = wreathPair f_u α := rfl
      have hy_eq : yApprox d hd (n + 1) H = wreathPair (stepX d hd u₁ y₁ H) β := rfl
      have hprod : uApprox d hd (n + 1) H *
          paperConj (uApprox d hd (n + 1) H) (yApprox d hd (n + 1) H) =
          wreathPair
            (fun i ↦ f_u i * (stepX d hd u₁ y₁ H (β (α⁻¹ i)))⁻¹ *
              f_u (β (α⁻¹ i)) * stepX d hd u₁ y₁ H ((α⁻¹ * β * α⁻¹) i))
            ρ := by
        rw [hu_eq, hy_eq, wreathPair_conj, wreathPair_mul, wreathPair_eq_iff]
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, mul_assoc]
        · simpa [paperConj_def, mul_assoc] using hαβ
      rw [hprod, wreathPair_cons]
      conv_rhs => rw [hrecH, wreathPair_cons]
      congr 1
      let eQ := qEquiv d hd α β (stepAlpha_isCycle d hd _) (stepAlpha_support d hd _)
      let r := eQ.symm (ρ z)
      have hr : α (β⁻¹ (cycleVertex d hd α r.1)) = ρ z := eQ.apply_symm_apply (ρ z)
      have hcoord := approx_coord_eq hd u₁ y₁ H n hrec r hv
      dsimp only [f_u, α, β] at hcoord ⊢
      rw [hr] at hcoord
      exact hcoord

private noncomputable def uLimit (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) : TreeAut (Fin d) :=
  limitTreeAut (fun n ↦ uApprox d hd n H) (fun _ _ _ hmn hw ↦ (approx_coherent d hd H hmn hw).1)

private noncomputable def yLimit (d : ℕ) (hd : 2 ≤ d) (H : TreeAut (Fin d)) : TreeAut (Fin d) :=
  limitTreeAut (fun n ↦ yApprox d hd n H) (fun _ _ _ hmn hw ↦ (approx_coherent d hd H hmn hw).2)

private lemma uLimit_mul_paperConj_eq {d : ℕ} (hd : 2 ≤ d) {H : TreeAut (Fin d)}
    (hH : H ∈ (parityHom d).ker) :
    uLimit d hd H * paperConj (uLimit d hd H) (yLimit d hd H) = H := by
  ext1 w
  let n := w.length
  let u := uLimit d hd H
  let y := yLimit d hd H
  let u_n := uApprox d hd n H
  let y_n := yApprox d hd n H
  have hu : ∀ v : List (Fin d), v.length ≤ n → u v = u_n v :=
    fun _ hv ↦ limitTreeAut_eq_approx_of_le _ _ hv
  have hy : ∀ v : List (Fin d), v.length ≤ n → y v = y_n v :=
    fun _ hv ↦ limitTreeAut_eq_approx_of_le _ _ hv
  have hconj : ∀ v : List (Fin d), v.length ≤ n →
      paperConj u y v = paperConj u_n y_n v := by
    intro v hv
    simp only [paperConj_def]
    exact eq_mul_on_length_le (eq_mul_on_length_le (eq_inv_on_length_le hy) hu) hy v hv
  calc (u * paperConj u y) w = (u_n * paperConj u_n y_n) w :=
        eq_mul_on_length_le hu hconj w le_rfl
    _ = H w := approx_spec d hd n hH le_rfl

private lemma uLimit_eq_wreathPair {d : ℕ} (hd : 2 ≤ d) (H : TreeAut (Fin d)) :
    uLimit d hd H =
      wreathPair
        (fun i : Fin d ↦ if i.1 + 1 = d then uLimit d hd (nextH d hd H) else 1)
        (stepAlpha d hd H.firstLevelPerm) := by
  ext1 w
  cases w with
  | nil => simp
  | cons x v =>
    have h1 : uLimit d hd H (x :: v) = uApprox d hd (v.length + 1) H (x :: v) :=
      limitTreeAut_eq_approx_of_le _ _ (by simp)
    have h2 : uLimit d hd (nextH d hd H) v = uApprox d hd v.length (nextH d hd H) v :=
      limitTreeAut_eq_approx_of_le _ _ le_rfl
    rw [h1, uApprox, wreathPair_cons, wreathPair_cons]
    by_cases hx : (stepAlpha d hd H.firstLevelPerm x).1 + 1 = d <;> simp [hx, h2]

private lemma isSphericallyTransitive_uLimit {d : ℕ} (hd : 2 ≤ d) (H : TreeAut (Fin d)) :
    (uLimit d hd H).IsSphericallyTransitive := by
  let Hseq : ℕ → TreeAut (Fin d) := Nat.rec H (fun _ g ↦ nextH d hd g)
  let a : ℕ → TreeAut (Fin d) := fun k ↦ uLimit d hd (Hseq k)
  let σ : ℕ → Equiv.Perm (Fin d) := fun k ↦ stepAlpha d hd (Hseq k).firstLevelPerm
  have hσ : ∀ k, (σ k).IsCycle ∧ (σ k).support = Finset.univ :=
    fun k ↦ ⟨stepAlpha_isCycle d hd _, stepAlpha_support d hd _⟩
  have ha : ∀ k, a k = wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then a (k + 1) else 1) (σ k) :=
    fun k ↦ uLimit_eq_wreathPair hd (Hseq k)
  exact isSphericallyTransitive_of_spinal_fullCycle_seq hd a σ hσ ha

private lemma fullCycle_fin_two_eq_finRotate {σ : Equiv.Perm (Fin 2)}
    (hsupp : σ.support = Finset.univ) : σ = finRotate 2 := by
  have h0 : σ 0 ≠ 0 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 0)
  have h1 : σ 1 ≠ 1 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 1)
  have h0v : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have h1v : (σ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
  have hrot0 : (finRotate 2 0).1 = 1 := by decide
  have hrot1 : (finRotate 2 1).1 = 0 := by decide
  ext i
  fin_cases i
  · change (σ 0).1 = (finRotate 2 0).1; omega
  · change (σ 1).1 = (finRotate 2 1).1; omega

private lemma uLimit_fin_two_eq_addingMachine (H : TreeAut (Fin 2)) :
    uLimit 2 (by decide) H = addingMachine 2 := by
  refine eq_of_forall_vertexLabel_eq fun u ↦ ?_
  induction u generalizing H with
  | nil =>
    rw [vertexLabel_nil, vertexLabel_nil, uLimit_eq_wreathPair (by decide) H,
      firstLevelPerm_wreathPair, firstLevelPerm_addingMachine]
    exact fullCycle_fin_two_eq_finRotate (stepAlpha_support 2 (by decide) _)
  | cons x v ih =>
    have hα : stepAlpha 2 (by decide) H.firstLevelPerm = finRotate 2 :=
      fullCycle_fin_two_eq_finRotate (stepAlpha_support 2 (by decide) _)
    rw [uLimit_eq_wreathPair (by decide) H, hα, vertexLabel_wreathPair_cons,
      addingMachine_eq_wreathPair, vertexLabel_wreathPair_cons]
    by_cases hx : (finRotate 2 x).1 + 1 = 2
    · simp only [hx, ite_true]
      exact ih (nextH 2 (by decide) H)
    · simp only [hx, ite_false]

end RecursiveFactorization

/-! ### 3. Main Results: Theorem 5, Corollary 6, Remark 7, and Lemma 8 -/

section MainResults

/-- **Theorem 5** (`Theorem: (AutT)'=ker(P)`): every element of $\ker P$ is a product of two
spherically transitive automorphisms when $2 \le d$. -/
private lemma exists_mul_isSphericallyTransitive_of_mem_ker_parityHom {d : ℕ}
    {g : TreeAut (Fin d)} (hg : g ∈ (parityHom d).ker) :
    ∃ u v : TreeAut (Fin d), u.IsSphericallyTransitive ∧ v.IsSphericallyTransitive ∧ g = u * v := by
  by_cases hd : 2 ≤ d
  · refine ⟨uLimit d hd g, paperConj (uLimit d hd g) (yLimit d hd g),
      isSphericallyTransitive_uLimit hd g, ?_, (uLimit_mul_paperConj_eq hd hg).symm⟩
    have hconj : paperConj (uLimit d hd g) (yLimit d hd g) =
        (yLimit d hd g)⁻¹ * uLimit d hd g * ((yLimit d hd g)⁻¹)⁻¹ := by
      simp [paperConj_def]
    rw [hconj]
    exact (isSphericallyTransitive_uLimit hd g).conj _
  · have hd1 : d ≤ 1 := by omega
    have := subsingleton_treeAut_of_le_one hd1
    refine ⟨1, 1, isSphericallyTransitive_one_of_le_one hd1,
      isSphericallyTransitive_one_of_le_one hd1, Subsingleton.elim _ _⟩

/-- **Theorem 5** (`Theorem: (AutT)'=ker(P)`): the derived subgroup
$(\mathrm{Aut}\,\mathcal{T}_d)'$ equals $\ker P$. -/
theorem commutator_eq_ker_parityHom (d : ℕ) :
    commutator (TreeAut (Fin d)) = (parityHom d).ker := by
  refine le_antisymm (commutator_le_ker_parityHom d) fun g hg ↦ ?_
  by_cases hd1 : 1 ≤ d
  · obtain ⟨u, v, hu, hv, rfl⟩ := exists_mul_isSphericallyTransitive_of_mem_ker_parityHom hg
    exact mem_commutator_of_mul_isSphericallyTransitive hd1 rfl hu hv
  · have hd0 : d ≤ 1 := by omega
    have := subsingleton_treeAut_of_le_one hd0
    rw [Subsingleton.elim g 1]
    exact Subgroup.one_mem _

/-- **Theorem 5**: every element of $(\mathrm{Aut}\,\mathcal{T}_d)'$ is a product of two
spherically transitive automorphisms. -/
theorem exists_mul_isSphericallyTransitive_of_mem_commutator {d : ℕ} {g : TreeAut (Fin d)}
    (hg : g ∈ commutator (TreeAut (Fin d))) :
    ∃ u v : TreeAut (Fin d), u.IsSphericallyTransitive ∧ v.IsSphericallyTransitive ∧ g = u * v :=
  exists_mul_isSphericallyTransitive_of_mem_ker_parityHom (commutator_le_ker_parityHom d hg)

/-- **Theorem 5**: every element of $(\mathrm{Aut}\,\mathcal{T}_d)'$ is a single commutator
`paperComm a b`. -/
theorem exists_paperComm_of_mem_commutator {d : ℕ} {g : TreeAut (Fin d)}
    (hg : g ∈ commutator (TreeAut (Fin d))) :
    ∃ a b : TreeAut (Fin d), g = paperComm a b := by
  by_cases hd1 : 1 ≤ d
  · obtain ⟨u, v, hu, hv, hmul⟩ := exists_mul_isSphericallyTransitive_of_mem_commutator hg
    obtain ⟨a, b, rfl⟩ :=
      exists_paperComm_addingMachine_of_mul_isSphericallyTransitive hd1 hmul hu hv
    exact ⟨paperConj (addingMachine d) a, b, rfl⟩
  · have hd0 : d ≤ 1 := by omega
    have := subsingleton_treeAut_of_le_one hd0
    exact ⟨1, 1, Subsingleton.elim _ _⟩

/-- Characterization of $(\mathrm{Aut}\,\mathcal{T}_d)'$ as products of two spherically
transitive automorphisms. -/
theorem mem_commutator_iff_exists_mul_isSphericallyTransitive {d : ℕ} {g : TreeAut (Fin d)} :
    g ∈ commutator (TreeAut (Fin d)) ↔
      ∃ u v : TreeAut (Fin d),
        u.IsSphericallyTransitive ∧ v.IsSphericallyTransitive ∧ g = u * v := by
  refine ⟨exists_mul_isSphericallyTransitive_of_mem_commutator, ?_⟩
  rintro ⟨u, v, hu, hv, rfl⟩
  by_cases hd1 : 1 ≤ d
  · exact mem_commutator_of_mul_isSphericallyTransitive hd1 rfl hu hv
  · have hd0 : d ≤ 1 := by omega
    have := subsingleton_treeAut_of_le_one hd0
    rw [Subsingleton.elim (u * v) 1]
    exact Subgroup.one_mem _

/-- Characterization of $(\mathrm{Aut}\,\mathcal{T}_d)'$ as commutators of the form
$[t^a, b]$ where $t = \mathrm{addingMachine}\;d$. -/
theorem mem_commutator_iff_exists_paperComm_addingMachine {d : ℕ} {g : TreeAut (Fin d)} :
    g ∈ commutator (TreeAut (Fin d)) ↔
      ∃ a b : TreeAut (Fin d), g = paperComm (paperConj (addingMachine d) a) b := by
  constructor
  · intro hg
    by_cases hd1 : 1 ≤ d
    · obtain ⟨u, v, hu, hv, hmul⟩ := exists_mul_isSphericallyTransitive_of_mem_commutator hg
      exact exists_paperComm_addingMachine_of_mul_isSphericallyTransitive hd1 hmul hu hv
    · have hd0 : d ≤ 1 := by omega
      have := subsingleton_treeAut_of_le_one hd0
      exact ⟨1, 1, Subsingleton.elim _ _⟩
  · rintro ⟨a, b, rfl⟩
    exact paperComm_mem_commutator _ _

/-- **Corollary 6** (binary tree): every element of $(\mathrm{Aut}\,\mathcal{T}_2)'$ is a
commutator of the form $[t^{-1}, h]$, where $t = \mathrm{addingMachine}\;2$ and
$h \in \mathrm{Aut}\,\mathcal{T}_2$. -/
theorem exists_paperComm_addingMachine_inv_of_mem_commutator {g : TreeAut (Fin 2)}
    (hg : g ∈ commutator (TreeAut (Fin 2))) :
    ∃ h : TreeAut (Fin 2), g = paperComm (addingMachine 2)⁻¹ h := by
  have hg_ker : g ∈ (parityHom 2).ker := commutator_le_ker_parityHom 2 hg
  let y := yLimit 2 (by decide) g
  have hmul : addingMachine 2 * paperConj (addingMachine 2) y = g := by
    simpa [uLimit_fin_two_eq_addingMachine g, y] using uLimit_mul_paperConj_eq (by decide) hg_ker
  obtain ⟨z, hz⟩ := exists_paperConj_inv_eq_self (addingMachine 2)
  refine ⟨z * y, ?_⟩
  have hzy : y⁻¹ * z⁻¹ * (addingMachine 2)⁻¹ * z * y = y⁻¹ * addingMachine 2 * y := by
    calc y⁻¹ * z⁻¹ * (addingMachine 2)⁻¹ * z * y
        = y⁻¹ * (z⁻¹ * (addingMachine 2)⁻¹ * z) * y := by simp [mul_assoc]
      _ = y⁻¹ * paperConj (addingMachine 2)⁻¹ z * y := by rw [paperConj_def]
      _ = y⁻¹ * addingMachine 2 * y := by rw [hz]
  calc g = addingMachine 2 * paperConj (addingMachine 2) y := hmul.symm
    _ = addingMachine 2 * (y⁻¹ * addingMachine 2 * y) := by rw [paperConj_def]
    _ = addingMachine 2 * (y⁻¹ * z⁻¹ * (addingMachine 2)⁻¹ * z * y) := by rw [hzy]
    _ = paperComm (addingMachine 2)⁻¹ (z * y) := by
      simp [paperComm_def, mul_inv_rev, mul_assoc]

/-- **Remark 7** (`Remark: Description of AutT'`): recursive wreath-product characterization
$(g_1, \dots, g_d)\sigma \in (\mathrm{Aut}\,\mathcal{T}_d)' \iff
g_1 \cdots g_d \in (\mathrm{Aut}\,\mathcal{T}_d)' \land \sigma \in \mathrm{Alt}(d)$. -/
theorem mem_commutator_wreathPair_iff {d : ℕ} {f : Fin d → TreeAut (Fin d)}
    {σ : Equiv.Perm (Fin d)} :
    wreathPair f σ ∈ commutator (TreeAut (Fin d)) ↔
      (List.ofFn f).prod ∈ commutator (TreeAut (Fin d)) ∧ σ ∈ alternatingGroup (Fin d) := by
  rw [commutator_eq_ker_parityHom, mem_ker_parityHom_wreathPair_iff]

open scoped Pointwise in
/-- **Remark 7** (`Remark: Description of AutT'`):
$(\mathrm{Aut}\,\mathcal{T}_d)' = ((\mathrm{Aut}\,\mathcal{T}_d)' \cap \mathrm{St}(1)) \cdot
\mathrm{Alt}(d)$. -/
theorem commutator_eq_inter_st1_mul_alt (d : ℕ) :
    (commutator (TreeAut (Fin d)) : Set (TreeAut (Fin d))) =
      ((commutator (TreeAut (Fin d)) ⊓ TreeAut.levelStabilizer ⊤ 1 :
        Subgroup (TreeAut (Fin d))) : Set (TreeAut (Fin d))) *
        ((alternatingGroup (Fin d)).map (rootedPermHom (X := Fin d)) :
          Set (TreeAut (Fin d))) := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_mul, Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · intro hg
    let f : Fin d → TreeAut (Fin d) := fun y ↦ g.restrictLetter (g.firstLevelPerm.symm y)
    let σ : Equiv.Perm (Fin d) := g.firstLevelPerm
    have hg_eq : wreathPair f σ = g := wreathPair_firstLevelPerm_inv g
    obtain ⟨hf, hσ⟩ := mem_commutator_wreathPair_iff.mp (hg_eq.symm ▸ hg)
    refine ⟨wreathPair f 1, ⟨?_, ?_⟩, rootedPermHom σ, ⟨σ, hσ, rfl⟩, ?_⟩
    · exact mem_commutator_wreathPair_iff.mpr ⟨hf, Subgroup.one_mem _⟩
    · exact (TreeAut.mem_levelStabilizer_one_iff).mpr
        ⟨Subgroup.mem_top _, firstLevelPerm_wreathPair f 1⟩
    · rw [← wreathPair_eq_section_mul_rootedPerm, hg_eq]
  · rintro ⟨v, ⟨hv, _⟩, _, ⟨σ, hσ, rfl⟩, rfl⟩
    refine Subgroup.mul_mem _ hv ?_
    rw [rootedPermHom_apply]
    refine mem_commutator_wreathPair_iff.mpr ⟨?_, hσ⟩
    have hprod : (List.ofFn (1 : Fin d → TreeAut (Fin d))).prod = 1 :=
      List.prod_eq_one fun x hx ↦ by
        rw [List.mem_ofFn] at hx
        obtain ⟨_, rfl⟩ := hx
        rfl
    rw [hprod]
    exact Subgroup.one_mem _

/-- Quotient isomorphism
$\mathrm{Aut}\,\mathcal{T}_d / (\mathrm{Aut}\,\mathcal{T}_d)' \simeq^*
\mathbb{Z}_2^{\mathbb{N}_0}$ for $2 \le d$. -/
noncomputable def quotientCommutatorEquiv {d : ℕ} (hd : 2 ≤ d) :
    TreeAut (Fin d) ⧸ commutator (TreeAut (Fin d)) ≃* (ℕ → Multiplicative (ZMod 2)) :=
  (QuotientGroup.quotientMulEquivOfEq (commutator_eq_ker_parityHom d)).trans
    (quotientKerParityHomEquiv hd)

/-- **Lemma 8** (`Lemma: coset contains elements of order two`): for $d \ge 3$, every left coset
of $(\mathrm{Aut}\,\mathcal{T}_d)'$ in $\mathrm{Aut}\,\mathcal{T}_d$ contains an element of
order $2$. -/
theorem exists_orderOf_two_in_coset_commutator {d : ℕ} (hd : 3 ≤ d) (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), orderOf a = 2 ∧ a⁻¹ * g ∈ commutator (TreeAut (Fin d)) := by
  simpa [commutator_eq_ker_parityHom d] using exists_orderOf_two_in_coset_ker_parityHom hd g

/-- **Lemma 8** (right-coset form): for $d \ge 3$, every right coset of
$(\mathrm{Aut}\,\mathcal{T}_d)'$ in $\mathrm{Aut}\,\mathcal{T}_d$ contains an element of
order $2$. -/
theorem exists_orderOf_two_mul_inv_mem_commutator {d : ℕ} (hd : 3 ≤ d) (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), orderOf a = 2 ∧ g * a⁻¹ ∈ commutator (TreeAut (Fin d)) := by
  simpa [commutator_eq_ker_parityHom d] using exists_orderOf_two_mul_inv_mem_ker_parityHom hd g

/-- **Lemma 8** (explicit $a^2 = 1 \land a \ne 1$ form): for $d \ge 3$ and every
$g \in \mathrm{Aut}\,\mathcal{T}_d$, there exists $a$ with $a^2 = 1$, $a \ne 1$, and
$g a^{-1} \in (\mathrm{Aut}\,\mathcal{T}_d)'$. -/
theorem exists_sq_eq_one_ne_one_in_coset_commutator {d : ℕ} (hd : 3 ≤ d)
    (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), a ^ 2 = 1 ∧ a ≠ 1 ∧ g * a⁻¹ ∈ commutator (TreeAut (Fin d)) := by
  simpa [commutator_eq_ker_parityHom d] using exists_sq_eq_one_ne_one_in_coset_ker_parityHom hd g

/-- Formalization-note witness for the proof of Theorem 5 (`survey.tex` lines 350–358):
1. With `d = 3` and `σ = 1`, `α = finRotate 3` and `β = swap 0 1` satisfy `α * α^β = 1`, yet
   `(α⁻¹ * β * α⁻¹) 0 ≠ (β * α⁻¹) (α⁻¹ 0)`.
2. Substituting `k_{α⁻¹(i)}` into line 358's formula for `u * u^y` differs from the actual
   `u * paperConj u y` even when `σ = 1` (even ignoring the omitted root permutation).
3. For general `α, β` (e.g., `β = 1`), `u * paperConj u y` has nontrivial first-level
   permutation `α * α^β ≠ 1`, refuting line 358's omission of `σ` on the RHS. -/
theorem counterexample_theorem5_proof :
    (∃ α β : Equiv.Perm (Fin 3), ∃ i : Fin 3,
      α.IsCycle ∧ α.support = Finset.univ ∧ α * paperConj α β = 1 ∧
      (α⁻¹ * β * α⁻¹) i ≠ (β * α⁻¹) (α⁻¹ i)) ∧
    (∃ α β : Equiv.Perm (Fin 3), ∃ u₁ : TreeAut (Fin 3), ∃ x : Fin 3 → TreeAut (Fin 3),
      α.IsCycle ∧ α.support = Finset.univ ∧ α * paperConj α β = 1 ∧
      let u : TreeAut (Fin 3) := wreathPair (fun i ↦ if i.1 + 1 = 3 then u₁ else 1) α
      let y : TreeAut (Fin 3) := wreathPair x β
      let k : Fin 3 → Fin 3 := fun i ↦ (β * α⁻¹) i
      let δ : Fin 3 → ℕ := fun i ↦ if i.1 + 1 = 3 then 1 else 0
      let rhs358 : TreeAut (Fin 3) :=
        wreathPair (fun i ↦ (if i.1 + 1 = 3 then u₁ else 1) *
          (x (k i))⁻¹ * u₁ ^ δ (k i) * x (k (α⁻¹ i))) 1
      u * paperConj u y ≠ rhs358) ∧
    (∃ α β : Equiv.Perm (Fin 3),
      α.IsCycle ∧ α.support = Finset.univ ∧
      let u : TreeAut (Fin 3) := wreathPair (1 : Fin 3 → TreeAut (Fin 3)) α
      let y : TreeAut (Fin 3) := wreathPair (1 : Fin 3 → TreeAut (Fin 3)) β
      (u * paperConj u y).firstLevelPerm ≠ 1) := by
  let i₀ : Fin 3 := 0
  let i₁ : Fin 3 := 1
  let i₂ : Fin 3 := 2
  let α : Equiv.Perm (Fin 3) := finRotate 3
  let β : Equiv.Perm (Fin 3) := Equiv.swap i₀ i₁
  have hαc : α.IsCycle := isCycle_finRotate_of_le (by decide : 2 ≤ 3)
  have hαs : α.support = Finset.univ := support_finRotate_of_le (by decide : 2 ≤ 3)
  have hσ : α * paperConj α β = 1 := by
    rw [paperConj_def]
    ext j; fin_cases j <;> decide
  refine ⟨⟨α, β, i₀, hαc, hαs, hσ, by decide⟩, ?_, ?_⟩
  · let a : TreeAut (Fin 3) := rootedPermHom (Equiv.swap i₀ i₁)
    let x : Fin 3 → TreeAut (Fin 3) := fun i ↦ if i = i₀ then a else 1
    refine ⟨α, β, 1, x, hαc, hαs, hσ, fun heq ↦ ?_⟩
    dsimp only at heq
    rw [wreathPair_conj, wreathPair_mul] at heq
    have hc0 := congrFun (wreathPair_eq_iff.mp heq).1 i₀
    have hβα0 : β (α⁻¹ i₀) = i₂ := by decide
    have hα2 : α⁻¹ i₂ = i₁ := by decide
    have hβαα0 : β (α⁻¹ (α⁻¹ i₀)) = i₀ := by decide
    have hi2_0 : i₂ ≠ i₀ := by decide
    have hi1_0 : i₁ ≠ i₀ := by decide
    simp only [ite_self, one_pow, one_mul, mul_one, Equiv.Perm.mul_apply] at hc0
    rw [hβα0, hα2, hβαα0] at hc0
    simp only [x, hi2_0, ↓reduceIte, hi1_0, inv_one, one_mul] at hc0
    have h01 : (Equiv.swap i₀ i₁) i₀ = i₀ := by
      have := congrArg (fun g : TreeAut (Fin 3) ↦ g.firstLevelPerm i₀) hc0.symm
      simpa [a] using this
    exact absurd h01 (by decide)
  · refine ⟨α, 1, hαc, hαs, fun heq ↦ ?_⟩
    have hperm : (wreathPair (1 : Fin 3 → TreeAut (Fin 3)) α *
        paperConj (wreathPair (1 : Fin 3 → TreeAut (Fin 3)) α)
          (wreathPair (1 : Fin 3 → TreeAut (Fin 3)) 1)).firstLevelPerm =
        α * α := by
      simp [paperConj_def, wreathPair_mul]
    rw [hperm] at heq
    exact absurd (congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ i₀) heq) (by decide)

end MainResults

end Papers.arxiv_2402_08501
