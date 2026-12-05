module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Jorge Neves, Eliseo
   Sarmiento, "The minimum distance of a parameterized code over an even cycle",
   arXiv:2403.05445, https://arxiv.org/abs/2403.05445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05445.EvenCycleSetup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Torus Zero Counts for Linear Forms over an Even Cycle

Formalizes the zero-counting results from Section 3 of *The minimum distance of a parameterized code
over an even cycle* (`arXiv:2403.05445`):
the upper bound and equality witness for incomplete linear forms (Proposition 3.2), the exact
zero-count formula along a path (Lemma 3.3), and the sharp upper bound and characterization of
equality for complete linear forms (Proposition 3.4).

## Main declarations

* `Papers.«arxiv-2403.05445».card_linear_fiber_eq`:
  exact counting identity for `G y + H y * t = 0` over `(y, t) : α × Fqˣ`.
* `Papers.«arxiv-2403.05445».torusZeroCount_incompleteLinearForm_le`,
  `Papers.«arxiv-2403.05445».card_zeroSet_incompleteLinearForm_le`,
  `Papers.«arxiv-2403.05445».card_zeroSet_X_zero_sub_X_one`:
  incomplete linear form zero bound $\lvert Z(F) \cap X\rvert \le (q - 1)^{2k - 3}$ and equality
  at $t_1 - t_2$.
* `Papers.«arxiv-2403.05445».pathPoly`, `Papers.«arxiv-2403.05445».pathPolyAmbient`,
  `Papers.«arxiv-2403.05445».torusZeroCount_pathPoly_eq`:
  exact zero count of a nonzero-coefficient path polynomial $\sum_{i=1}^{r-1} \beta_i x_i x_{i+1}$
  for $2 \le r \le 2k$.
* `Papers.«arxiv-2403.05445».completeLinearNumer_dvd`,
  `Papers.«arxiv-2403.05445».torusZeroCount_completeLinearForm_le_and_eq_iff`,
  `Papers.«arxiv-2403.05445».card_zeroSet_completeLinearForm_le_and_eq_iff`:
  sharp bound and equality characterization for complete linear forms.

## Source correspondence

* `main.tex` (`arXiv:2403.05445`):
  * `\label{prop: zeros of incomplete linear form}`:
    `torusZeroCount_incompleteLinearForm_le`, `card_zeroSet_incompleteLinearForm_le`,
    `card_zeroSet_X_zero_sub_X_one`.
  * `\label{lemma: zeros of path}`: `pathPoly`, `pathPolyAmbient`,
    `torusZeroCount_pathPoly_eq`.
  * `\label{prop: zeros of a complete linear form}`:
    `torusZeroCount_completeLinearForm_le_and_eq_iff`,
    `card_zeroSet_completeLinearForm_le_and_eq_iff`.
-/

public section

namespace Papers.arxiv_2403_05445

/-! ### 1. General fiber-counting and coordinate-lifting lemmas -/

section FiberCounting

/-- Exact additive counting identity for zeros `(y, t) : α × Fqˣ` of `G y + H y * t = 0`:
`N_sum + N_G + N_H = q * N₀ + |α|`, where `N_G`, `N_H`, and `N₀` count zeros on `α` of `G`, `H`,
and both `G` and `H`. -/
theorem card_linear_fiber_eq (Fq : Type*) [Field Fq] [Fintype Fq] {α : Type*} [Fintype α]
    (G H : α → Fq) :
    Nat.card {p : α × Fqˣ // G p.1 + H p.1 * (p.2 : Fq) = 0} +
        Nat.card {y : α // G y = 0} + Nat.card {y : α // H y = 0} =
      Fintype.card Fq * Nat.card {y : α // G y = 0 ∧ H y = 0} + Fintype.card α := by
  classical
  let s : Finset α := Finset.univ
  have hsum_card :
      Nat.card {p : α × Fqˣ // G p.1 + H p.1 * (p.2 : Fq) = 0} =
        ∑ y ∈ s, (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun a b _ _ h ↦ ?_)
      (fun ⟨y, t⟩ hyt ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [s, hp]
    · exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hyt
      exact ⟨(y, t), by simp [hyt], rfl⟩
  have hG_card :
      Nat.card {y : α // G y = 0} = ∑ y ∈ s, if G y = 0 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hH_card :
      Nat.card {y : α // H y = 0} = ∑ y ∈ s, if H y = 0 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hGH_card :
      Nat.card {y : α // G y = 0 ∧ H y = 0} =
        ∑ y ∈ s, if G y = 0 ∧ H y = 0 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hpt (y : α) :
      (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0).card +
          (if G y = 0 then 1 else 0) + (if H y = 0 then 1 else 0) =
        Fintype.card Fq * (if G y = 0 ∧ H y = 0 then 1 else 0) + 1 := by
    have hq_pos : 0 < Fintype.card Fq := Fintype.card_pos
    by_cases hG : G y = 0 <;> by_cases hH : H y = 0
    · have hfilt : (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0) = Finset.univ := by
        ext t; simp [hG, hH]
      rw [hfilt, Finset.card_univ, Fintype.card_units]
      simp [hG, hH]; omega
    · have hfilt : (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0) = ∅ := by
        ext t; simp [hG, hH]
      rw [hfilt, Finset.card_empty]
      simp [hG, hH]
    · have hfilt : (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0) = ∅ := by
        ext t; simp [hG, hH]
      rw [hfilt, Finset.card_empty]
      simp [hG, hH]
    · let t₀ : Fqˣ := Units.mk0 (-(G y) / H y) (div_ne_zero (neg_ne_zero.mpr hG) hH)
      have hfilt : (Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0) = {t₀} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Units.ext_iff, Units.val_mk0, t₀]
        constructor
        · intro h
          have hmul : H y * (t : Fq) = -(G y) := eq_neg_of_add_eq_zero_right h
          exact eq_div_of_mul_eq hH ((mul_comm (t : Fq) (H y)).trans hmul)
        · intro h
          rw [h, mul_div_cancel₀ _ hH, add_neg_cancel]
      rw [hfilt, Finset.card_singleton]
      simp [hG, hH]
  rw [hsum_card, hG_card, hH_card, hGH_card, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  calc ∑ y ∈ s,
        ((Finset.univ.filter fun t : Fqˣ ↦ G y + H y * (t : Fq) = 0).card +
          (if G y = 0 then 1 else 0) + (if H y = 0 then 1 else 0))
      = ∑ y ∈ s, (Fintype.card Fq * (if G y = 0 ∧ H y = 0 then 1 else 0) + 1) :=
        Finset.sum_congr rfl fun y _ ↦ hpt y
    _ = (∑ y ∈ s, Fintype.card Fq * (if G y = 0 ∧ H y = 0 then 1 else 0)) + ∑ _y ∈ s, 1 :=
        Finset.sum_add_distrib
    _ = (∑ y ∈ s, Fintype.card Fq * (if G y = 0 ∧ H y = 0 then 1 else 0)) + Fintype.card α := by
        simp [s]

/-- Adding unused variables via `Fin.castLE` multiplies `torusZeroCount` by `(q - 1)^(n - r)`. -/
theorem torusZeroCount_rename_castLE (Fq : Type*) [Field Fq] [Fintype Fq] {r n : ℕ}
    (hle : r ≤ n) (fs : List (MvPolynomial (Fin r) Fq)) :
    torusZeroCount Fq (fs.map (MvPolynomial.rename (Fin.castLE hle))) =
      torusZeroCount Fq fs * (Fintype.card Fq - 1) ^ (n - r) := by
  classical
  let e : (Fin n → Fqˣ) ≃ (Fin r → Fqˣ) × ({i : Fin n // r ≤ i.1} → Fqˣ) :=
    { toFun := fun x ↦ ⟨fun j ↦ x (Fin.castLE hle j), fun j ↦ x j.1⟩
      invFun := fun p i ↦
        if hi : i.1 < r then p.1 ⟨i.1, hi⟩ else p.2 ⟨i, Nat.le_of_not_lt hi⟩
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : i.1 < r
        · simp [hi]
        · simp [hi]
      right_inv := fun p ↦ Prod.ext
        (funext fun j ↦ by simp)
        (funext fun j ↦ by
          have hj : ¬ j.1.1 < r := Nat.not_lt.mpr j.2
          simp [hj]) }
  have heval (f : MvPolynomial (Fin r) Fq) (x : Fin n → Fqˣ) :
      MvPolynomial.eval (fun i ↦ (x i : Fq)) (MvPolynomial.rename (Fin.castLE hle) f) =
        MvPolynomial.eval (fun j ↦ ((e x).1 j : Fq)) f := by
    rw [MvPolynomial.eval_rename]
    rfl
  let esub :
      {x : Fin n → Fqˣ //
        ∀ g ∈ fs.map (MvPolynomial.rename (Fin.castLE hle)),
          MvPolynomial.eval (fun i ↦ (x i : Fq)) g = 0} ≃
      {y : Fin r → Fqˣ // ∀ f ∈ fs, MvPolynomial.eval (fun j ↦ (y j : Fq)) f = 0} ×
        ({i : Fin n // r ≤ i.1} → Fqˣ) :=
    { toFun := fun x ↦ ⟨⟨(e x.1).1, fun f hf ↦ by
        rw [← heval f x.1]
        exact x.2 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)⟩, (e x.1).2⟩
      invFun := fun p ↦ ⟨e.symm ⟨p.1.1, p.2⟩, fun g hg ↦ by
        rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
        rw [heval f]
        simp only [Equiv.apply_symm_apply]
        exact p.1.2 f hf⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext <| funext fun j ↦
          congrFun (congrArg Prod.fst (e.apply_symm_apply ⟨p.1.1, p.2⟩)) j)
        (funext fun j ↦
          congrFun (congrArg Prod.snd (e.apply_symm_apply ⟨p.1.1, p.2⟩)) j) }
  have hcard : Fintype.card {i : Fin n // r ≤ i.1} = n - r := by
    have hset : (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1) =
        Finset.image (fun j : Fin (n - r) ↦ ⟨r + j.1, by omega⟩) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1 - r, by omega⟩, Fin.ext (show r + (i.1 - r) = i.1 by omega)⟩
      · rintro ⟨j, rfl⟩
        exact Nat.le_add_right r j.1
    rw [Fintype.card_subtype, hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
  rw [torusZeroCount_def, torusZeroCount_def, Nat.card_congr esub, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  congr 1
  rw [Nat.card_eq_fintype_card, hcard]

theorem torusZeroCount_rename_castSucc (Fq : Type*) [Field Fq] [Fintype Fq] {m : ℕ}
    (fs : List (MvPolynomial (Fin m) Fq)) :
    torusZeroCount Fq (fs.map (MvPolynomial.rename Fin.castSucc)) =
      torusZeroCount Fq fs * (Fintype.card Fq - 1) := by
  have h : (Fin.castSucc : Fin m → Fin (m + 1)) = Fin.castLE (Nat.le_succ m) := rfl
  rw [h, torusZeroCount_rename_castLE Fq (Nat.le_succ m) fs,
    show m.succ - m = 1 by omega, pow_one]

end FiberCounting

/-! ### 2. Incomplete linear forms (Proposition 3.2) -/

section IncompleteLinearForm

private lemma exists_nonzero_followed_by_zero {k : ℕ} (hk : 2 ≤ k) {Fq : Type*} [Field Fq]
    (α : Fin (2 * k) → Fq) (hne : ∃ i, α i ≠ 0) (hz : ∃ i, α i = 0) :
    ∃ i : Fin (2 * k), α i ≠ 0 ∧ α (evenCycleNext hk i) = 0 := by
  classical
  obtain ⟨r₁, hr₁⟩ := hne
  obtain ⟨r₀, hr₀⟩ := hz
  let iterNext : ℕ → Fin (2 * k) := fun n ↦ (evenCycleNext hk)^[n] r₁
  have hiter_val (n : ℕ) : (iterNext n).1 = (r₁.1 + n) % (2 * k) := by
    induction n with
    | zero => simp [iterNext, Nat.mod_eq_of_lt r₁.2]
    | succ n ih =>
      rw [show iterNext (n + 1) = evenCycleNext hk (iterNext n) from
        Function.iterate_succ_apply' (evenCycleNext hk) n r₁, evenCycleNext_def]
      change ((iterNext n).1 + 1) % (2 * k) = (r₁.1 + (n + 1)) % (2 * k)
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hex : ∃ n : ℕ, α (iterNext n) = 0 := by
    let d := (r₀.1 + 2 * k - r₁.1) % (2 * k)
    refine ⟨d, ?_⟩
    have hd : iterNext d = r₀ := by
      apply Fin.ext
      rw [hiter_val d, Nat.add_mod_mod]
      have h1 := r₁.2
      have h2 := r₀.2
      have hmod : (r₁.1 + (r₀.1 + 2 * k - r₁.1)) % (2 * k) = r₀.1 := by
        rw [show r₁.1 + (r₀.1 + 2 * k - r₁.1) = r₀.1 + 2 * k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      exact hmod
    rw [hd]
    exact hr₀
  let n₀ := Nat.find hex
  have hn₀_spec : α (iterNext n₀) = 0 := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have h0' : n₀ = 0 := by omega
    rw [h0'] at hn₀_spec
    exact hr₁ hn₀_spec
  refine ⟨iterNext (n₀ - 1), Nat.find_min hex (by omega), ?_⟩
  rw [show evenCycleNext hk (iterNext (n₀ - 1)) = iterNext n₀ by
    have : n₀ = (n₀ - 1) + 1 := by omega
    conv_rhs => rw [this]
    exact (Function.iterate_succ_apply' (evenCycleNext hk) (n₀ - 1) r₁).symm]
  exact hn₀_spec

/-- Torus zero-count bound for incomplete linear forms: if $F = \sum \alpha_i t_i$ is nonzero
with at least one vanishing coefficient, then $\mathbf{z}(f) \le (q - 1)^{2k - 1}$. -/
theorem torusZeroCount_incompleteLinearForm_le (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) (α : Fin (2 * k) → Fq)
    (hne : ∃ i, α i ≠ 0) (hz : ∃ i, α i = 0) :
    let F : MvPolynomial (Fin (2 * k)) Fq := ∑ i : Fin (2 * k), α i • MvPolynomial.X i
    torusZeroCount Fq [evenCyclePullback Fq k hk F] ≤ (Fintype.card Fq - 1) ^ (2 * k - 1) := by
  classical
  intro F
  obtain ⟨i, hi_ne, hv_zero⟩ := exists_nonzero_followed_by_zero hk α hne hz
  let v := evenCycleNext hk i
  have hvi : v ≠ i := evenCycleNext_ne_self hk i
  let g : (Fin (2 * k) → Fqˣ) → Fq := fun x ↦
    ∑ j ∈ Finset.univ.erase i,
      α j * ((if j = v then 1 else (x j : Fq)) *
        (if evenCycleNext hk j = v then 1 else (x (evenCycleNext hk j) : Fq)))
  have heval_decomp (x : Fin (2 * k) → Fqˣ) :
      MvPolynomial.eval (fun r ↦ (x r : Fq)) (evenCyclePullback Fq k hk F) =
        g x + (α i * (x i : Fq)) * (x v : Fq) := by
    rw [eval_evenCyclePullback]
    simp only [F, map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i, α j * ((x j : Fq) * (x (evenCycleNext hk j) : Fq)) = g x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnext_ne_v : evenCycleNext hk j ≠ v := fun h ↦ hj_ne_i (evenCycleNext_injective hk h)
      by_cases hjv : j = v
      · simp only [hjv, ↓reduceIte]
        rw [hv_zero, zero_mul, zero_mul]
      · simp [hjv, hnext_ne_v]
    rw [hsum_eq, add_comm, mul_assoc]
  have hcard_other :
      Nat.card ({r : Fin (2 * k) // r ≠ v} → Fqˣ) = (Fintype.card Fq - 1) ^ (2 * k - 1) := by
    have hc : Fintype.card {r : Fin (2 * k) // r ≠ v} = 2 * k - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units, hc]
  let injMap :
      {x : Fin (2 * k) → Fqˣ //
        MvPolynomial.eval (fun r ↦ (x r : Fq)) (evenCyclePullback Fq k hk F) = 0} →
      ({r : Fin (2 * k) // r ≠ v} → Fqˣ) :=
    fun x r ↦ x.1 r.1
  have hinj : Function.Injective injMap := by
    intro x y hxy
    apply Subtype.ext
    funext r
    by_cases hr : r = v
    · subst hr
      have hgx : g x.1 = g y.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        · split_ifs with hj
          · rfl
          · exact congrArg (fun u : Fqˣ ↦ (u : Fq)) (congrFun hxy ⟨j, hj⟩)
        · split_ifs with hj
          · rfl
          · exact congrArg (fun u : Fqˣ ↦ (u : Fq)) (congrFun hxy ⟨evenCycleNext hk j, hj⟩)
      have hxi : x.1 i = y.1 i := congrFun hxy ⟨i, hvi.symm⟩
      have hx0 := x.2
      have hy0 := y.2
      rw [heval_decomp x.1] at hx0
      rw [heval_decomp y.1, ← hgx, ← hxi] at hy0
      have hdiff : (α i * (x.1 i : Fq)) * ((x.1 v : Fq) - (y.1 v : Fq)) = 0 := by
        calc (α i * (x.1 i : Fq)) * ((x.1 v : Fq) - (y.1 v : Fq))
            = (g x.1 + (α i * (x.1 i : Fq)) * (x.1 v : Fq)) -
                (g x.1 + (α i * (x.1 i : Fq)) * (y.1 v : Fq)) := by ring
          _ = 0 := by rw [hx0, hy0, sub_self]
      have hmul_ne : α i * (x.1 i : Fq) ≠ 0 := mul_ne_zero hi_ne (x.1 i).ne_zero
      exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hmul_ne))
    · exact congrFun hxy ⟨r, hr⟩
  rw [torusZeroCount_singleton, ← hcard_other]
  exact Nat.card_le_card_of_injective injMap hinj

/-- Projective zero-set bound for a nonzero incomplete linear form $F$:
$\lvert Z(F) \cap X\rvert \le (q - 1)^{2k - 3}$. -/
theorem card_zeroSet_incompleteLinearForm_le (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) (α : Fin (2 * k) → Fq)
    (hne : ∃ i, α i ≠ 0) (hz : ∃ i, α i = 0) :
    let F : MvPolynomial (Fin (2 * k)) Fq := ∑ i : Fin (2 * k), α i • MvPolynomial.X i
    Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} ≤
      (Fintype.card Fq - 1) ^ (2 * k - 3) := by
  intro F
  have hhom : F.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ (fun i ↦ α i • MvPolynomial.X i) 1 fun i _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X Fq i).C_mul (α i)
  have hle := torusZeroCount_incompleteLinearForm_le Fq hk α hne hz
  dsimp only at hle
  rw [← card_zeroSet_evenCycleToricSet Fq hk hhom] at hle
  have hexp : 2 * k - 1 = (2 * k - 3) + 2 := by omega
  rw [hexp, pow_add] at hle
  have hpos : 0 < (Fintype.card Fq - 1) ^ 2 :=
    pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) 2
  exact Nat.le_of_mul_le_mul_right hle hpos

/-- Equality witness for incomplete linear forms: for $F = t_0 - t_1$,
$\mathbf{z}(f) = (q - 1)^{2k - 1}$ and $\lvert Z(F) \cap X\rvert = (q - 1)^{2k - 3}$. -/
theorem card_zeroSet_X_zero_sub_X_one (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) :
    let F₀ : MvPolynomial (Fin (2 * k)) Fq :=
      MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨1, by omega⟩
    torusZeroCount Fq [evenCyclePullback Fq k hk F₀] = (Fintype.card Fq - 1) ^ (2 * k - 1) ∧
    Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F₀ = 0} =
      (Fintype.card Fq - 1) ^ (2 * k - 3) := by
  classical
  intro F₀
  have hnext0 : evenCycleNext hk ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [evenCycleNext_def]
    have hlt : 0 + 1 < 2 * k := by omega
    exact Nat.mod_eq_of_lt hlt
  have hnext1 : evenCycleNext hk ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext
    rw [evenCycleNext_def]
    have hlt : 1 + 1 < 2 * k := by omega
    exact Nat.mod_eq_of_lt hlt
  have hiff (x : Fin (2 * k) → Fqˣ) :
      MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F₀) = 0 ↔
        x ⟨0, by omega⟩ = x ⟨2, by omega⟩ := by
    rw [eval_evenCyclePullback]
    simp only [F₀, map_sub, MvPolynomial.eval_X, hnext0, hnext1]
    have hmul_diff :
        (x ⟨0, by omega⟩ : Fq) * (x ⟨1, by omega⟩ : Fq) -
          (x ⟨1, by omega⟩ : Fq) * (x ⟨2, by omega⟩ : Fq) =
        (x ⟨1, by omega⟩ : Fq) * ((x ⟨0, by omega⟩ : Fq) - (x ⟨2, by omega⟩ : Fq)) := by ring
    rw [hmul_diff, mul_eq_zero, or_iff_right (x ⟨1, by omega⟩).ne_zero, sub_eq_zero, Units.ext_iff]
  let e :
      {x : Fin (2 * k) → Fqˣ //
        MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F₀) = 0} ≃
      ({r : Fin (2 * k) // r ≠ ⟨2, by omega⟩} → Fqˣ) :=
    { toFun := fun x r ↦ x.1 r.1
      invFun := fun y ↦ ⟨fun r ↦ if hr : r = ⟨2, by omega⟩ then
          y ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]⟩ else y ⟨r, hr⟩,
        (hiff _).mpr (by simp [Fin.ext_iff])⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun r ↦ by
        by_cases hr : r = ⟨2, by omega⟩
        · simp only [hr, ↓reduceDIte]
          exact ((hiff x.1).mp x.2)
        · simp [hr]
      right_inv := fun y ↦ funext fun r ↦ by
        have hr : r.1 ≠ ⟨2, by omega⟩ := r.2
        simp [hr] }
  have hc : Fintype.card {r : Fin (2 * k) // r ≠ ⟨2, by omega⟩} = 2 * k - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase ⟨2, by omega⟩) (fun _ ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hz :
      torusZeroCount Fq [evenCyclePullback Fq k hk F₀] = (Fintype.card Fq - 1) ^ (2 * k - 1) := by
    rw [torusZeroCount_singleton, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units, hc]
  have hhom : F₀.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X Fq _).sub (MvPolynomial.isHomogeneous_X Fq _)
  have hcard := card_zeroSet_evenCycleToricSet Fq hk hhom
  rw [hz] at hcard
  have hexp : 2 * k - 1 = (2 * k - 3) + 2 := by omega
  rw [hexp, pow_add] at hcard
  have hpos : 0 < (Fintype.card Fq - 1) ^ 2 :=
    pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) 2
  exact ⟨hz, Nat.mul_right_cancel hpos hcard⟩

end IncompleteLinearForm

/-! ### 3. Zero count along a path (Lemma 3.3) -/

section PathZeros

/-- The path polynomial $\sum_{i=0}^{r-2} \beta_i x_i x_{i+1}$ in $r$ variables (`2 ≤ r`). -/
noncomputable def pathPoly (Fq : Type*) [Field Fq] (r : ℕ) (β : Fin (r - 1) → Fq) :
    MvPolynomial (Fin r) Fq :=
  ∑ i : Fin (r - 1), β i • (MvPolynomial.X ⟨i.1, by omega⟩ * MvPolynomial.X ⟨i.1 + 1, by omega⟩)

/-- Definitional formula for `pathPoly`. -/
theorem pathPoly_def (Fq : Type*) [Field Fq] (r : ℕ) (β : Fin (r - 1) → Fq) :
    pathPoly Fq r β =
      ∑ i : Fin (r - 1),
        β i • (MvPolynomial.X ⟨i.1, by omega⟩ * MvPolynomial.X ⟨i.1 + 1, by omega⟩) :=
  (rfl)

/-- The path polynomial embedded into `2 * k` variables via `Fin.castLE`. -/
noncomputable def pathPolyAmbient (Fq : Type*) [Field Fq] {k r : ℕ} (hr : r ≤ 2 * k)
    (β : Fin (r - 1) → Fq) : MvPolynomial (Fin (2 * k)) Fq :=
  MvPolynomial.rename (Fin.castLE hr) (pathPoly Fq r β)

/-- Exact zero count of `pathPoly Fq r β` over `(Fqˣ) ^ r` for `2 ≤ r`:
$q \cdot \mathbf{z}_r(\text{pathPoly}) = (q - 1)^r + (-1)^{r-1} (q - 1)^2$. -/
theorem torusZeroCount_pathPoly_mul_card (Fq : Type*) [Field Fq] [Fintype Fq]
    (r : ℕ) (hr : 2 ≤ r) (β : Fin (r - 1) → Fq) (hβ : ∀ i, β i ≠ 0) :
    (Fintype.card Fq : ℤ) * (torusZeroCount Fq [pathPoly Fq r β] : ℤ) =
      (Fintype.card Fq - 1 : ℤ) ^ r + (-1 : ℤ) ^ (r - 1) * (Fintype.card Fq - 1 : ℤ) ^ 2 := by
  classical
  induction r with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hr with hm2 | hm_eq
    · have hm : 2 ≤ m := by omega
      let β' : Fin (m - 1) → Fq := fun i ↦ β ⟨i.1, by omega⟩
      have hβ' : ∀ i, β' i ≠ 0 := fun i ↦ hβ ⟨i.1, by omega⟩
      have hsplit : pathPoly Fq (m + 1) β =
          MvPolynomial.rename Fin.castSucc (pathPoly Fq m β') +
            (β ⟨m - 1, by omega⟩ • MvPolynomial.X ⟨m - 1, by omega⟩) *
              MvPolynomial.X (Fin.last m) := by
        rw [pathPoly_def, pathPoly_def, map_sum]
        have heq_last : m + 1 - 1 = (m - 1) + 1 := by omega
        have hsum :
            (∑ i : Fin (m + 1 - 1),
              β i • (MvPolynomial.X (⟨i.1, by omega⟩ : Fin (m + 1)) *
                MvPolynomial.X (⟨i.1 + 1, by omega⟩ : Fin (m + 1)))) =
            (∑ i : Fin (m - 1),
              β' i • ((MvPolynomial.X (Fin.castSucc (n := m) ⟨i.1, by omega⟩) :
                  MvPolynomial (Fin (m + 1)) Fq) *
                (MvPolynomial.X (Fin.castSucc (n := m) ⟨i.1 + 1, by omega⟩) :
                  MvPolynomial (Fin (m + 1)) Fq))) +
              (β ⟨m - 1, by omega⟩ • (MvPolynomial.X (⟨m - 1, by omega⟩ : Fin (m + 1)) :
                  MvPolynomial (Fin (m + 1)) Fq)) *
                MvPolynomial.X (Fin.last m) := by
          rw [show (∑ i : Fin (m + 1 - 1),
              β i • (MvPolynomial.X (⟨i.1, by omega⟩ : Fin (m + 1)) *
                MvPolynomial.X (⟨i.1 + 1, by omega⟩ : Fin (m + 1)))) =
              ∑ i : Fin ((m - 1) + 1),
                β ⟨i.1, by omega⟩ •
                  (MvPolynomial.X (⟨i.1, by omega⟩ : Fin (m + 1)) *
                    MvPolynomial.X (⟨i.1 + 1, by omega⟩ : Fin (m + 1))) from
            Fintype.sum_equiv (finCongr heq_last) _ _ fun _ ↦ rfl]
          rw [Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi1 : i.1 + 1 < m := by have := i.2; omega
            have hidx1 : (⟨(Fin.castSucc i).1, by omega⟩ : Fin (m + 1)) =
                Fin.castSucc (⟨i.1, by omega⟩ : Fin m) := Fin.ext rfl
            have hidx2 : (⟨(Fin.castSucc i).1 + 1, by omega⟩ : Fin (m + 1)) =
                Fin.castSucc (⟨i.1 + 1, hi1⟩ : Fin m) := Fin.ext rfl
            rw [hidx1, hidx2]
            rfl
          · have hlast1 : (⟨(Fin.last (m - 1)).1, by omega⟩ : Fin (m + 1)) =
                ⟨m - 1, by omega⟩ := Fin.ext (by simp)
            have hlast2 : (⟨(Fin.last (m - 1)).1 + 1, by omega⟩ : Fin (m + 1)) =
                Fin.last m := Fin.ext (by simp; omega)
            have hb : (⟨(Fin.last (m - 1)).1, by omega⟩ : Fin (m + 1 - 1)) =
                ⟨m - 1, by omega⟩ := Fin.ext (by simp)
            rw [hb, hlast1, hlast2, smul_mul_assoc]
        simpa [map_smul, map_mul, MvPolynomial.rename_X] using hsum
      let G : (Fin m → Fqˣ) → Fq :=
        fun y ↦ MvPolynomial.eval (fun j ↦ (y j : Fq)) (pathPoly Fq m β')
      let H : (Fin m → Fqˣ) → Fq :=
        fun y ↦ β ⟨m - 1, by omega⟩ * (y ⟨m - 1, by omega⟩ : Fq)
      have hH_ne (y : Fin m → Fqˣ) : H y ≠ 0 :=
        mul_ne_zero (hβ ⟨m - 1, by omega⟩) (y ⟨m - 1, by omega⟩).ne_zero
      let eProd : (Fin (m + 1) → Fqˣ) ≃ (Fin m → Fqˣ) × Fqˣ :=
        { toFun := fun x ↦ ⟨fun j ↦ x j.castSucc, x (Fin.last m)⟩
          invFun := fun p i ↦ if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2
          left_inv := fun x ↦ funext fun i ↦ by
            by_cases hi : i.1 < m
            · simp [hi]
            · have hieq : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
              simp [hieq]
          right_inv := fun p ↦ Prod.ext
            (funext fun j ↦ by simp [j.2])
            (by simp) }
      have heval_prod (p : (Fin m → Fqˣ) × Fqˣ) :
          MvPolynomial.eval (fun j ↦ (eProd.symm p j : Fq)) (pathPoly Fq (m + 1) β) =
            G p.1 + H p.1 * (p.2 : Fq) := by
        rw [hsplit, map_add, map_mul, MvPolynomial.eval_rename, MvPolynomial.smul_eval,
          MvPolynomial.eval_X, MvPolynomial.eval_X]
        have hinit : ((fun j ↦ (eProd.symm p j : Fq)) ∘ Fin.castSucc) =
            fun j ↦ (p.1 j : Fq) := funext fun j ↦ by simp [eProd, j.2]
        have hlast : (eProd.symm p (Fin.last m) : Fq) = (p.2 : Fq) := by simp [eProd]
        have hprev : (eProd.symm p ⟨m - 1, by omega⟩ : Fq) = (p.1 ⟨m - 1, by omega⟩ : Fq) := by
          have hlt : m - 1 < m := by omega
          simp [eProd, hlt]
        rw [hinit, hlast, hprev]
      have hcard_sum :
          Nat.card {p : (Fin m → Fqˣ) × Fqˣ // G p.1 + H p.1 * (p.2 : Fq) = 0} =
            torusZeroCount Fq [pathPoly Fq (m + 1) β] := by
        rw [torusZeroCount_singleton]
        refine Nat.card_congr
          { toFun := fun p ↦ ⟨eProd.symm p.1, by rw [heval_prod]; exact p.2⟩
            invFun := fun x ↦ ⟨eProd x.1, by
              have hx := x.2
              rw [← eProd.symm_apply_apply x.1, heval_prod] at hx
              exact hx⟩
            left_inv := fun p ↦ Subtype.ext (eProd.apply_symm_apply p.1)
            right_inv := fun x ↦ Subtype.ext (eProd.symm_apply_apply x.1) }
      have hcard_G : Nat.card {y : Fin m → Fqˣ // G y = 0} = torusZeroCount Fq [pathPoly Fq m β'] :=
        (torusZeroCount_singleton Fq (pathPoly Fq m β')).symm
      have hcard_H : Nat.card {y : Fin m → Fqˣ // H y = 0} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun y ↦ hH_ne y.1 y.2⟩
      have hcard_GH : Nat.card {y : Fin m → Fqˣ // G y = 0 ∧ H y = 0} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun y ↦ hH_ne y.1 y.2.2⟩
      have hfib := card_linear_fiber_eq Fq G H
      rw [hcard_sum, hcard_G, hcard_H, hcard_GH, Fintype.card_fun, Fintype.card_units,
        Fintype.card_fin, mul_zero, add_zero, zero_add] at hfib
      have hfib_int :
          (torusZeroCount Fq [pathPoly Fq (m + 1) β] : ℤ) +
            (torusZeroCount Fq [pathPoly Fq m β'] : ℤ) =
            (Fintype.card Fq - 1 : ℤ) ^ m := by
        have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
        exact_mod_cast hfib
      have ih_m := ih hm β' hβ'
      have hexp : m + 1 - 1 = (m - 1) + 1 := by omega
      calc (Fintype.card Fq : ℤ) * (torusZeroCount Fq [pathPoly Fq (m + 1) β] : ℤ)
          = (Fintype.card Fq : ℤ) * (Fintype.card Fq - 1 : ℤ) ^ m -
              (Fintype.card Fq : ℤ) * (torusZeroCount Fq [pathPoly Fq m β'] : ℤ) := by
            linear_combination (Fintype.card Fq : ℤ) * hfib_int
        _ = (Fintype.card Fq : ℤ) * (Fintype.card Fq - 1 : ℤ) ^ m -
              ((Fintype.card Fq - 1 : ℤ) ^ m +
                (-1 : ℤ) ^ (m - 1) * (Fintype.card Fq - 1 : ℤ) ^ 2) := by
            rw [ih_m]
        _ = (Fintype.card Fq - 1 : ℤ) ^ (m + 1) +
              (-1 : ℤ) ^ (m + 1 - 1) * (Fintype.card Fq - 1 : ℤ) ^ 2 := by
            rw [hexp, pow_succ (-1 : ℤ), pow_succ' (Fintype.card Fq - 1 : ℤ)]
            ring
    · have hm1 : m = 1 := by omega
      subst hm1
      have hzero : torusZeroCount Fq [pathPoly Fq (1 + 1) β] = 0 := by
        rw [torusZeroCount_singleton, Nat.card_eq_zero]
        left
        refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
        rw [pathPoly_def] at hx
        simp only [map_sum, MvPolynomial.smul_eval, map_mul, MvPolynomial.eval_X] at hx
        rw [Fin.sum_univ_one] at hx
        exact absurd hx (mul_ne_zero (hβ 0) (mul_ne_zero (x _).ne_zero (x _).ne_zero))
      rw [hzero]
      simp

/-- Exact zero count over `(Fqˣ) ^ (2 * k)` of $\sum_{i=0}^{r-2} \beta_i x_i x_{i+1}$ for
$2 \le r \le 2k$ when all $\beta_i \ne 0$. -/
theorem torusZeroCount_pathPoly_eq (Fq : Type*) [Field Fq] [Fintype Fq]
    {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ 2 * k) (β : Fin (r - 1) → Fq) (hβ : ∀ i, β i ≠ 0) :
    (Fintype.card Fq : ℤ) * (torusZeroCount Fq [pathPolyAmbient Fq hrk β] : ℤ) =
      ((Fintype.card Fq - 1 : ℤ) ^ r + (-1 : ℤ) ^ (r - 1) * (Fintype.card Fq - 1 : ℤ) ^ 2) *
        (Fintype.card Fq - 1 : ℤ) ^ (2 * k - r) := by
  have hamb : torusZeroCount Fq [pathPolyAmbient Fq hrk β] =
      torusZeroCount Fq [pathPoly Fq r β] * (Fintype.card Fq - 1) ^ (2 * k - r) := by
    simpa [pathPolyAmbient] using torusZeroCount_rename_castLE Fq hrk [pathPoly Fq r β]
  have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hcast : (torusZeroCount Fq [pathPolyAmbient Fq hrk β] : ℤ) =
      (torusZeroCount Fq [pathPoly Fq r β] : ℤ) * (Fintype.card Fq - 1 : ℤ) ^ (2 * k - r) := by
    exact_mod_cast hamb
  rw [hcast, ← mul_assoc, torusZeroCount_pathPoly_mul_card Fq r hr β hβ]

end PathZeros

/-! ### 4. Complete linear forms (Proposition 3.4) -/

section CompleteLinearForm

/-- Exact divisibility of `(q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1` by `q * (q - 1)` for all
`q ≥ 2` and `k ≥ 1`. -/
theorem completeLinearNumer_dvd (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    q * (q - 1) ∣ (q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 := by
  have h1 : q - 1 ∣ (q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 := by
    have hmod : ((q - 1 : ℤ) ^ (2 * k - 1) + (q : ℤ) ^ k * (q - 2 : ℤ) + 1 : ℤ) ≡
        0 [ZMOD (q - 1 : ℤ)] := by
      have hq1 : (q : ℤ) ≡ 1 [ZMOD (q - 1 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      have h0 : (q - 1 : ℤ) ≡ 0 [ZMOD (q - 1 : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have hpow0 : (q - 1 : ℤ) ^ (2 * k - 1) ≡ 0 [ZMOD (q - 1 : ℤ)] := by
        have hpos : 2 * k - 1 ≠ 0 := by omega
        simpa [zero_pow hpos] using h0.pow (2 * k - 1)
      have hqpow : (q : ℤ) ^ k ≡ 1 [ZMOD (q - 1 : ℤ)] := by simpa using hq1.pow k
      have hq2 : (q - 2 : ℤ) ≡ -1 [ZMOD (q - 1 : ℤ)] := by
        simpa using hq1.sub_right 2
      have hmid : (q : ℤ) ^ k * (q - 2 : ℤ) ≡ -1 [ZMOD (q - 1 : ℤ)] := by
        simpa using hqpow.mul hq2
      simpa using (hpow0.add hmid).add_right 1
    rw [Int.modEq_zero_iff_dvd] at hmod
    have hcast : ((q - 1 : ℕ) : ℤ) ∣ (((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] using hmod
    exact Int.ofNat_dvd.mp hcast
  have h2 : q ∣ (q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 := by
    have hmod : ((q - 1 : ℤ) ^ (2 * k - 1) + (q : ℤ) ^ k * (q - 2 : ℤ) + 1 : ℤ) ≡
        0 [ZMOD (q : ℤ)] := by
      have h0 : (q : ℤ) ≡ 0 [ZMOD (q : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have hq1 : (q - 1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by simpa using h0.sub_right 1
      have hpow : (q - 1 : ℤ) ^ (2 * k - 1) ≡ (-1 : ℤ) ^ (2 * k - 1) [ZMOD (q : ℤ)] :=
        hq1.pow (2 * k - 1)
      have hodd : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
        have : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
        exact this.neg_one_pow
      rw [hodd] at hpow
      have hqpow : (q : ℤ) ^ k ≡ 0 [ZMOD (q : ℤ)] := by
        simpa [zero_pow (by omega : k ≠ 0)] using h0.pow k
      have hmid : (q : ℤ) ^ k * (q - 2 : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
        simpa using hqpow.mul_right (q - 2 : ℤ)
      simpa using (hpow.add hmid).add_right 1
    rw [Int.modEq_zero_iff_dvd] at hmod
    have hcast : ((q : ℕ) : ℤ) ∣ (((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] using hmod
    exact Int.ofNat_dvd.mp hcast
  have hcop : Nat.Coprime q (q - 1) := by
    have heq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (q - 1))
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h1

/-- Torus zero-count bound for complete linear forms: if all coefficients $\alpha_i$ of $F$ are
nonzero, then $q \cdot \mathbf{z}(f) \le (q - 1)^{2k} + q^k (q - 2)(q - 1) + (q - 1)$, with
equality iff $\prod_{j=0}^{k-1} \alpha_{2j} = (-1)^k \prod_{j=0}^{k-1} \alpha_{2j+1}$. -/
theorem torusZeroCount_completeLinearForm_le_and_eq_iff (Fq : Type*) [Field Fq] [Fintype Fq]
    (k : ℕ) (hk : 2 ≤ k) (α : Fin (2 * k) → Fq) (hα : ∀ i, α i ≠ 0) :
    let F : MvPolynomial (Fin (2 * k)) Fq := ∑ i : Fin (2 * k), α i • MvPolynomial.X i
    (Fintype.card Fq : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) ≤
        (Fintype.card Fq - 1 : ℤ) ^ (2 * k) +
          (Fintype.card Fq : ℤ) ^ k * (Fintype.card Fq - 2 : ℤ) * (Fintype.card Fq - 1 : ℤ) +
          (Fintype.card Fq - 1 : ℤ) ∧
      ((Fintype.card Fq : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
          (Fintype.card Fq - 1 : ℤ) ^ (2 * k) +
            (Fintype.card Fq : ℤ) ^ k * (Fintype.card Fq - 2 : ℤ) * (Fintype.card Fq - 1 : ℤ) +
            (Fintype.card Fq - 1 : ℤ) ↔
        ∏ j : Fin k, α ⟨2 * j.1, by omega⟩ =
          (-1 : Fq) ^ k * ∏ j : Fin k, α ⟨2 * j.1 + 1, by omega⟩) := by
  classical
  induction k with
  | zero => omega
  | succ m ih =>
    intro F
    let q : ℕ := Fintype.card Fq
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    let k := m + 1
    let β : Fin (2 * k - 2) → Fq := fun i ↦ α ⟨i.1, by omega⟩
    have hβ : ∀ i, β i ≠ 0 := fun i ↦ hα ⟨i.1, by omega⟩
    let g : MvPolynomial (Fin (2 * k - 1)) Fq := pathPoly Fq (2 * k - 1) β
    let h : MvPolynomial (Fin (2 * k - 1)) Fq :=
      α ⟨2 * k - 2, by omega⟩ • MvPolynomial.X ⟨2 * k - 2, by omega⟩ +
        α ⟨2 * k - 1, by omega⟩ • MvPolynomial.X ⟨0, by omega⟩
    let G : (Fin (2 * k - 1) → Fqˣ) → Fq := fun y ↦ MvPolynomial.eval (fun j ↦ (y j : Fq)) g
    let H : (Fin (2 * k - 1) → Fqˣ) → Fq := fun y ↦ MvPolynomial.eval (fun j ↦ (y j : Fq)) h
    let eProd : (Fin (2 * k) → Fqˣ) ≃ (Fin (2 * k - 1) → Fqˣ) × Fqˣ :=
      { toFun := fun x ↦ ⟨fun j ↦ x ⟨j.1, by omega⟩, x ⟨2 * k - 1, by omega⟩⟩
        invFun := fun p i ↦ if hi : i.1 < 2 * k - 1 then p.1 ⟨i.1, hi⟩ else p.2
        left_inv := fun x ↦ funext fun i ↦ by
          by_cases hi : i.1 < 2 * k - 1
          · simp [hi]
          · have hi_lt : i.1 < 2 * k := i.2
            have hieq : i = ⟨2 * k - 1, by omega⟩ := Fin.ext (by change i.1 = 2 * k - 1; omega)
            simp [hieq]
        right_inv := fun p ↦ Prod.ext
          (funext fun j ↦ by simp [j.2])
          (by simp) }
    have heval_pullback (p : (Fin (2 * k - 1) → Fqˣ) × Fqˣ) :
        MvPolynomial.eval (fun i ↦ (eProd.symm p i : Fq)) (evenCyclePullback Fq k hk F) =
          G p.1 + H p.1 * (p.2 : Fq) := by
      rw [eval_evenCyclePullback]
      simp only [F, map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X]
      have hlen : 2 * k = (2 * k - 2) + 2 := by omega
      have h1 :
          (∑ i : Fin (2 * k),
            α i * ((eProd.symm p i : Fq) * (eProd.symm p (evenCycleNext hk i) : Fq))) =
          ∑ i : Fin ((2 * k - 2) + 2),
            α ⟨i.1, by omega⟩ * ((eProd.symm p ⟨i.1, by omega⟩ : Fq) *
              (eProd.symm p (evenCycleNext hk ⟨i.1, by omega⟩) : Fq)) :=
        Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
      rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hG_eq :
          (∑ i : Fin (2 * k - 2),
            α ⟨i.1, by omega⟩ * ((eProd.symm p ⟨i.1, by omega⟩ : Fq) *
              (eProd.symm p (evenCycleNext hk ⟨i.1, by omega⟩) : Fq))) = G p.1 := by
        simp only [G, g, pathPoly_def, map_sum, MvPolynomial.smul_eval, map_mul,
          MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_lt : i.1 < 2 * k - 2 := i.2
        have hlt1 : i.1 < 2 * k - 1 := by omega
        have hlt2 : i.1 + 1 < 2 * k - 1 := by omega
        have hlt3 : i.1 + 1 < 2 * k := by omega
        have hcast : eProd.symm p ⟨i.1, by omega⟩ = p.1 ⟨i.1, hlt1⟩ := by
          simp [eProd, hlt1]
        have hnext : evenCycleNext hk ⟨i.1, by omega⟩ = ⟨i.1 + 1, hlt3⟩ := by
          apply Fin.ext; rw [evenCycleNext_def]; exact Nat.mod_eq_of_lt hlt3
        have hcast2 : eProd.symm p ⟨i.1 + 1, hlt3⟩ = p.1 ⟨i.1 + 1, hlt2⟩ := by
          simp [eProd, hlt2]
        rw [hcast, hnext, hcast2]
      have hterm1 :
          α ⟨2 * k - 2, by omega⟩ * ((eProd.symm p ⟨2 * k - 2, by omega⟩ : Fq) *
              (eProd.symm p (evenCycleNext hk ⟨2 * k - 2, by omega⟩) : Fq)) =
            (α ⟨2 * k - 2, by omega⟩ * (p.1 ⟨2 * k - 2, by omega⟩ : Fq)) * (p.2 : Fq) := by
        have hlt1 : 2 * k - 1 < 2 * k := by omega
        have hlt2 : 2 * k - 2 < 2 * k - 1 := by omega
        have hnext : evenCycleNext hk ⟨2 * k - 2, by omega⟩ = ⟨2 * k - 1, hlt1⟩ := by
          apply Fin.ext; rw [evenCycleNext_def]
          have hlt_s : (2 * k - 2) + 1 < 2 * k := by omega
          have heq_m : ((2 * k - 2) + 1) % (2 * k) = 2 * k - 1 := by
            rw [Nat.mod_eq_of_lt hlt_s]; omega
          exact heq_m
        have hc1 : eProd.symm p ⟨2 * k - 2, by omega⟩ = p.1 ⟨2 * k - 2, hlt2⟩ := by
          simp [eProd, hlt2]
        have hc2 : eProd.symm p ⟨2 * k - 1, hlt1⟩ = p.2 := by
          simp [eProd]
        rw [hnext, hc1, hc2, mul_assoc]
      have hterm2 :
          α ⟨2 * k - 1, by omega⟩ * ((eProd.symm p ⟨2 * k - 1, by omega⟩ : Fq) *
              (eProd.symm p (evenCycleNext hk ⟨2 * k - 1, by omega⟩) : Fq)) =
            (α ⟨2 * k - 1, by omega⟩ * (p.1 ⟨0, by omega⟩ : Fq)) * (p.2 : Fq) := by
        have hlt0 : 0 < 2 * k := by omega
        have hlt0' : 0 < 2 * k - 1 := by omega
        have hnext : evenCycleNext hk ⟨2 * k - 1, by omega⟩ = ⟨0, hlt0⟩ := by
          apply Fin.ext; rw [evenCycleNext_def]
          exact (Nat.mod_eq_zero_of_dvd (by rw [show 2 * k - 1 + 1 = 2 * k by omega]))
        have hc1 : eProd.symm p ⟨2 * k - 1, by omega⟩ = p.2 := by
          simp [eProd]
        have hc2 : eProd.symm p ⟨0, hlt0⟩ = p.1 ⟨0, hlt0'⟩ := by
          simp [eProd, hlt0']
        rw [hnext, hc1, hc2]
        ring
      have hH_eq : H p.1 =
          α ⟨2 * k - 2, by omega⟩ * (p.1 ⟨2 * k - 2, by omega⟩ : Fq) +
            α ⟨2 * k - 1, by omega⟩ * (p.1 ⟨0, by omega⟩ : Fq) := by
        simp [H, h, map_add, MvPolynomial.smul_eval, MvPolynomial.eval_X]
      have hidx1 : (⟨(Fin.last (2 * k - 2)).1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 2, by omega⟩ := Fin.ext (by simp)
      have hidx2 : (⟨(Fin.last ((2 * k - 2) + 1)).1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hG_eq, hidx1, hidx2, hterm1, hterm2, hH_eq]
      ring
    have hcard_sum :
        Nat.card {p : (Fin (2 * k - 1) → Fqˣ) × Fqˣ // G p.1 + H p.1 * (p.2 : Fq) = 0} =
          torusZeroCount Fq [evenCyclePullback Fq k hk F] := by
      rw [torusZeroCount_singleton]
      refine Nat.card_congr
        { toFun := fun p ↦ ⟨eProd.symm p.1, by rw [heval_pullback]; exact p.2⟩
          invFun := fun x ↦ ⟨eProd x.1, by
            have hx := x.2
            rw [← eProd.symm_apply_apply x.1, heval_pullback] at hx
            exact hx⟩
          left_inv := fun p ↦ Subtype.ext (eProd.apply_symm_apply p.1)
          right_inv := fun x ↦ Subtype.ext (eProd.symm_apply_apply x.1) }
    have hcard_G_mul :
        (q : ℤ) * (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0} : ℤ) =
          (q - 1 : ℤ) ^ (2 * k - 1) + (q - 1 : ℤ) ^ 2 := by
      have hcard_G : Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0} =
          torusZeroCount Fq [g] := (torusZeroCount_singleton Fq g).symm
      rw [hcard_G]
      have hpath := torusZeroCount_pathPoly_mul_card Fq (2 * k - 1) (by omega) β hβ
      have hpow : (-1 : ℤ) ^ (2 * k - 1 - 1) = 1 := by
        have heven : Even (2 * k - 1 - 1) := ⟨k - 1, by omega⟩
        exact heven.neg_one_pow
      rw [hpow, one_mul] at hpath
      exact hpath
    let c₀ : Fqˣ := Units.mk0 (-α ⟨2 * k - 1, by omega⟩ / α ⟨2 * k - 2, by omega⟩)
      (div_ne_zero (neg_ne_zero.mpr (hα _)) (hα _))
    have hH_iff (y : Fin (2 * k - 1) → Fqˣ) :
        H y = 0 ↔ y ⟨2 * k - 2, by omega⟩ = c₀ * y ⟨0, by omega⟩ := by
      simp only [H, h, map_add, MvPolynomial.smul_eval, MvPolynomial.eval_X, Units.ext_iff,
        Units.val_mul, Units.val_mk0, c₀]
      have ha : α ⟨2 * k - 2, by omega⟩ ≠ 0 := hα _
      constructor
      · intro hy
        have h1 : α ⟨2 * k - 2, by omega⟩ * (y ⟨2 * k - 2, by omega⟩ : Fq) =
            -(α ⟨2 * k - 1, by omega⟩ * (y ⟨0, by omega⟩ : Fq)) := eq_neg_of_add_eq_zero_left hy
        rw [div_mul_eq_mul_div, neg_mul]
        exact eq_div_of_mul_eq ha ((mul_comm (y ⟨2 * k - 2, by omega⟩ : Fq) _).trans h1)
      · intro hy
        rw [hy, ← mul_assoc, mul_div_cancel₀ _ ha, neg_mul, neg_add_cancel]
    have hcard_H : Nat.card {y : Fin (2 * k - 1) → Fqˣ // H y = 0} = (q - 1) ^ (2 * k - 2) := by
      let eH :
          {y : Fin (2 * k - 1) → Fqˣ // H y = 0} ≃
            ({j : Fin (2 * k - 1) // j ≠ ⟨2 * k - 2, by omega⟩} → Fqˣ) :=
        { toFun := fun y j ↦ y.1 j.1
          invFun := fun z ↦ ⟨fun j ↦ if hj : j = ⟨2 * k - 2, by omega⟩ then
              c₀ * z ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]; omega⟩ else z ⟨j, hj⟩,
            (hH_iff _).mpr (by
              have hne : (⟨0, by omega⟩ : Fin (2 * k - 1)) ≠ ⟨2 * k - 2, by omega⟩ := by
                intro heq
                have := congrArg Fin.val heq
                dsimp only at this
                omega
              simp only [↓reduceDIte, hne])⟩
          left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
            by_cases hj : j = ⟨2 * k - 2, by omega⟩
            · simp only [hj, ↓reduceDIte]
              exact ((hH_iff y.1).mp y.2).symm
            · simp [hj]
          right_inv := fun z ↦ funext fun j ↦ by
            have hj : j.1 ≠ ⟨2 * k - 2, by omega⟩ := j.2
            simp [hj] }
      have hc : Fintype.card {j : Fin (2 * k - 1) // j ≠ ⟨2 * k - 2, by omega⟩} = 2 * k - 2 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase ⟨2 * k - 2, by omega⟩) (fun _ ↦ by simp),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rw [Nat.card_congr eH, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_units, hc]
    have hfib := card_linear_fiber_eq Fq G H
    rw [hcard_sum, hcard_H, Fintype.card_fun, Fintype.card_units, Fintype.card_fin] at hfib
    have hfib_int :
        (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) +
          (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0} : ℤ) +
          (q - 1 : ℤ) ^ (2 * k - 2) =
          (q : ℤ) * (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) +
            (q - 1 : ℤ) ^ (2 * k - 1) := by
      have hq1 : 1 ≤ q := by omega
      exact_mod_cast hfib
    have hmain_eq :
        (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
          (q : ℤ) ^ 2 * (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) +
            (q - 1 : ℤ) ^ (2 * k) - (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) -
            (q - 1 : ℤ) ^ 2 := by
      have hpow : (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 1) - (q - 1 : ℤ) ^ (2 * k - 1) =
          (q - 1 : ℤ) ^ (2 * k) := by
        have hmul : (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 1) - (q - 1 : ℤ) ^ (2 * k - 1) =
            (q - 1 : ℤ) ^ (2 * k - 1) * (q - 1 : ℤ) := by ring
        rw [hmul, ← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]
      linear_combination (q : ℤ) * hfib_int - hcard_G_mul + hpow
    rcases Nat.lt_or_eq_of_le hk with hm2 | hkeq
    · have hm : 2 ≤ m := by omega
      let α' : Fin (2 * m) → Fq := fun i ↦
        if hi : i.1 < 2 * m - 1 then α ⟨i.1, by omega⟩
        else α ⟨2 * m - 1, by omega⟩ * (c₀ : Fq)
      have hα' : ∀ i, α' i ≠ 0 := fun i ↦ by
        dsimp only [α']
        split_ifs with hi
        · exact hα _
        · exact mul_ne_zero (hα _) c₀.ne_zero
      let F' : MvPolynomial (Fin (2 * m)) Fq := ∑ i : Fin (2 * m), α' i • MvPolynomial.X i
      have ih_m := ih hm α' hα'
      let eGH :
          {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} ≃
            {z : Fin (2 * m) → Fqˣ //
              MvPolynomial.eval (fun i ↦ (z i : Fq)) (evenCyclePullback Fq m hm F') = 0} :=
        { toFun := fun y ↦ ⟨fun i ↦ y.1 ⟨i.1, by omega⟩, by
            have hyG := y.2.1
            have hy2k : (y.1 ⟨2 * k - 2, by omega⟩ : Fq) = (c₀ : Fq) * (y.1 ⟨0, by omega⟩ : Fq) :=
              congrArg (fun u : Fqˣ ↦ (u : Fq)) ((hH_iff y.1).mp y.2.2)
            rw [eval_evenCyclePullback]
            simp only [F', map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X]
            simp only [G, g, pathPoly_def, map_sum, MvPolynomial.smul_eval, map_mul,
              MvPolynomial.eval_X] at hyG
            have hsum_eq :
                (∑ i : Fin (2 * m),
                  α' i * ((y.1 ⟨i.1, by omega⟩ : Fq) *
                    (y.1 ⟨(evenCycleNext hm i).1, by omega⟩ : Fq))) =
                ∑ i : Fin (2 * k - 1 - 1),
                  β i * ((y.1 ⟨i.1, by omega⟩ : Fq) * (y.1 ⟨i.1 + 1, by omega⟩ : Fq)) := by
              have heq_idx : 2 * k - 1 - 1 = (2 * m - 1) + 1 := by omega
              rw [show (∑ i : Fin (2 * k - 1 - 1),
                  β i * ((y.1 ⟨i.1, by omega⟩ : Fq) * (y.1 ⟨i.1 + 1, by omega⟩ : Fq))) =
                  ∑ i : Fin ((2 * m - 1) + 1),
                    α ⟨i.1, by omega⟩ * ((y.1 ⟨i.1, by omega⟩ : Fq) *
                      (y.1 ⟨i.1 + 1, by omega⟩ : Fq)) from
                Fintype.sum_equiv (finCongr heq_idx) _ _ fun _ ↦ rfl]
              rw [show (∑ i : Fin (2 * m),
                  α' i * ((y.1 ⟨i.1, by omega⟩ : Fq) *
                    (y.1 ⟨(evenCycleNext hm i).1, by omega⟩ : Fq))) =
                  ∑ i : Fin ((2 * m - 1) + 1),
                    α' ⟨i.1, by omega⟩ * ((y.1 ⟨i.1, by omega⟩ : Fq) *
                      (y.1 ⟨(evenCycleNext hm ⟨i.1, by omega⟩).1, by omega⟩ : Fq)) from
                Fintype.sum_equiv (finCongr (by omega : 2 * m = (2 * m - 1) + 1)) _ _ fun _ ↦ rfl]
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi : i.1 < 2 * m - 1 := i.2
                have hnext : (evenCycleNext hm ⟨i.1, by omega⟩).1 = i.1 + 1 := by
                  rw [evenCycleNext_def]
                  have hlt : i.1 + 1 < 2 * m := by omega
                  exact Nat.mod_eq_of_lt hlt
                simp [α', hi, hnext]
              · have hnot : ¬ (2 * m - 1 < 2 * m - 1) := lt_irrefl _
                have hnext : (evenCycleNext hm ⟨2 * m - 1, by omega⟩).1 = 0 := by
                  rw [evenCycleNext_def]
                  exact Nat.mod_eq_zero_of_dvd (by rw [show 2 * m - 1 + 1 = 2 * m by omega])
                simp only [Fin.val_last, α', hnot, ↓reduceDIte, hnext]
                have hidx1 : (⟨2 * m - 1 + 1, by omega⟩ : Fin (2 * k - 1)) =
                    ⟨2 * k - 2, by omega⟩ := Fin.ext (by simp; omega)
                rw [hidx1, hy2k]
                ring
            exact hsum_eq.trans hyG⟩
          invFun := fun z ↦ ⟨fun j ↦ if hj : j.1 < 2 * m then z.1 ⟨j.1, hj⟩
              else c₀ * z.1 ⟨0, by omega⟩, by
            have hz0 := z.2
            rw [eval_evenCyclePullback] at hz0
            simp only [F', map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X] at hz0
            have hH0 : H (fun j ↦ if hj : j.1 < 2 * m then z.1 ⟨j.1, hj⟩
                else c₀ * z.1 ⟨0, by omega⟩) = 0 := by
              rw [hH_iff]
              have hnot : ¬ (2 * k - 2 < 2 * m) := by omega
              have h0lt : 0 < 2 * m := by omega
              simp [hnot, h0lt]
            refine ⟨?_, hH0⟩
            simp only [G, g, pathPoly_def, map_sum, MvPolynomial.smul_eval, map_mul,
              MvPolynomial.eval_X]
            have heq_idx : 2 * k - 1 - 1 = (2 * m - 1) + 1 := by omega
            have hrew :
                (∑ i : Fin (2 * k - 1 - 1),
                  β i * ((if h : i.1 < 2 * m then (z.1 ⟨i.1, h⟩ : Fq) else
                    (c₀ * z.1 ⟨0, by omega⟩ : Fq)) *
                    (if h : i.1 + 1 < 2 * m then (z.1 ⟨i.1 + 1, h⟩ : Fq) else
                      (c₀ * z.1 ⟨0, by omega⟩ : Fq)))) =
                ∑ i : Fin ((2 * m - 1) + 1),
                  α ⟨i.1, by omega⟩ * ((if h : i.1 < 2 * m then (z.1 ⟨i.1, h⟩ : Fq) else
                    (c₀ * z.1 ⟨0, by omega⟩ : Fq)) *
                    (if h : i.1 + 1 < 2 * m then (z.1 ⟨i.1 + 1, h⟩ : Fq) else
                      (c₀ * z.1 ⟨0, by omega⟩ : Fq))) :=
              Fintype.sum_equiv (finCongr heq_idx) _ _ fun _ ↦ rfl
            have hsum_target :
                (∑ i : Fin (2 * k - 1 - 1),
                  β i * ((if h : i.1 < 2 * m then (z.1 ⟨i.1, h⟩ : Fq) else
                    (c₀ * z.1 ⟨0, by omega⟩ : Fq)) *
                    (if h : i.1 + 1 < 2 * m then (z.1 ⟨i.1 + 1, h⟩ : Fq) else
                      (c₀ * z.1 ⟨0, by omega⟩ : Fq)))) =
                ∑ i : Fin (2 * m),
                  α' i * ((z.1 i : Fq) * (z.1 (evenCycleNext hm i) : Fq)) := by
              rw [hrew, show (∑ i : Fin (2 * m),
                  α' i * ((z.1 i : Fq) * (z.1 (evenCycleNext hm i) : Fq))) =
                  ∑ i : Fin ((2 * m - 1) + 1),
                    α' ⟨i.1, by omega⟩ * ((z.1 ⟨i.1, by omega⟩ : Fq) *
                      (z.1 (evenCycleNext hm ⟨i.1, by omega⟩) : Fq)) from
                Fintype.sum_equiv (finCongr (by omega : 2 * m = (2 * m - 1) + 1)) _ _ fun _ ↦ rfl,
                Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi : i.1 < 2 * m - 1 := i.2
                have hlt_next : i.1 + 1 < 2 * m := by omega
                have hnext : evenCycleNext hm ⟨i.1, by omega⟩ = ⟨i.1 + 1, hlt_next⟩ := by
                  apply Fin.ext
                  rw [evenCycleNext_def]
                  exact Nat.mod_eq_of_lt hlt_next
                simp [α', hi, hnext, show i.1 < 2 * m by omega, hlt_next]
              · have hnot1 : ¬ (2 * m - 1 < 2 * m - 1) := lt_irrefl _
                have hnext : evenCycleNext hm ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
                  apply Fin.ext; rw [evenCycleNext_def]
                  exact Nat.mod_eq_zero_of_dvd (by rw [show 2 * m - 1 + 1 = 2 * m by omega])
                have hlt1 : 2 * m - 1 < 2 * m := by omega
                have hnot2 : ¬ (2 * m - 1 + 1 < 2 * m) := by omega
                simp only [Fin.val_last, α', hnot1, ↓reduceDIte, hnext, hlt1, hnot2]
                ring
            simpa only [apply_dite (fun u : Fqˣ ↦ (u : Fq)), Units.val_mul] using
              hsum_target.trans hz0⟩
          left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
            by_cases hj : j.1 < 2 * m
            · simp [hj]
            · have hjeq : j = ⟨2 * k - 2, by omega⟩ := by
                apply Fin.ext
                have hjlt : j.1 < 2 * k - 1 := j.2
                change j.1 = 2 * k - 2
                omega
              rw [hjeq]
              have hyj : ¬ (⟨2 * k - 2, by omega⟩ : Fin (2 * k - 1)).1 < 2 * m := by omega
              simp only [hyj, ↓reduceDIte]
              exact ((hH_iff y.1).mp y.2.2).symm
          right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
            have hi : i.1 < 2 * m := i.2
            simp [hi] }
      have hN₀ : Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} =
          torusZeroCount Fq [evenCyclePullback Fq m hm F'] := by
        rw [torusZeroCount_singleton]
        exact Nat.card_congr eGH
      have hN₀_int : (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) =
          (torusZeroCount Fq [evenCyclePullback Fq m hm F'] : ℤ) := by
        exact_mod_cast hN₀
      have hbound :
          (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) ≤
            (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
              (q - 1 : ℤ) := by
        have hq_nonneg : (0 : ℤ) ≤ q := by omega
        have hmul := mul_le_mul_of_nonneg_left ih_m.1 hq_nonneg
        rw [← mul_assoc, ← sq, ← hN₀_int] at hmul
        calc (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ)
            = (q : ℤ) ^ 2 * (Nat.card {y : Fin (2 * k - 1) → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) +
                (q - 1 : ℤ) ^ (2 * k) - (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) -
                (q - 1 : ℤ) ^ 2 := hmain_eq
          _ ≤ (q : ℤ) * ((q - 1 : ℤ) ^ (2 * m) +
                (q : ℤ) ^ m * (q - 2 : ℤ) * (q - 1 : ℤ) + (q - 1 : ℤ)) +
                (q - 1 : ℤ) ^ (2 * k) - (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) -
                (q - 1 : ℤ) ^ 2 := by gcongr
          _ = (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
                (q - 1 : ℤ) := by
            rw [show 2 * k - 2 = 2 * m by omega, show k = m + 1 by rfl, pow_succ']
            ring
      have hprod_iff :
          (∏ j : Fin m, α' ⟨2 * j.1, by omega⟩ =
              (-1 : Fq) ^ m * ∏ j : Fin m, α' ⟨2 * j.1 + 1, by omega⟩) ↔
            (∏ j : Fin k, α ⟨2 * j.1, by omega⟩ =
              (-1 : Fq) ^ k * ∏ j : Fin k, α ⟨2 * j.1 + 1, by omega⟩) := by
        have heven_eq :
            ∏ j : Fin m, α' ⟨2 * j.1, by omega⟩ =
              ∏ j : Fin m, α ⟨2 * j.1, by omega⟩ := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hj : 2 * j.1 < 2 * m - 1 := by omega
          simp [α', hj]
        have hodd_eq :
            ∏ j : Fin m, α' ⟨2 * j.1 + 1, by omega⟩ =
              (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < m - 1),
                α ⟨2 * j.1 + 1, by omega⟩) *
                (α ⟨2 * m - 1, by omega⟩ *
                  (-α ⟨2 * k - 1, by omega⟩ / α ⟨2 * k - 2, by omega⟩)) := by
          have hm1 : m = (m - 1) + 1 := by omega
          have h1 :
              ∏ j : Fin m, α' ⟨2 * j.1 + 1, by omega⟩ =
                ∏ j : Fin ((m - 1) + 1), α' ⟨2 * j.1 + 1, by omega⟩ :=
            Fintype.prod_equiv (finCongr hm1) _ _ fun _ ↦ rfl
          rw [h1, Fin.prod_univ_castSucc]
          congr 1
          · have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < m - 1) =
                Finset.image (fun j : Fin (m - 1) ↦ ⟨j.1, by omega⟩) Finset.univ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
            rw [hfilt]
            have himg_prod :
                ∏ j ∈ Finset.image (fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m)) Finset.univ,
                  α ⟨2 * j.1 + 1, by omega⟩ =
                ∏ i : Fin (m - 1), α ⟨2 * i.castSucc.1 + 1, by omega⟩ := by
              rw [Finset.prod_image (f := fun j : Fin m ↦ α ⟨2 * j.1 + 1, by omega⟩)
                (g := fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m))
                (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))]
              rfl
            rw [himg_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hj : 2 * j.1 + 1 < 2 * m - 1 := by omega
            simp [α', hj]
          · have hnot : ¬ (2 * (m - 1) + 1 < 2 * m - 1) := by omega
            simp [α', hnot, c₀]
        have hprod_even_k :
            ∏ j : Fin k, α ⟨2 * j.1, by omega⟩ =
              (∏ j : Fin m, α ⟨2 * j.1, by omega⟩) * α ⟨2 * k - 2, by omega⟩ := by
          rw [show ∏ j : Fin k, α ⟨2 * j.1, by omega⟩ =
              ∏ j : Fin (m + 1), α ⟨2 * j.1, by omega⟩ from rfl, Fin.prod_univ_castSucc]
          have hlast : (⟨2 * (Fin.last m).1, by omega⟩ : Fin (2 * k)) =
              ⟨2 * k - 2, by omega⟩ := Fin.ext (by simp [k]; omega)
          rw [hlast]
          rfl
        have hprod_odd_k :
            ∏ j : Fin k, α ⟨2 * j.1 + 1, by omega⟩ =
              (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < m - 1),
                α ⟨2 * j.1 + 1, by omega⟩) *
                α ⟨2 * m - 1, by omega⟩ * α ⟨2 * k - 1, by omega⟩ := by
          have hk2 : k = (m - 1) + 2 := by omega
          rw [show ∏ j : Fin k, α ⟨2 * j.1 + 1, by omega⟩ =
              ∏ j : Fin ((m - 1) + 2), α ⟨2 * j.1 + 1, by omega⟩ from
            Fintype.prod_equiv (finCongr hk2) _ _ fun _ ↦ rfl,
            Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < m - 1) =
              Finset.image (fun j : Fin (m - 1) ↦ ⟨j.1, by omega⟩) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
          rw [hfilt]
          have himg_prod :
              ∏ j ∈ Finset.image (fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m)) Finset.univ,
                α ⟨2 * j.1 + 1, by omega⟩ =
              ∏ i : Fin (m - 1), α ⟨2 * i.castSucc.castSucc.1 + 1, by omega⟩ := by
            rw [Finset.prod_image (f := fun j : Fin m ↦ α ⟨2 * j.1 + 1, by omega⟩)
              (g := fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m))
              (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))]
            rfl
          rw [himg_prod]
          have h1 : (⟨2 * (Fin.castSucc (Fin.last (m - 1))).1 + 1, by omega⟩ : Fin (2 * k)) =
              ⟨2 * m - 1, by omega⟩ := Fin.ext (by simp; omega)
          have h2 : (⟨2 * (Fin.last ((m - 1) + 1)).1 + 1, by omega⟩ : Fin (2 * k)) =
              ⟨2 * k - 1, by omega⟩ := Fin.ext (by simp [k]; omega)
          rw [h1, h2]
        rw [heven_eq, hodd_eq, hprod_even_k, hprod_odd_k]
        have ha_ne : α ⟨2 * k - 2, by omega⟩ ≠ 0 := hα _
        have hneg : (-1 : Fq) ^ k = -((-1 : Fq) ^ m) := by
          rw [show k = m + 1 by rfl, pow_succ]
          ring
        constructor
        · intro heq
          have hmul := congrArg (· * α ⟨2 * k - 2, by omega⟩) heq
          have hcan : (-α ⟨2 * k - 1, by omega⟩ / α ⟨2 * k - 2, by omega⟩) *
              α ⟨2 * k - 2, by omega⟩ = -α ⟨2 * k - 1, by omega⟩ :=
            div_mul_cancel₀ _ ha_ne
          rw [hneg]
          linear_combination hmul + (-1 : Fq) ^ m *
            (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < m - 1),
              α ⟨2 * j.1 + 1, by omega⟩) * α ⟨2 * m - 1, by omega⟩ * hcan
        · intro heq
          apply mul_right_cancel₀ ha_ne
          have hcan : (-α ⟨2 * k - 1, by omega⟩ / α ⟨2 * k - 2, by omega⟩) *
              α ⟨2 * k - 2, by omega⟩ = -α ⟨2 * k - 1, by omega⟩ :=
            div_mul_cancel₀ _ ha_ne
          rw [hneg] at heq
          linear_combination heq - (-1 : Fq) ^ m *
            (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < m - 1),
              α ⟨2 * j.1 + 1, by omega⟩) * α ⟨2 * m - 1, by omega⟩ * hcan
      refine ⟨hbound, ?_⟩
      have heq_iff :
          (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
              (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
                (q - 1 : ℤ) ↔
            (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq m hm F'] : ℤ) =
              (q - 1 : ℤ) ^ (2 * m) + (q : ℤ) ^ m * (q - 2 : ℤ) * (q - 1 : ℤ) +
                (q - 1 : ℤ) := by
        rw [hmain_eq, hN₀_int]
        have hq_ne : (q : ℤ) ≠ 0 := by omega
        have hid :
            ((q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) + (q - 1 : ℤ)) -
              ((q - 1 : ℤ) ^ (2 * k) - (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) - (q - 1 : ℤ) ^ 2) =
              (q : ℤ) * ((q - 1 : ℤ) ^ (2 * m) +
                (q : ℤ) ^ m * (q - 2 : ℤ) * (q - 1 : ℤ) + (q - 1 : ℤ)) := by
          rw [show 2 * k - 2 = 2 * m by omega, show k = m + 1 by rfl, pow_succ']
          ring
        constructor
        · intro h1
          apply mul_left_cancel₀ hq_ne
          rw [← hid, ← h1]
          ring
        · intro h2
          have hqsq : (q : ℤ) ^ 2 *
              (torusZeroCount Fq [evenCyclePullback Fq m hm F'] : ℤ) =
              (q : ℤ) * ((q : ℤ) *
                (torusZeroCount Fq [evenCyclePullback Fq m hm F'] : ℤ)) := by ring
          rw [hqsq, h2, ← hid]
          ring
      exact heq_iff.trans (ih_m.2.trans hprod_iff)
    · have hk2 : k = 2 := by omega
      have hm1 : m = 1 := by omega
      subst hm1
      have hN₀_le_and_eq :
          (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) ≤ (q - 1 : ℤ) ^ 2 ∧
            ((Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) = (q - 1 : ℤ) ^ 2 ↔
              ∏ j : Fin 2, α ⟨2 * j.1, by omega⟩ =
                (-1 : Fq) ^ 2 * ∏ j : Fin 2, α ⟨2 * j.1 + 1, by omega⟩) := by
        have hprod_cond :
            (α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq) = 0) ↔
              ∏ j : Fin 2, α ⟨2 * j.1, by omega⟩ =
                (-1 : Fq) ^ 2 * ∏ j : Fin 2, α ⟨2 * j.1 + 1, by omega⟩ := by
          rw [Fin.prod_univ_two, Fin.prod_univ_two]
          simp only [c₀, Units.val_mk0, k]
          have ha2 : α ⟨2, by omega⟩ ≠ 0 := hα _
          have hcan : (-α ⟨3, by omega⟩ / α ⟨2, by omega⟩) * α ⟨2, by omega⟩ =
              -α ⟨3, by omega⟩ := div_mul_cancel₀ _ ha2
          have hone : (-1 : Fq) ^ 2 = 1 := by ring
          rw [hone, one_mul]
          constructor
          · intro h0
            have hmul := congrArg (· * α ⟨2, by omega⟩) h0
            linear_combination hmul - α ⟨1, by omega⟩ * hcan
          · intro heq
            apply mul_right_cancel₀ ha2
            linear_combination heq + α ⟨1, by omega⟩ * hcan
        have hGH_iff (y : Fin 3 → Fqˣ) :
            (G y = 0 ∧ H y = 0) ↔
              (y ⟨2, by omega⟩ = c₀ * y ⟨0, by omega⟩ ∧
                α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq) = 0) := by
          have hy_eq : H y = 0 ↔ y ⟨2, by omega⟩ = c₀ * y ⟨0, by omega⟩ := hH_iff y
          have hG_formula :
              G y = α ⟨0, by omega⟩ * ((y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq)) +
                α ⟨1, by omega⟩ * ((y ⟨1, by omega⟩ : Fq) * (y ⟨2, by omega⟩ : Fq)) := by
            simp only [G, g, pathPoly_def, map_sum, MvPolynomial.smul_eval, map_mul,
              MvPolynomial.eval_X]
            have h2k : 2 * k - 1 - 1 = 2 := by omega
            have heq_sum :
                (∑ x : Fin (2 * k - 1 - 1),
                  β x * ((y ⟨x.1, by omega⟩ : Fq) * (y ⟨x.1 + 1, by omega⟩ : Fq))) =
                ∑ i : Fin 2,
                  α ⟨i.1, by omega⟩ * ((y ⟨i.1, by omega⟩ : Fq) * (y ⟨i.1 + 1, by omega⟩ : Fq)) :=
              Fintype.sum_equiv (finCongr h2k) _ _ fun _ ↦ rfl
            rw [heq_sum, Fin.sum_univ_two]
            rfl
          rw [hy_eq, hG_formula]
          constructor
          · rintro ⟨hyG, hyH⟩
            refine ⟨hyH, ?_⟩
            have hy2 : (y ⟨2, by omega⟩ : Fq) = (c₀ : Fq) * (y ⟨0, by omega⟩ : Fq) :=
              congrArg (fun u : Fqˣ ↦ (u : Fq)) hyH
            rw [hy2] at hyG
            have hfac :
                (y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq) *
                  (α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq)) = 0 := by
              calc (y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq) *
                    (α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq))
                  = α ⟨0, by omega⟩ * ((y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq)) +
                      α ⟨1, by omega⟩ * ((y ⟨1, by omega⟩ : Fq) *
                        ((c₀ : Fq) * (y ⟨0, by omega⟩ : Fq))) := by ring
                _ = 0 := hyG
            exact (mul_eq_zero.mp hfac).resolve_left
              (mul_ne_zero (y ⟨0, by omega⟩).ne_zero (y ⟨1, by omega⟩).ne_zero)
          · rintro ⟨hyH, hcond⟩
            refine ⟨?_, hyH⟩
            have hy2 : (y ⟨2, by omega⟩ : Fq) = (c₀ : Fq) * (y ⟨0, by omega⟩ : Fq) :=
              congrArg (fun u : Fqˣ ↦ (u : Fq)) hyH
            rw [hy2]
            calc α ⟨0, by omega⟩ * ((y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq)) +
                  α ⟨1, by omega⟩ * ((y ⟨1, by omega⟩ : Fq) *
                    ((c₀ : Fq) * (y ⟨0, by omega⟩ : Fq)))
                = (y ⟨0, by omega⟩ : Fq) * (y ⟨1, by omega⟩ : Fq) *
                    (α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq)) := by ring
              _ = 0 := by rw [hcond, mul_zero]
        by_cases hcond : α ⟨0, by omega⟩ + α ⟨1, by omega⟩ * (c₀ : Fq) = 0
        · have hcardN₀ : Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} = (q - 1) ^ 2 := by
            let e0 : {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} ≃ (Fqˣ × Fqˣ) :=
              { toFun := fun y ↦ ⟨y.1 ⟨0, by omega⟩, y.1 ⟨1, by omega⟩⟩
                invFun := fun p ↦ ⟨![p.1, p.2, c₀ * p.1], (hGH_iff _).mpr ⟨by simp, hcond⟩⟩
                left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
                  have hy2 := ((hGH_iff y.1).mp y.2).1
                  fin_cases j
                  · rfl
                  · rfl
                  · simpa using hy2.symm
                right_inv := fun p ↦ Prod.ext rfl rfl }
            rw [Nat.card_congr e0, Nat.card_prod, Nat.card_eq_fintype_card,
              Fintype.card_units, sq]
          have hcardN₀_int :
              (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) = (q - 1 : ℤ) ^ 2 := by
            have hq1 : 1 ≤ q := by omega
            exact_mod_cast hcardN₀
          refine ⟨le_of_eq hcardN₀_int, ?_⟩
          rw [hcardN₀_int, ← hprod_cond]
          exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
        · have hcardN₀ : Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} = 0 := by
            rw [Nat.card_eq_zero]
            left
            exact ⟨fun y ↦ hcond ((hGH_iff y.1).mp y.2).2⟩
          rw [hcardN₀]
          have hpos : (0 : ℤ) < (q - 1 : ℤ) ^ 2 := pow_pos (by omega) 2
          refine ⟨le_of_lt (by simpa using hpos), ?_⟩
          rw [← hprod_cond]
          exact ⟨fun heq ↦ absurd heq (ne_of_lt hpos), fun hc ↦ absurd hc hcond⟩
      have hbound :
          (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) ≤
            (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
              (q - 1 : ℤ) := by
        calc (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ)
            = (q : ℤ) ^ 2 * (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) +
                (q - 1 : ℤ) ^ (2 * k) - (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) -
                (q - 1 : ℤ) ^ 2 := by simpa [k] using hmain_eq
          _ ≤ (q : ℤ) ^ 2 * (q - 1 : ℤ) ^ 2 + (q - 1 : ℤ) ^ (2 * k) -
                (q : ℤ) * (q - 1 : ℤ) ^ (2 * k - 2) - (q - 1 : ℤ) ^ 2 := by
              gcongr; exact hN₀_le_and_eq.1
          _ = (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
                (q - 1 : ℤ) := by
              have hk2' : k = 2 := hk2
              rw [hk2']
              ring
      refine ⟨hbound, ?_⟩
      have heq_iff :
          (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
              (q - 1 : ℤ) ^ (2 * k) + (q : ℤ) ^ k * (q - 2 : ℤ) * (q - 1 : ℤ) +
                (q - 1 : ℤ) ↔
            (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) = (q - 1 : ℤ) ^ 2 := by
        have hmain2 :
            (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
              (q : ℤ) ^ 2 * (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ) +
                (q - 1 : ℤ) ^ 4 - (q : ℤ) * (q - 1 : ℤ) ^ 2 - (q - 1 : ℤ) ^ 2 := by
          simpa [k] using hmain_eq
        rw [hmain2]
        have hq2_ne : (q : ℤ) ^ 2 ≠ 0 := by positivity
        have hid :
            ((q - 1 : ℤ) ^ 4 + (q : ℤ) ^ 2 * (q - 2 : ℤ) * (q - 1 : ℤ) + (q - 1 : ℤ)) -
              ((q - 1 : ℤ) ^ 4 - (q : ℤ) * (q - 1 : ℤ) ^ 2 - (q - 1 : ℤ) ^ 2) =
              (q : ℤ) ^ 2 * (q - 1 : ℤ) ^ 2 := by ring
        constructor
        · intro h1
          apply mul_left_cancel₀ hq2_ne
          calc (q : ℤ) ^ 2 * (Nat.card {y : Fin 3 → Fqˣ // G y = 0 ∧ H y = 0} : ℤ)
              = ((q - 1 : ℤ) ^ 4 + (q : ℤ) ^ 2 * (q - 2 : ℤ) * (q - 1 : ℤ) + (q - 1 : ℤ)) -
                  ((q - 1 : ℤ) ^ 4 - (q : ℤ) * (q - 1 : ℤ) ^ 2 - (q - 1 : ℤ) ^ 2) := by
                linear_combination h1
            _ = (q : ℤ) ^ 2 * (q - 1 : ℤ) ^ 2 := hid
        · intro h2
          rw [h2]
          ring
      exact heq_iff.trans hN₀_le_and_eq.2

/-- Projective zero-set bound for a complete linear form $F$ with all $\alpha_i \neq 0$:
$\lvert Z(F) \cap X\rvert \le \frac{(q - 1)^{2k - 1} + q^k(q - 2) + 1}{q(q - 1)}$,
with equality iff $\prod_{j=0}^{k-1} \alpha_{2j} = (-1)^k \prod_{j=0}^{k-1} \alpha_{2j+1}$. -/
theorem card_zeroSet_completeLinearForm_le_and_eq_iff (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) (α : Fin (2 * k) → Fq) (hα : ∀ i, α i ≠ 0) :
    let q := Fintype.card Fq
    let F : MvPolynomial (Fin (2 * k)) Fq := ∑ i : Fin (2 * k), α i • MvPolynomial.X i
    Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} ≤
        ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1)) ∧
      (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} =
          ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1)) ↔
        ∏ j : Fin k, α ⟨2 * j.1, by omega⟩ =
          (-1 : Fq) ^ k * ∏ j : Fin k, α ⟨2 * j.1 + 1, by omega⟩) := by
  intro q F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hhom : F.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ (fun i ↦ α i • MvPolynomial.X i) 1 fun i _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X Fq i).C_mul (α i)
  have hbridge := card_zeroSet_evenCycleToricSet Fq hk hhom
  have htor := torusZeroCount_completeLinearForm_le_and_eq_iff Fq k hk α hα
  dsimp only at htor
  have hmul_int :
      (q : ℤ) * ((q : ℤ) - 1) ^ 2 *
          (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ) =
        (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) := by
    have hb : (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ) *
        ((q : ℤ) - 1) ^ 2 = (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) := by
      have hq1 : 1 ≤ q := by omega
      exact_mod_cast hbridge
    calc (q : ℤ) * ((q : ℤ) - 1) ^ 2 *
            (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ)
        = (q : ℤ) * ((Nat.card {P : ↥(evenCycleToricSet Fq k hk) //
            MvPolynomial.eval P.1.rep F = 0} : ℤ) * ((q : ℤ) - 1) ^ 2) := by ring
      _ = (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) := by rw [hb]
  have hdvd := completeLinearNumer_dvd q k hq2 (by omega)
  let M : ℕ := ((q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1) / (q * (q - 1))
  have hM_mul : q * (q - 1) * M = (q - 1) ^ (2 * k - 1) + q ^ k * (q - 2) + 1 :=
    Nat.mul_div_cancel' hdvd
  have hM_int :
      (q : ℤ) * ((q : ℤ) - 1) ^ 2 * (M : ℤ) =
        ((q : ℤ) - 1) ^ (2 * k) + (q : ℤ) ^ k * ((q : ℤ) - 2) * ((q : ℤ) - 1) +
          ((q : ℤ) - 1) := by
    have hM' : (q : ℤ) * ((q : ℤ) - 1) * (M : ℤ) =
        ((q : ℤ) - 1) ^ (2 * k - 1) + (q : ℤ) ^ k * ((q : ℤ) - 2) + 1 := by
      have hq1 : 1 ≤ q := by omega
      have hq2' : 2 ≤ q := hq2
      exact_mod_cast hM_mul
    calc (q : ℤ) * ((q : ℤ) - 1) ^ 2 * (M : ℤ)
        = ((q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) - 1) * (M : ℤ)) := by ring
      _ = ((q : ℤ) - 1) *
            (((q : ℤ) - 1) ^ (2 * k - 1) + (q : ℤ) ^ k * ((q : ℤ) - 2) + 1) := by
          rw [hM']
      _ = ((q : ℤ) - 1) ^ (2 * k) + (q : ℤ) ^ k * ((q : ℤ) - 2) * ((q : ℤ) - 1) +
            ((q : ℤ) - 1) := by
          rw [show ((q : ℤ) - 1) ^ (2 * k) = ((q : ℤ) - 1) ^ (2 * k - 1) * ((q : ℤ) - 1) by
            rw [← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]]
          ring
  have hpos_int : (0 : ℤ) < (q : ℤ) * ((q : ℤ) - 1) ^ 2 :=
    mul_pos (by omega) (pow_pos (by omega) 2)
  have hle_int :
      (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ) ≤
        (M : ℤ) := by
    apply le_of_mul_le_mul_left _ hpos_int
    rw [hmul_int, hM_int]
    exact htor.1
  have heq_iff :
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} = M ↔
        (q : ℤ) * (torusZeroCount Fq [evenCyclePullback Fq k hk F] : ℤ) =
          ((q : ℤ) - 1) ^ (2 * k) + (q : ℤ) ^ k * ((q : ℤ) - 2) * ((q : ℤ) - 1) +
            ((q : ℤ) - 1) := by
    constructor
    · intro h
      have h' :
          (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ) =
            (M : ℤ) := by exact_mod_cast h
      rw [← hmul_int, h', hM_int]
    · intro h
      have hmul :
          (q : ℤ) * ((q : ℤ) - 1) ^ 2 *
              (Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} : ℤ) =
            (q : ℤ) * ((q : ℤ) - 1) ^ 2 * (M : ℤ) := by
        rw [hmul_int, hM_int, h]
      exact_mod_cast mul_left_cancel₀ hpos_int.ne' hmul
  exact ⟨by exact_mod_cast hle_int, heq_iff.trans htor.2⟩

end CompleteLinearForm

end Papers.arxiv_2403_05445
