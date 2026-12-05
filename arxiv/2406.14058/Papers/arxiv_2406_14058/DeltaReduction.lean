module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14058.GeneralIrreducibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Reducibility of Finite Relations to Triads via Delta Decompositions

This module proves the finite-relation delta-decomposition reduction of Section 8 of Sergiy
Koshkin's *"Is Peirce's reduction thesis gerrymandered?"*
(`arXiv:2406.14058v1`): every finite `n`-ary relation (`n ≥ 3`), with no smallness bound on the
number of tuples, is reducible to triads and monads inside the negation-free
existential-conjunctive-disjunctive fragment (`∃, ∧, ∨`) of explicated first-order logic.

## Main declarations

- `Papers.arxiv_2406_14058.exists_existentialAndOr_of_finset`: every finite `n`-ary relation
  (`n ≥ 3`) is represented by a subtrivalent explicated first-order formula in the negation-free
  `∃, ∧, ∨` fragment (`ExplicatedFOL.IsExistentialAndOr`).
- `Papers.arxiv_2406_14058.finite_relation_generally_reducible_to_triads`: general reducibility
  `IsGenerallyReducibleTo R 3` of every finite `n`-ary relation (`n ≥ 3`).

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`, Section 8,
  `\eqref{deltadec}`, Figure `\ref{Delta}` a):
  `exists_existentialAndOr_of_finset`, `finite_relation_generally_reducible_to_triads`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

private def iterAnd {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) : ℕ → ExplicatedFOL D m
  | 0 => f 0
  | k + 1 => ExplicatedFOL.and (iterAnd f k) (f (k + 1))

private theorem eval_iterAnd {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ (k : ℕ) (env : Fin m → D), (iterAnd f k).eval env ↔ ∀ r ≤ k, (f r).eval env
  | 0, env => by
    dsimp only [iterAnd]
    exact ⟨fun h r hr ↦ by
             have hr0 : r = 0 := by omega
             subst hr0
             exact h,
           fun hall ↦ hall 0 (le_refl 0)⟩
  | k + 1, env => by
    dsimp only [iterAnd]
    rw [ExplicatedFOL.eval_and, eval_iterAnd f k env]
    constructor
    · rintro ⟨hprev, hnow⟩ r hr
      rcases Nat.of_le_succ hr with hle | rfl
      · exact hprev r hle
      · exact hnow
    · intro hall
      exact ⟨fun r hr ↦ hall r (Nat.le_succ_of_le hr), hall (k + 1) (le_refl _)⟩

private theorem varOcc_iterAnd {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ (k : ℕ) (v : Fin m), (iterAnd f k).varOcc v = ∑ r ∈ Finset.range (k + 1), (f r).varOcc v
  | 0, v => by simp [iterAnd]
  | k + 1, v => by
    dsimp only [iterAnd]
    rw [ExplicatedFOL.varOcc_and, varOcc_iterAnd f k v, ← Finset.sum_range_succ]

private theorem isBoundExplicated_iterAnd {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (iterAnd f k).IsBoundExplicated ↔ ∀ r ≤ k, (f r).IsBoundExplicated
  | 0 => by
    dsimp only [iterAnd]
    exact ⟨fun h r hr ↦ by
             have hr0 : r = 0 := by omega
             subst hr0
             exact h,
           fun hall ↦ hall 0 (le_refl 0)⟩
  | k + 1 => by
    dsimp only [iterAnd]
    rw [ExplicatedFOL.isBoundExplicated_and, isBoundExplicated_iterAnd f k]
    constructor
    · rintro ⟨hprev, hnow⟩ r hr
      rcases Nat.of_le_succ hr with hle | rfl
      · exact hprev r hle
      · exact hnow
    · intro hall
      exact ⟨fun r hr ↦ hall r (Nat.le_succ_of_le hr), hall (k + 1) (le_refl _)⟩

private theorem maxArity_iterAnd_le {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (iterAnd f k).maxArity ≤ 3 ↔ ∀ r ≤ k, (f r).maxArity ≤ 3
  | 0 => by
    dsimp only [iterAnd]
    exact ⟨fun h r hr ↦ by
             have hr0 : r = 0 := by omega
             subst hr0
             exact h,
           fun hall ↦ hall 0 (le_refl 0)⟩
  | k + 1 => by
    dsimp only [iterAnd]
    rw [ExplicatedFOL.maxArity_and, max_le_iff, maxArity_iterAnd_le f k]
    constructor
    · rintro ⟨hprev, hnow⟩ r hr
      rcases Nat.of_le_succ hr with hle | rfl
      · exact hprev r hle
      · exact hnow
    · intro hall
      exact ⟨fun r hr ↦ hall r (Nat.le_succ_of_le hr), hall (k + 1) (le_refl _)⟩

private def iterOr {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) : ℕ → ExplicatedFOL D m
  | 0 => f 0
  | k + 1 => ExplicatedFOL.or (iterOr f k) (f (k + 1))

private theorem eval_iterOr {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ (k : ℕ) (env : Fin m → D), (iterOr f k).eval env ↔ ∃ r ≤ k, (f r).eval env
  | 0, env => by
    dsimp only [iterOr]
    exact ⟨fun h ↦ ⟨0, le_refl 0, h⟩,
      fun ⟨r, hr, h⟩ ↦ by
        have hr0 : r = 0 := by omega
        subst hr0
        exact h⟩
  | k + 1, env => by
    dsimp only [iterOr]
    rw [ExplicatedFOL.eval_or, eval_iterOr f k env]
    constructor
    · rintro (⟨r, hr, h⟩ | hnow)
      · exact ⟨r, Nat.le_succ_of_le hr, h⟩
      · exact ⟨k + 1, le_refl _, hnow⟩
    · rintro ⟨r, hr, h⟩
      rcases Nat.of_le_succ hr with hle | rfl
      · exact Or.inl ⟨r, hle, h⟩
      · exact Or.inr h

private theorem varOcc_iterOr {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ (k : ℕ) (v : Fin m), (iterOr f k).varOcc v = ∑ r ∈ Finset.range (k + 1), (f r).varOcc v
  | 0, v => by simp [iterOr]
  | k + 1, v => by
    dsimp only [iterOr]
    rw [ExplicatedFOL.varOcc_or, varOcc_iterOr f k v, ← Finset.sum_range_succ]

private theorem isBoundExplicated_iterOr {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (iterOr f k).IsBoundExplicated ↔ ∀ r ≤ k, (f r).IsBoundExplicated
  | 0 => by
    dsimp only [iterOr]
    exact ⟨fun h r hr ↦ by
             have hr0 : r = 0 := by omega
             subst hr0
             exact h,
           fun hall ↦ hall 0 (le_refl 0)⟩
  | k + 1 => by
    dsimp only [iterOr]
    rw [ExplicatedFOL.isBoundExplicated_or, isBoundExplicated_iterOr f k]
    constructor
    · rintro ⟨hprev, hnow⟩ r hr
      rcases Nat.of_le_succ hr with hle | rfl
      · exact hprev r hle
      · exact hnow
    · intro hall
      exact ⟨fun r hr ↦ hall r (Nat.le_succ_of_le hr), hall (k + 1) (le_refl _)⟩

private theorem maxArity_iterOr_le {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (iterOr f k).maxArity ≤ 3 ↔ ∀ r ≤ k, (f r).maxArity ≤ 3
  | 0 => by
    dsimp only [iterOr]
    exact ⟨fun h r hr ↦ by
             have hr0 : r = 0 := by omega
             subst hr0
             exact h,
           fun hall ↦ hall 0 (le_refl 0)⟩
  | k + 1 => by
    dsimp only [iterOr]
    rw [ExplicatedFOL.maxArity_or, max_le_iff, maxArity_iterOr_le f k]
    constructor
    · rintro ⟨hprev, hnow⟩ r hr
      rcases Nat.of_le_succ hr with hle | rfl
      · exact hprev r hle
      · exact hnow
    · intro hall
      exact ⟨fun r hr ↦ hall r (Nat.le_succ_of_le hr), hall (k + 1) (le_refl _)⟩

private def consEnvDR {D : Type u} {n q : ℕ} (env : Fin n → D) (y : Fin q → D) :
    Fin (n + q) → D :=
  fun i ↦ if h : i.1 < q then y ⟨i.1, h⟩ else env ⟨i.1 - q, by omega⟩

private def wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ}, ExplicatedFOL D (n + q) → ExplicatedFOL D n
  | 0, ψ => ψ
  | _ + 1, ψ => wrapExistsDR (ExplicatedFOL.exists_ ψ)

private theorem eval_wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ} (ψ : ExplicatedFOL D (n + q)) (env : Fin n → D),
      (wrapExistsDR ψ).eval env ↔ ∃ y : Fin q → D, ψ.eval (consEnvDR env y)
  | 0, ψ, env => by
    dsimp only [wrapExistsDR]
    exact ⟨fun h ↦ ⟨Fin.elim0, by convert h using 1; ext i; simp [consEnvDR]⟩,
      fun ⟨_, hy⟩ ↦ by convert hy using 1; ext i; simp [consEnvDR]⟩
  | q + 1, ψ, env => by
    dsimp only [wrapExistsDR]
    rw [eval_wrapExistsDR (ExplicatedFOL.exists_ ψ) env]
    simp only [ExplicatedFOL.eval_exists]
    constructor
    · rintro ⟨y', t, h⟩
      refine ⟨Fin.cons t y', ?_⟩
      convert h using 1; ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [consEnvDR]
      · rw [Fin.cons_succ]
        dsimp only [consEnvDR, Fin.val_succ]
        by_cases hj : j.1 < q
        · have hj1 : j.1 + 1 < q + 1 := Nat.succ_lt_succ hj
          rw [dite_eq_left hj1, dite_eq_left hj]
          exact Fin.cons_succ (α := fun _ ↦ D) t y' ⟨j.1, hj⟩
        · have hj1 : ¬ j.1 + 1 < q + 1 := by omega
          rw [dite_eq_right hj1, dite_eq_right hj]
          congr 1; exact Fin.ext (by dsimp only; omega)
    · rintro ⟨y, h⟩
      refine ⟨Fin.tail y, y 0, ?_⟩
      convert h using 1; ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [consEnvDR]
      · rw [Fin.cons_succ]
        dsimp only [consEnvDR, Fin.val_succ, Fin.tail]
        by_cases hj : j.1 < q
        · have hj1 : j.1 + 1 < q + 1 := Nat.succ_lt_succ hj
          rw [dite_eq_left hj, dite_eq_left hj1]
          exact congrArg y (Fin.ext rfl)
        · have hj1 : ¬ j.1 + 1 < q + 1 := by omega
          rw [dite_eq_right hj, dite_eq_right hj1]
          congr 1; exact Fin.ext (by dsimp only; omega)

private theorem varOcc_wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ} (ψ : ExplicatedFOL D (n + q)) (v : Fin n),
      (wrapExistsDR ψ).varOcc v = ψ.varOcc ⟨q + v.1, by omega⟩
  | 0, _, _ => by
    dsimp only [wrapExistsDR]
    congr 1; exact Fin.ext (by dsimp only; omega)
  | q + 1, ψ, v => by
    dsimp only [wrapExistsDR]
    rw [varOcc_wrapExistsDR (ExplicatedFOL.exists_ ψ) v]
    simp only [ExplicatedFOL.varOcc_exists]
    congr 1; exact Fin.ext (by dsimp only [Fin.val_succ]; omega)

private theorem isBoundExplicated_wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ} (ψ : ExplicatedFOL D (n + q)),
      (wrapExistsDR ψ).IsBoundExplicated ↔
        ψ.IsBoundExplicated ∧ ∀ w : Fin q, ψ.varOcc ⟨w.1, by omega⟩ ≤ 2
  | 0, ψ => ⟨fun h ↦ ⟨h, fun w ↦ Fin.elim0 w⟩, fun h ↦ h.1⟩
  | q + 1, ψ => by
    dsimp only [wrapExistsDR]
    rw [isBoundExplicated_wrapExistsDR (ExplicatedFOL.exists_ ψ)]
    simp only [ExplicatedFOL.isBoundExplicated_exists, ExplicatedFOL.varOcc_exists]
    constructor
    · rintro ⟨⟨h0, hbound⟩, hall⟩
      refine ⟨hbound, fun w ↦ ?_⟩
      refine Fin.cases h0 (fun w' ↦ ?_) w
      convert hall w' using 2; exact Fin.ext rfl
    · rintro ⟨hbound, hall⟩
      refine ⟨⟨hall 0, hbound⟩, fun w' ↦ ?_⟩
      convert hall w'.succ using 2; exact Fin.ext rfl

private theorem maxArity_wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ} (ψ : ExplicatedFOL D (n + q)), (wrapExistsDR ψ).maxArity = ψ.maxArity
  | 0, _ => rfl
  | _ + 1, ψ => maxArity_wrapExistsDR (ExplicatedFOL.exists_ ψ)

private theorem singleton_inj {m : ℕ} (u : Fin m) : Function.Injective (![u] : Fin 1 → Fin m) :=
  fun a b _ ↦ Subsingleton.elim a b

private theorem pair_inj {m : ℕ} {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) :
    Function.Injective (![u₁, u₂] : Fin 2 → Fin m) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact False.elim (hne h) | exact False.elim (hne h.symm))

private theorem triple_inj {m : ℕ} {u₁ u₂ u₃ : Fin m}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    Function.Injective (![u₁, u₂, u₃] : Fin 3 → Fin m) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact False.elim (h12 h) | exact False.elim (h12 h.symm) |
      exact False.elim (h13 h) | exact False.elim (h13 h.symm) |
      exact False.elim (h23 h) | exact False.elim (h23 h.symm))

private lemma varOcc_singleton_atom {D : Type u} {m : ℕ} (P : Relation D 1) (u v : Fin m)
    {hinj : Function.Injective (![u] : Fin 1 → Fin m)} :
    (ExplicatedFOL.atom P ![u] hinj).varOcc v =
      if v = u then 1 else 0 := by
  rw [ExplicatedFOL.varOcc_atom]
  by_cases hv : v = u
  · rw [ite_eq_left hv]
    have hfilt :
        (Finset.univ.filter (fun i : Fin 1 ↦ (![u] : Fin 1 → Fin m) i = v)) = Finset.univ := by
      ext i; fin_cases i; simp [hv]
    rw [hfilt]; simp
  · rw [ite_eq_right hv]
    have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ (![u] : Fin 1 → Fin m) i = v)) = ∅ := by
      ext i; fin_cases i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_fin_one,
        Finset.notMem_empty, iff_false]
      exact Ne.symm hv
    rw [hfilt]; simp

private lemma varOcc_pair_atom {D : Type u} {m : ℕ} (P : Relation D 2) (u₁ u₂ v : Fin m)
    (hne : u₁ ≠ u₂) {hinj : Function.Injective (![u₁, u₂] : Fin 2 → Fin m)} :
    (ExplicatedFOL.atom P ![u₁, u₂] hinj).varOcc v =
    (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0) := by
  have huniv2 : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i; fin_cases i <;> simp
  rw [ExplicatedFOL.varOcc_atom, huniv2, Finset.filter_insert, Finset.filter_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h1 : v = u₁
  · subst h1
    have h2' : v ≠ u₂ := hne
    by_cases h2 : u₂ = v <;> simp [h2, h2']
  · have h1' : u₁ ≠ v := Ne.symm h1
    by_cases h2 : v = u₂
    · subst h2; simp [h1, h1']
    · have h2' : u₂ ≠ v := Ne.symm h2
      simp [h1, h1', h2, h2']

private lemma varOcc_triple_atom {D : Type u} {m : ℕ} (P : Relation D 3) (u₁ u₂ u₃ v : Fin m)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    {hinj : Function.Injective (![u₁, u₂, u₃] : Fin 3 → Fin m)} :
    (ExplicatedFOL.atom P ![u₁, u₂, u₃] hinj).varOcc v =
    (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0) + (if v = u₃ then 1 else 0) := by
  have huniv3 : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by
    ext i; fin_cases i <;> simp
  rw [ExplicatedFOL.varOcc_atom, huniv3, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  by_cases h1 : v = u₁
  · subst h1
    have h2' : v ≠ u₂ := h12
    have h3' : v ≠ u₃ := h13
    by_cases h2 : u₂ = v <;> by_cases h3 : u₃ = v <;> simp [h2, h2', h3, h3']
  · have h1' : u₁ ≠ v := Ne.symm h1
    by_cases h2 : v = u₂
    · subst h2
      have h3' : v ≠ u₃ := h23
      by_cases h3 : u₃ = v <;> simp [h1, h1', h3, h3']
    · have h2' : u₂ ≠ v := Ne.symm h2
      by_cases h3 : v = u₃
      · subst h3; simp [h1, h1', h2, h2']
      · have h3' : u₃ ≠ v := Ne.symm h3
        simp [h1, h1', h2, h2', h3, h3']

private lemma sum_add4 {ι : Type*} (s : Finset ι) (f₁ f₂ f₃ f₄ : ι → ℕ) :
    (∑ x ∈ s, (f₁ x + f₂ x + f₃ x + f₄ x)) =
      (∑ x ∈ s, f₁ x) + (∑ x ∈ s, f₂ x) + ((∑ x ∈ s, f₃ x) + (∑ x ∈ s, f₄ x)) := by
  simp only [Finset.sum_add_distrib, Nat.add_assoc]

private def drN (n k : ℕ) : ℕ := n * (k + 1) + n * k

private def drIdxCopy (n k : ℕ) (i : Fin n) (r : Fin (k + 1)) : Fin (n + drN n k) :=
  ⟨r.1 * n + i.1, by
    have hr : r.1 ≤ k := Nat.le_of_lt_succ r.2
    have hi : i.1 < n := i.2
    dsimp only [drN]; nlinarith⟩

private def drIdxChain (n k : ℕ) (i : Fin n) (s : Fin k) : Fin (n + drN n k) :=
  ⟨n * (k + 1) + s.1 * n + i.1, by
    have hs : s.1 + 1 ≤ k := s.2
    have hi : i.1 < n := i.2
    dsimp only [drN]; nlinarith⟩

private def drIdxFree (n k : ℕ) (i : Fin n) : Fin (n + drN n k) :=
  ⟨drN n k + i.1, by omega⟩

private lemma drIdxCopy_inj {n k : ℕ} {i₁ i₂ : Fin n} {r₁ r₂ : Fin (k + 1)}
    (h : drIdxCopy n k i₁ r₁ = drIdxCopy n k i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  simp only [drIdxCopy, Fin.mk.injEq] at h
  have hi1 := i₁.2; have hi2 := i₂.2; have hr1 := r₁.2; have hr2 := r₂.2
  have hr : r₁.1 = r₂.1 := by nlinarith
  rw [hr] at h
  exact ⟨Fin.ext (by omega), Fin.ext hr⟩

private lemma drIdxChain_inj {n k : ℕ} {i₁ i₂ : Fin n} {s₁ s₂ : Fin k}
    (h : drIdxChain n k i₁ s₁ = drIdxChain n k i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  simp only [drIdxChain, Fin.mk.injEq] at h
  have hi1 := i₁.2; have hi2 := i₂.2; have hs1 := s₁.2; have hs2 := s₂.2
  have hs : s₁.1 = s₂.1 := by nlinarith
  rw [hs] at h
  exact ⟨Fin.ext (by omega), Fin.ext hs⟩

private lemma drCopy_ne_chain {n k : ℕ} (i₁ : Fin n) (r : Fin (k + 1)) (i₂ : Fin n) (s : Fin k) :
    drIdxCopy n k i₁ r ≠ drIdxChain n k i₂ s := by
  intro h
  simp only [drIdxCopy, drIdxChain, Fin.mk.injEq] at h
  have hi1 := i₁.2; have hr : r.1 ≤ k := Nat.le_of_lt_succ r.2
  nlinarith

private lemma drCopy_ne_free {n k : ℕ} (i₁ : Fin n) (r : Fin (k + 1)) (i₂ : Fin n) :
    drIdxCopy n k i₁ r ≠ drIdxFree n k i₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [drIdxCopy, drIdxFree, drN] at hv
  have hi1 := i₁.2; have hr : r.1 ≤ k := Nat.le_of_lt_succ r.2
  nlinarith

private lemma drChain_ne_free {n k : ℕ} (i₁ : Fin n) (s : Fin k) (i₂ : Fin n) :
    drIdxChain n k i₁ s ≠ drIdxFree n k i₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [drIdxChain, drIdxFree, drN] at hv
  have hi1 := i₁.2; have hs : s.1 + 1 ≤ k := s.2
  nlinarith

private theorem isExistentialAndOr_iterAnd {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (∀ r ≤ k, (f r).IsExistentialAndOr) → (iterAnd f k).IsExistentialAndOr
  | 0, hall => hall 0 (le_refl 0)
  | k + 1, hall =>
    ExplicatedFOL.IsExistentialAndOr.and
      (isExistentialAndOr_iterAnd f k (fun r hr ↦ hall r (Nat.le_succ_of_le hr)))
      (hall (k + 1) (le_refl _))

private theorem isExistentialAndOr_iterOr {D : Type u} {m : ℕ} (f : ℕ → ExplicatedFOL D m) :
    ∀ k : ℕ, (∀ r ≤ k, (f r).IsExistentialAndOr) → (iterOr f k).IsExistentialAndOr
  | 0, hall => hall 0 (le_refl 0)
  | k + 1, hall =>
    ExplicatedFOL.IsExistentialAndOr.or
      (isExistentialAndOr_iterOr f k (fun r hr ↦ hall r (Nat.le_succ_of_le hr)))
      (hall (k + 1) (le_refl _))

private theorem isExistentialAndOr_wrapExistsDR {D : Type u} {n : ℕ} :
    ∀ {q : ℕ} (ψ : ExplicatedFOL D (n + q)),
      ψ.IsExistentialAndOr → (wrapExistsDR ψ).IsExistentialAndOr
  | 0, _, hψ => hψ
  | _ + 1, ψ, hψ =>
    isExistentialAndOr_wrapExistsDR (ExplicatedFOL.exists_ ψ)
      (ExplicatedFOL.IsExistentialAndOr.exists_ hψ)

/-- **Negation-free general reducibility for finite relations**: every finite `n`-ary relation
(`n ≥ 3`), with no smallness bound on the number of tuples, is represented by a subtrivalent
explicated first-order formula built exclusively from atomic predicates, `∧`, `∨`, and `∃`. -/
theorem exists_existentialAndOr_of_finset {D : Type u} {n : ℕ} (hn : 3 ≤ n)
    {R : Relation D n} (S : Finset (Fin n → D)) (hS : ∀ x : Fin n → D, R x ↔ x ∈ S) :
    ∃ φ : ExplicatedFOL D n,
      φ.IsExplicated ∧ φ.IsExistentialAndOr ∧ φ.maxArity ≤ 3 ∧ φ.eval = R := by
  by_cases hemp : S = ∅
  · subst hemp
    let emptyF : ExplicatedFOL D n :=
      ExplicatedFOL.exists_
        (ExplicatedFOL.atom (fun _ : Fin 1 → D ↦ False) ![0] (singleton_inj 0))
    refine ⟨emptyF, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [emptyF, ExplicatedFOL.isBoundExplicated_exists,
        ExplicatedFOL.isBoundExplicated_atom, varOcc_singleton_atom, ↓reduceIte, Nat.one_le_ofNat,
        and_true]
    · intro v
      simp only [emptyF, ExplicatedFOL.varOcc_exists]
      rw [varOcc_singleton_atom, ite_eq_right (Fin.succ_ne_zero v)]
      omega
    · exact ExplicatedFOL.IsExistentialAndOr.exists_ (ExplicatedFOL.IsExistentialAndOr.atom _ _ _)
    · simp only [emptyF, ExplicatedFOL.maxArity_exists, ExplicatedFOL.maxArity_atom]
      omega
    · ext x
      simp only [emptyF, ExplicatedFOL.eval_exists, ExplicatedFOL.eval_atom, exists_false, hS,
        Finset.notMem_empty]
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := S.card
    have hm : 1 ≤ m := hne.card_pos
    let tup : Fin m → (Fin n → D) := fun r ↦ (S.equivFin.symm r).1
    obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    let N := drN n k
    let idxCopy := drIdxCopy n k
    let idxChain := drIdxChain n k
    let idxFree := drIdxFree n k
    have hidxCopy_inj : ∀ {i₁ i₂ r₁ r₂}, idxCopy i₁ r₁ = idxCopy i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂ :=
      drIdxCopy_inj
    have hidxChain_inj : ∀ {i₁ i₂ s₁ s₂}, idxChain i₁ s₁ = idxChain i₂ s₂ → i₁ = i₂ ∧ s₁ = s₂ :=
      drIdxChain_inj
    have hcopy_ne_chain : ∀ i₁ r i₂ s, idxCopy i₁ r ≠ idxChain i₂ s := drCopy_ne_chain
    have hcopy_ne_free : ∀ i₁ r i₂, idxCopy i₁ r ≠ idxFree i₂ := drCopy_ne_free
    have hchain_ne_free : ∀ i₁ s i₂, idxChain i₁ s ≠ idxFree i₂ := drChain_ne_free
    let deltaAtom (r : Fin (k + 1)) (j : ℕ) : ExplicatedFOL D (n + N) :=
      if hj : j < n then
        ExplicatedFOL.atom (deltaMonad (tup ⟨r.1, by omega⟩ ⟨j, hj⟩))
          ![idxCopy ⟨j, hj⟩ r] (singleton_inj _)
      else
        ExplicatedFOL.atom (deltaMonad (tup ⟨r.1, by omega⟩ ⟨0, by omega⟩))
          ![idxCopy ⟨0, by omega⟩ r] (singleton_inj _)
    let tupleConj (r : Fin (k + 1)) : ExplicatedFOL D (n + N) :=
      iterAnd (deltaAtom r) (n - 1)
    have htupleConj_eval : ∀ (r : Fin (k + 1)) (env : Fin (n + N) → D),
        (tupleConj r).eval env ↔ ∀ i : Fin n, env (idxCopy i r) = tup ⟨r.1, by omega⟩ i := by
      intro r env
      dsimp only [tupleConj]
      rw [eval_iterAnd]
      constructor
      · intro hall i
        have hi := hall i.1 (by omega)
        dsimp only [deltaAtom] at hi
        rw [dite_eq_left i.2, ExplicatedFOL.eval_atom, deltaMonad_def, pluridentity_two_iff] at hi
        simp only [Matrix.cons_val_fin_one] at hi
        exact hi.symm
      · intro hall j hj
        have hjn : j < n := by omega
        dsimp only [deltaAtom]
        rw [dite_eq_left hjn, ExplicatedFOL.eval_atom, deltaMonad_def, pluridentity_two_iff]
        simp only [Matrix.cons_val_fin_one]
        exact (hall ⟨j, hjn⟩).symm
    have htupleConj_occ : ∀ (r : Fin (k + 1)) (v : Fin (n + N)),
        (tupleConj r).varOcc v = if ∃ i : Fin n, v = idxCopy i r then 1 else 0 := by
      intro r v
      dsimp only [tupleConj]
      rw [varOcc_iterAnd]
      have hterm : ∀ j ∈ Finset.range (n - 1 + 1),
          (deltaAtom r j).varOcc v = if hjn : j < n then
            if v = idxCopy ⟨j, hjn⟩ r then 1 else 0 else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjn : j < n := by omega
        dsimp only [deltaAtom]
        rw [dite_eq_left hjn, dite_eq_left hjn, varOcc_singleton_atom]
      rw [Finset.sum_congr rfl hterm]
      by_cases hex : ∃ i : Fin n, v = idxCopy i r
      · obtain ⟨i, rfl⟩ := hex
        rw [ite_eq_left ⟨i, rfl⟩, Finset.sum_eq_single i.1]
        · rw [dite_eq_left i.2, ite_eq_left rfl]
        · intro j hj hne_j
          rw [Finset.mem_range] at hj
          have hjn : j < n := by omega
          rw [dite_eq_left hjn, ite_eq_right]
          intro heq
          obtain ⟨hi_eq, _⟩ := hidxCopy_inj heq
          exact hne_j (congrArg Fin.val hi_eq).symm
        · intro hnot
          rw [Finset.mem_range] at hnot
          omega
      · rw [ite_eq_right hex, Finset.sum_eq_zero]
        intro j hj
        rw [Finset.mem_range] at hj
        have hjn : j < n := by omega
        rw [dite_eq_left hjn, ite_eq_right (fun h ↦ hex ⟨⟨j, hjn⟩, h⟩)]
    let allTuplesDisj : ExplicatedFOL D (n + N) :=
      iterOr (fun r ↦ if hr : r < k + 1 then tupleConj ⟨r, hr⟩ else tupleConj ⟨0, Nat.succ_pos k⟩) k
    have hallTuples_eval : ∀ env : Fin (n + N) → D,
        allTuplesDisj.eval env ↔ ∃ r : Fin (k + 1), (tupleConj r).eval env := by
      intro env
      dsimp only [allTuplesDisj]
      rw [eval_iterOr]
      constructor
      · rintro ⟨r, hr, h⟩
        have hrk : r < k + 1 := Nat.lt_succ_of_le hr
        rw [dite_eq_left hrk] at h
        exact ⟨⟨r, hrk⟩, h⟩
      · rintro ⟨r, h⟩
        refine ⟨r.1, Nat.le_of_lt_succ r.2, ?_⟩
        rw [dite_eq_left r.2]
        exact h
    have hallTuples_occ : ∀ v : Fin (n + N),
        allTuplesDisj.varOcc v =
          if ∃ (i : Fin n) (r : Fin (k + 1)), v = idxCopy i r then 1 else 0 := by
      intro v
      dsimp only [allTuplesDisj]
      rw [varOcc_iterOr]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (if hr : r < k + 1 then tupleConj ⟨r, hr⟩ else tupleConj ⟨0, Nat.succ_pos k⟩).varOcc v =
          if hr : r < k + 1 then if ∃ i : Fin n, v = idxCopy i ⟨r, hr⟩ then 1 else 0 else 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [dite_eq_left hr, dite_eq_left hr, htupleConj_occ]
      rw [Finset.sum_congr rfl hterm]
      by_cases hex : ∃ (i : Fin n) (r : Fin (k + 1)), v = idxCopy i r
      · obtain ⟨i, r, rfl⟩ := hex
        rw [ite_eq_left ⟨i, r, rfl⟩, Finset.sum_eq_single r.1]
        · rw [dite_eq_left r.2, ite_eq_left ⟨i, rfl⟩]
        · intro s hs hne_s
          rw [Finset.mem_range] at hs
          rw [dite_eq_left hs, ite_eq_right]
          rintro ⟨i', heq⟩
          obtain ⟨_, hr_eq⟩ := hidxCopy_inj heq
          exact hne_s (congrArg Fin.val hr_eq).symm
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr r.2))
      · rw [ite_eq_right hex, Finset.sum_eq_zero]
        intro r hr
        rw [Finset.mem_range] at hr
        rw [dite_eq_left hr, ite_eq_right (fun ⟨i, hi⟩ ↦ hex ⟨i, ⟨r, hr⟩, hi⟩)]
    let fanoutStep (i : Fin n) (s : ℕ) : ExplicatedFOL D (n + N) :=
      if hs : s < k then
        let leftV := if hs0 : s = 0 then idxFree i else idxChain i ⟨s - 1, by omega⟩
        ExplicatedFOL.atom (pluridentity D 3)
          ![leftV, idxCopy i ⟨s, Nat.lt_succ_of_lt hs⟩, idxChain i ⟨s, hs⟩]
          (triple_inj
            (by
              dsimp only [leftV]; split_ifs with hs0
              · exact (hcopy_ne_free i _ i).symm
              · exact (hcopy_ne_chain i _ i _).symm)
            (by
              dsimp only [leftV]; split_ifs with hs0
              · exact (hchain_ne_free i _ i).symm
              · intro h; have := congrArg Fin.val (hidxChain_inj h).2; dsimp only at this; omega)
            (hcopy_ne_chain i _ i _))
      else if hk0 : k = 0 then
        ExplicatedFOL.atom (pluridentity D 2) ![idxFree i, idxCopy i ⟨0, Nat.succ_pos k⟩]
          (pair_inj (hcopy_ne_free i _ i).symm)
      else
        ExplicatedFOL.atom (pluridentity D 2)
          ![idxChain i ⟨k - 1, by omega⟩, idxCopy i ⟨k, Nat.lt_succ_self k⟩]
          (pair_inj (hcopy_ne_chain i _ i _).symm)
    let coordFanout (i : Fin n) : ExplicatedFOL D (n + N) :=
      if hk0 : k = 0 then
        ExplicatedFOL.atom (pluridentity D 2) ![idxFree i, idxCopy i ⟨0, Nat.succ_pos k⟩]
          (pair_inj (hcopy_ne_free i _ i).symm)
      else
        iterAnd (fanoutStep i) k
    have hcoordFanout_eval : ∀ (i : Fin n) (env : Fin (n + N) → D),
        (coordFanout i).eval env ↔
          (∀ r : Fin (k + 1), env (idxCopy i r) = env (idxFree i)) ∧
          (∀ s : Fin k, env (idxChain i s) = env (idxFree i)) := by
      intro i env
      dsimp only [coordFanout]
      by_cases hk0 : k = 0
      · rw [dite_eq_left hk0, ExplicatedFOL.eval_atom]
        have hvec :
            (fun j ↦ env (![idxFree i, idxCopy i ⟨0, Nat.succ_pos k⟩] j)) =
              ![env (idxFree i), env (idxCopy i ⟨0, Nat.succ_pos k⟩)] := by
          ext j; fin_cases j <;> rfl
        rw [hvec, pluridentity_two_iff]
        exact ⟨fun h ↦ ⟨fun r ↦ by
            have : r = ⟨0, Nat.succ_pos k⟩ := Fin.ext (by omega)
            rw [this]
            exact h.symm,
          fun s ↦ False.elim (Nat.not_lt_zero s.1 (hk0 ▸ s.2))⟩,
          fun ⟨hr, _⟩ ↦ (hr ⟨0, Nat.succ_pos k⟩).symm⟩
      · rw [dite_eq_right hk0, eval_iterAnd]
        constructor
        · intro hall
          have hchain : ∀ (s : ℕ) (hs : s < k),
              env (idxCopy i ⟨s, Nat.lt_succ_of_lt hs⟩) = env (idxFree i) ∧
              env (idxChain i ⟨s, hs⟩) = env (idxFree i) := by
            intro s
            induction s with
            | zero =>
              intro hs0
              have h0 := hall 0 (Nat.zero_le k)
              dsimp only [fanoutStep] at h0
              rw [dite_eq_left hs0, ExplicatedFOL.eval_atom] at h0
              have h01 : env (idxFree i) = env (idxCopy i ⟨0, Nat.lt_succ_of_lt hs0⟩) := h0 0 1
              have h02 : env (idxFree i) = env (idxChain i ⟨0, hs0⟩) := h0 0 2
              exact ⟨h01.symm, h02.symm⟩
            | succ s' ihs =>
              intro hs'
              obtain ⟨_, hprev⟩ := ihs (by omega)
              have hs1 := hall (s' + 1) (Nat.le_of_lt hs')
              dsimp only [fanoutStep] at hs1
              rw [dite_eq_left hs', ExplicatedFOL.eval_atom] at hs1
              have h01 : env (idxChain i ⟨s', by omega⟩) =
                  env (idxCopy i ⟨s' + 1, Nat.lt_succ_of_lt hs'⟩) := hs1 0 1
              have h02 : env (idxChain i ⟨s', by omega⟩) =
                  env (idxChain i ⟨s' + 1, hs'⟩) := hs1 0 2
              exact ⟨h01.symm.trans hprev, h02.symm.trans hprev⟩
          refine ⟨fun r ↦ ?_, fun s ↦ (hchain s.1 s.2).2⟩
          by_cases hrk : r.1 < k
          · have hr' : r = ⟨r.1, Nat.lt_succ_of_lt hrk⟩ := Fin.ext rfl
            rw [hr']; exact (hchain r.1 hrk).1
          · have hrk_le : r.1 ≤ k := Nat.le_of_lt_succ r.2
            have hr' : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
            have hlast := hall k (le_refl k)
            dsimp only [fanoutStep] at hlast
            rw [dite_eq_right (Nat.lt_irrefl k), dite_eq_right hk0,
              ExplicatedFOL.eval_atom] at hlast
            have h01 : env (idxChain i ⟨k - 1, by omega⟩) =
                env (idxCopy i ⟨k, Nat.lt_succ_self k⟩) := hlast 0 1
            rw [hr', ← h01]
            exact (hchain (k - 1) (by omega)).2
        · rintro ⟨hcopy, hchain⟩ s hsk
          dsimp only [fanoutStep]
          by_cases hs : s < k
          · rw [dite_eq_left hs, ExplicatedFOL.eval_atom]
            let leftV := if hs0 : s = 0 then idxFree i else idxChain i ⟨s - 1, by omega⟩
            have hvec :
                (fun j ↦ env (![leftV, idxCopy i ⟨s, Nat.lt_succ_of_lt hs⟩,
                  idxChain i ⟨s, hs⟩] j)) =
                  ![env leftV, env (idxCopy i ⟨s, Nat.lt_succ_of_lt hs⟩),
                    env (idxChain i ⟨s, hs⟩)] := by
              ext j; fin_cases j <;> rfl
            rw [hvec, pluridentity_three_iff]
            dsimp only [leftV]
            by_cases hs0 : s = 0
            · subst hs0
              simp only [↓reduceDIte]
              exact ⟨(hcopy ⟨0, Nat.lt_succ_of_lt hs⟩).symm,
                (hcopy ⟨0, Nat.lt_succ_of_lt hs⟩).trans (hchain ⟨0, hs⟩).symm⟩
            · simp only [hs0, ↓reduceDIte]
              exact ⟨(hchain ⟨s - 1, by omega⟩).trans (hcopy ⟨s, Nat.lt_succ_of_lt hs⟩).symm,
                (hcopy ⟨s, Nat.lt_succ_of_lt hs⟩).trans (hchain ⟨s, hs⟩).symm⟩
          · rw [dite_eq_right hs, dite_eq_right hk0, ExplicatedFOL.eval_atom, pluridentity_def]
            intro p q
            have hstep := (hchain ⟨k - 1, by omega⟩).trans (hcopy ⟨k, Nat.lt_succ_self k⟩).symm
            match p, q with
            | ⟨0, _⟩, ⟨0, _⟩ => rfl
            | ⟨0, _⟩, ⟨1, _⟩ => exact hstep
            | ⟨1, _⟩, ⟨0, _⟩ => exact hstep.symm
            | ⟨1, _⟩, ⟨1, _⟩ => rfl
    have hcoordFanout_occ : ∀ (i : Fin n) (v : Fin (n + N)),
        (coordFanout i).varOcc v =
          (if v = idxFree i then 1 else 0) +
          (if ∃ r : Fin (k + 1), v = idxCopy i r then 1 else 0) +
          (if ∃ s : Fin k, v = idxChain i s then 2 else 0) := by
      intro i v
      dsimp only [coordFanout]
      by_cases hk0 : k = 0
      · rw [dite_eq_left hk0, varOcc_pair_atom _ _ _ _ (fun h ↦ hcopy_ne_free i _ i h.symm)]
        have hnotch : ¬ ∃ s : Fin k, v = idxChain i s := by
          rintro ⟨s, _⟩; exact Nat.not_lt_zero s.1 (hk0 ▸ s.2)
        simp only [ite_eq_right hnotch, Nat.add_zero]
        congr 1
        by_cases hvc : v = idxCopy i ⟨0, Nat.succ_pos k⟩
        · rw [ite_eq_left hvc, ite_eq_left ⟨⟨0, Nat.succ_pos k⟩, hvc⟩]
        · rw [ite_eq_right hvc, ite_eq_right (fun ⟨r, hr⟩ ↦ hvc (hr.trans (by
            have : r = ⟨0, Nat.succ_pos k⟩ := Fin.ext (by omega); rw [this])))]
      · rw [dite_eq_right hk0, varOcc_iterAnd]
        have hterm : ∀ s ∈ Finset.range (k + 1),
            (fanoutStep i s).varOcc v =
            (if s = 0 ∧ v = idxFree i then 1 else 0) +
            (if ∃ r : Fin (k + 1), r.1 = s ∧ v = idxCopy i r then 1 else 0) +
            (if ∃ sc : Fin k, sc.1 = s ∧ v = idxChain i sc then 1 else 0) +
            (if ∃ sc : Fin k, sc.1 + 1 = s ∧ v = idxChain i sc then 1 else 0) := by
          intro s hs
          rw [Finset.mem_range] at hs
          dsimp only [fanoutStep]
          by_cases hsk : s < k
          · rw [dite_eq_left hsk, varOcc_triple_atom]
            · have hrearr : ∀ x1 x2 x3 x4 : ℕ, ((x1 + x2) + x3) + x4 = ((x1 + x4) + x2) + x3 :=
                fun _ _ _ _ ↦ by omega
              rw [hrearr]
              congr 1
              · congr 1
                · by_cases hs0 : s = 0
                  · rw [dite_eq_left hs0]
                    have hnoch : ¬ ∃ sc : Fin k, sc.1 + 1 = s ∧ v = idxChain i sc := by
                      rintro ⟨sc, hsc, _⟩; omega
                    simp only [ite_eq_right hnoch, Nat.add_zero]
                    by_cases hvf : v = idxFree i
                    · rw [ite_eq_left hvf, ite_eq_left ⟨hs0, hvf⟩]
                    · rw [ite_eq_right hvf, ite_eq_right (fun h ↦ hvf h.2)]
                  · simp only [hs0, ↓reduceDIte, false_and, ↓reduceIte, Nat.zero_add]
                    by_cases hch : v = idxChain i ⟨s - 1, by omega⟩
                    · rw [ite_eq_left hch,
                        ite_eq_left ⟨⟨s - 1, by omega⟩, by dsimp only; omega, hch⟩]
                    · rw [ite_eq_right hch, ite_eq_right]
                      rintro ⟨sc, hsc, rfl⟩
                      have : sc = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                      exact hch (this ▸ rfl)
                · by_cases hvc : v = idxCopy i ⟨s, Nat.lt_succ_of_lt hsk⟩
                  · rw [ite_eq_left hvc, ite_eq_left ⟨⟨s, Nat.lt_succ_of_lt hsk⟩, rfl, hvc⟩]
                  · rw [ite_eq_right hvc, ite_eq_right]
                    rintro ⟨r, hrs, rfl⟩
                    have : r = ⟨s, Nat.lt_succ_of_lt hsk⟩ := Fin.ext hrs
                    exact hvc (this ▸ rfl)
              · by_cases hvch : v = idxChain i ⟨s, hsk⟩
                · rw [ite_eq_left hvch, ite_eq_left ⟨⟨s, hsk⟩, rfl, hvch⟩]
                · rw [ite_eq_right hvch, ite_eq_right]
                  rintro ⟨sc, hscs, rfl⟩
                  have : sc = ⟨s, hsk⟩ := Fin.ext hscs
                  exact hvch (this ▸ rfl)
            · by_cases hs0 : s = 0
              · rw [dite_eq_left hs0]; exact fun h ↦ hcopy_ne_free i _ i h.symm
              · rw [dite_eq_right hs0]; exact fun h ↦ hcopy_ne_chain i _ i _ h.symm
            · by_cases hs0 : s = 0
              · rw [dite_eq_left hs0]; exact fun h ↦ hchain_ne_free i _ i h.symm
              · rw [dite_eq_right hs0]
                intro h
                obtain ⟨_, hseq⟩ := hidxChain_inj h
                have := congrArg Fin.val hseq
                dsimp only at this
                omega
            · exact fun h ↦ hcopy_ne_chain i _ i _ h
          · have hseqk : s = k := by omega
            rw [hseqk, dite_eq_right (Nat.lt_irrefl k), dite_eq_right hk0,
              varOcc_pair_atom _ _ _ _ (fun h ↦ hcopy_ne_chain i _ i _ h.symm)]
            have hnot0 : ¬ (k = 0 ∧ v = idxFree i) := fun ⟨h, _⟩ ↦ hk0 h
            have hnots : ¬ ∃ sc : Fin k, sc.1 = k ∧ v = idxChain i sc := fun ⟨sc, h, _⟩ ↦ by omega
            simp only [ite_eq_right hnot0, ite_eq_right hnots, Nat.zero_add, Nat.add_zero]
            rw [Nat.add_comm]
            congr 1
            · by_cases hvc : v = idxCopy i ⟨k, Nat.lt_succ_self k⟩
              · rw [ite_eq_left hvc, ite_eq_left ⟨⟨k, Nat.lt_succ_self k⟩, rfl, hvc⟩]
              · rw [ite_eq_right hvc, ite_eq_right]
                rintro ⟨r, hrk, rfl⟩
                have : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hrk
                exact hvc (this ▸ rfl)
            · by_cases hvch : v = idxChain i ⟨k - 1, by omega⟩
              · rw [ite_eq_left hvch,
                  ite_eq_left ⟨⟨k - 1, by omega⟩, by dsimp only; omega, hvch⟩]
              · rw [ite_eq_right hvch, ite_eq_right]
                rintro ⟨sc, hsc, rfl⟩
                have : sc = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact hvch (this ▸ rfl)
        have hsum_free : (∑ s ∈ Finset.range (k + 1),
            if s = 0 ∧ v = idxFree i then 1 else 0) = if v = idxFree i then 1 else 0 := by
          by_cases hvf : v = idxFree i
          · rw [ite_eq_left hvf, Finset.sum_eq_single 0]
            · simp [hvf]
            · intro s _ hs0; simp [hs0]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos k)))
          · rw [ite_eq_right hvf]
            exact Finset.sum_eq_zero (fun s _ ↦ ite_eq_right (fun h ↦ hvf h.2))
        have hsum_copy : (∑ s ∈ Finset.range (k + 1),
            if ∃ r : Fin (k + 1), r.1 = s ∧ v = idxCopy i r then 1 else 0) =
            if ∃ r : Fin (k + 1), v = idxCopy i r then 1 else 0 := by
          by_cases hvc : ∃ r : Fin (k + 1), v = idxCopy i r
          · obtain ⟨r, rfl⟩ := hvc
            simp only [ite_eq_left (⟨r, rfl⟩ : ∃ r', idxCopy i r = idxCopy i r')]
            rw [Finset.sum_eq_single r.1]
            · exact ite_eq_left (⟨r, rfl, rfl⟩ :
                ∃ r' : Fin (k + 1), r'.1 = r.1 ∧ idxCopy i r = idxCopy i r')
            · intro s _ hne_s
              rw [ite_eq_right]
              rintro ⟨r', hrs, heq⟩
              obtain ⟨_, hr_eq⟩ := hidxCopy_inj heq
              exact hne_s (hrs ▸ (congrArg Fin.val hr_eq).symm)
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr r.2))
          · simp only [ite_eq_right hvc]
            exact Finset.sum_eq_zero (fun s _ ↦ ite_eq_right (fun ⟨r, _, hr⟩ ↦ hvc ⟨r, hr⟩))
        have hsum_ch : (∑ s ∈ Finset.range (k + 1),
            if ∃ sc : Fin k, sc.1 = s ∧ v = idxChain i sc then 1 else 0) +
            (∑ s ∈ Finset.range (k + 1),
            if ∃ sc : Fin k, sc.1 + 1 = s ∧ v = idxChain i sc then 1 else 0) =
            if ∃ s : Fin k, v = idxChain i s then 2 else 0 := by
          by_cases hvch : ∃ sc : Fin k, v = idxChain i sc
          · obtain ⟨sc, rfl⟩ := hvch
            simp only [ite_eq_left (⟨sc, rfl⟩ : ∃ sc', idxChain i sc = idxChain i sc')]
            have hsc_lt : sc.1 < k := sc.2
            have hsum1 : (∑ s ∈ Finset.range (k + 1),
                if ∃ sc' : Fin k, sc'.1 = s ∧ idxChain i sc = idxChain i sc'
                then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single sc.1]
              · exact ite_eq_left (⟨sc, rfl, rfl⟩ :
                  ∃ sc' : Fin k, sc'.1 = sc.1 ∧ idxChain i sc = idxChain i sc')
              · intro s _ hne_s
                rw [ite_eq_right]
                rintro ⟨sc', hscs, heq⟩
                obtain ⟨_, hsc_eq⟩ := hidxChain_inj heq
                exact hne_s (hscs ▸ (congrArg Fin.val hsc_eq).symm)
              · intro hnot
                exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_lt hsc_lt)))
            have hsum2 : (∑ s ∈ Finset.range (k + 1),
                if ∃ sc' : Fin k, sc'.1 + 1 = s ∧ idxChain i sc = idxChain i sc'
                then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single (sc.1 + 1)]
              · exact ite_eq_left (⟨sc, rfl, rfl⟩ :
                  ∃ sc' : Fin k, sc'.1 + 1 = sc.1 + 1 ∧ idxChain i sc = idxChain i sc')
              · intro s _ hne_s
                rw [ite_eq_right]
                rintro ⟨sc', hscs, heq⟩
                obtain ⟨_, hsc_eq⟩ := hidxChain_inj heq
                exact hne_s (hscs ▸ by rw [congrArg Fin.val hsc_eq])
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_lt_succ hsc_lt)))
            rw [hsum1, hsum2]
          · simp only [ite_eq_right hvch]
            have hsum1 : (∑ s ∈ Finset.range (k + 1),
                if ∃ sc : Fin k, sc.1 = s ∧ v = idxChain i sc then 1 else 0) = 0 :=
              Finset.sum_eq_zero (fun s _ ↦ ite_eq_right (fun ⟨sc, _, h⟩ ↦ hvch ⟨sc, h⟩))
            have hsum2 : (∑ s ∈ Finset.range (k + 1),
                if ∃ sc : Fin k, sc.1 + 1 = s ∧ v = idxChain i sc then 1 else 0) = 0 :=
              Finset.sum_eq_zero (fun s _ ↦ ite_eq_right (fun ⟨sc, _, h⟩ ↦ hvch ⟨sc, h⟩))
            rw [hsum1, hsum2]
        rw [Finset.sum_congr rfl hterm, sum_add4, hsum_free, hsum_copy, hsum_ch]
    let allFanouts : ExplicatedFOL D (n + N) :=
      iterAnd
        (fun j ↦ if hj : j < n then coordFanout ⟨j, hj⟩ else coordFanout ⟨0, by omega⟩) (n - 1)
    have hallFanouts_eval : ∀ env : Fin (n + N) → D,
        allFanouts.eval env ↔
          (∀ (i : Fin n) (r : Fin (k + 1)), env (idxCopy i r) = env (idxFree i)) ∧
          (∀ (i : Fin n) (s : Fin k), env (idxChain i s) = env (idxFree i)) := by
      intro env
      dsimp only [allFanouts]
      rw [eval_iterAnd]
      constructor
      · intro hall
        refine ⟨fun i r ↦ ?_, fun i s ↦ ?_⟩ <;>
          have hi := hall i.1 (by omega) <;>
          rw [dite_eq_left i.2, hcoordFanout_eval] at hi
        · exact hi.1 r
        · exact hi.2 s
      · rintro ⟨hc, hch⟩ j hj
        have hjn : j < n := by omega
        rw [dite_eq_left hjn, hcoordFanout_eval]
        exact ⟨hc ⟨j, hjn⟩, hch ⟨j, hjn⟩⟩
    have hallFanouts_occ : ∀ v : Fin (n + N),
        allFanouts.varOcc v =
          (if ∃ i : Fin n, v = idxFree i then 1 else 0) +
          (if ∃ (i : Fin n) (r : Fin (k + 1)), v = idxCopy i r then 1 else 0) +
          (if ∃ (i : Fin n) (s : Fin k), v = idxChain i s then 2 else 0) := by
      intro v
      dsimp only [allFanouts]
      rw [varOcc_iterAnd]
      have hterm : ∀ j ∈ Finset.range (n - 1 + 1),
          (if hj : j < n then coordFanout ⟨j, hj⟩ else coordFanout ⟨0, by omega⟩).varOcc v =
          if hj : j < n then
            (if v = idxFree ⟨j, hj⟩ then 1 else 0) +
            (if ∃ r : Fin (k + 1), v = idxCopy ⟨j, hj⟩ r then 1 else 0) +
            (if ∃ s : Fin k, v = idxChain ⟨j, hj⟩ s then 2 else 0)
          else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjn : j < n := by omega
        rw [dite_eq_left hjn, dite_eq_left hjn, hcoordFanout_occ]
      rw [Finset.sum_congr rfl hterm]
      have hsplit3 : ∀ j ∈ Finset.range (n - 1 + 1),
          (if hj : j < n then
            (if v = idxFree ⟨j, hj⟩ then 1 else 0) +
            (if ∃ r : Fin (k + 1), v = idxCopy ⟨j, hj⟩ r then 1 else 0) +
            (if ∃ s : Fin k, v = idxChain ⟨j, hj⟩ s then 2 else 0) else 0) =
          (if hj : j < n then if v = idxFree ⟨j, hj⟩ then 1 else 0 else 0) +
          (if hj : j < n then if ∃ r : Fin (k + 1), v = idxCopy ⟨j, hj⟩ r then 1 else 0 else 0) +
          (if hj : j < n then if ∃ s : Fin k, v = idxChain ⟨j, hj⟩ s then 2 else 0 else 0) := by
        intro j _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hsplit3, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · by_cases hvf : ∃ i : Fin n, v = idxFree i
          · obtain ⟨i, rfl⟩ := hvf
            simp only [ite_eq_left (⟨i, rfl⟩ : ∃ i', idxFree i = idxFree i')]
            rw [Finset.sum_eq_single i.1]
            · rw [dite_eq_left i.2, ite_eq_left rfl]
            · intro j hj hne_j
              rw [Finset.mem_range] at hj
              have hjn : j < n := by omega
              rw [dite_eq_left hjn, ite_eq_right]
              intro heq
              have hv := congrArg Fin.val heq
              simp only [idxFree, drIdxFree] at hv
              omega
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          · simp only [ite_eq_right hvf]
            rw [Finset.sum_eq_zero]
            intro j hj; rw [Finset.mem_range] at hj; have hjn : j < n := by omega
            rw [dite_eq_left hjn, ite_eq_right (fun h ↦ hvf ⟨⟨j, hjn⟩, h⟩)]
        · by_cases hvc : ∃ (i : Fin n) (r : Fin (k + 1)), v = idxCopy i r
          · obtain ⟨i, r, rfl⟩ := hvc
            simp only [ite_eq_left (⟨i, r, rfl⟩ : ∃ i' r', idxCopy i r = idxCopy i' r')]
            rw [Finset.sum_eq_single i.1]
            · rw [dite_eq_left i.2, ite_eq_left ⟨r, rfl⟩]
            · intro j hj hne_j
              rw [Finset.mem_range] at hj
              have hjn : j < n := by omega
              rw [dite_eq_left hjn, ite_eq_right]
              rintro ⟨r', heq⟩
              obtain ⟨hi_eq, _⟩ := hidxCopy_inj heq
              exact hne_j (congrArg Fin.val hi_eq).symm
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          · simp only [ite_eq_right hvc]
            rw [Finset.sum_eq_zero]
            intro j hj; rw [Finset.mem_range] at hj; have hjn : j < n := by omega
            rw [dite_eq_left hjn, ite_eq_right (fun ⟨r, h⟩ ↦ hvc ⟨⟨j, hjn⟩, r, h⟩)]
      · by_cases hvch : ∃ (i : Fin n) (s : Fin k), v = idxChain i s
        · obtain ⟨i, s, rfl⟩ := hvch
          simp only [ite_eq_left (⟨i, s, rfl⟩ : ∃ i' s', idxChain i s = idxChain i' s')]
          rw [Finset.sum_eq_single i.1]
          · rw [dite_eq_left i.2, ite_eq_left ⟨s, rfl⟩]
          · intro j hj hne_j
            rw [Finset.mem_range] at hj
            have hjn : j < n := by omega
            rw [dite_eq_left hjn, ite_eq_right]
            rintro ⟨s', heq⟩
            obtain ⟨hi_eq, _⟩ := hidxChain_inj heq
            exact hne_j (congrArg Fin.val hi_eq).symm
          · intro hnot; rw [Finset.mem_range] at hnot; omega
        · simp only [ite_eq_right hvch]
          rw [Finset.sum_eq_zero]
          intro j hj; rw [Finset.mem_range] at hj; have hjn : j < n := by omega
          rw [dite_eq_left hjn, ite_eq_right (fun ⟨s, h⟩ ↦ hvch ⟨⟨j, hjn⟩, s, h⟩)]
    let matrix : ExplicatedFOL D (n + N) := ExplicatedFOL.and allFanouts allTuplesDisj
    let φ : ExplicatedFOL D n := wrapExistsDR matrix
    refine ⟨φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [isBoundExplicated_wrapExistsDR]
      refine ⟨⟨?_, ?_⟩, fun w ↦ ?_⟩
      · rw [isBoundExplicated_iterAnd]
        intro j _
        split_ifs <;> dsimp only [coordFanout] <;> split_ifs
        · trivial
        · rw [isBoundExplicated_iterAnd]; intro s _; dsimp only [fanoutStep]; split_ifs <;> trivial
        · trivial
        · rw [isBoundExplicated_iterAnd]; intro s _; dsimp only [fanoutStep]; split_ifs <;> trivial
      · rw [isBoundExplicated_iterOr]
        intro r _
        split_ifs <;> rw [isBoundExplicated_iterAnd] <;> intro j _ <;> dsimp only [deltaAtom] <;>
          split_ifs <;> trivial
      · dsimp only [matrix]
        rw [ExplicatedFOL.varOcc_and, hallFanouts_occ, hallTuples_occ]
        have hnotfree : ¬ ∃ i : Fin n, (⟨w.1, by omega⟩ : Fin (n + N)) = idxFree i := by
          rintro ⟨i, hi⟩
          simp only [idxFree, drIdxFree, Fin.mk.injEq] at hi
          omega
        simp only [ite_eq_right hnotfree, Nat.zero_add]
        by_cases hcopy :
            ∃ (i : Fin n) (r : Fin (k + 1)), (⟨w.1, by omega⟩ : Fin (n + N)) = idxCopy i r
        · obtain ⟨i, r, hwr⟩ := hcopy
          have hnotchain :
              ¬ ∃ (i' : Fin n) (s : Fin k), (⟨w.1, by omega⟩ : Fin (n + N)) = idxChain i' s :=
            fun ⟨i', s, hws⟩ ↦ hcopy_ne_chain i r i' s (hwr.symm.trans hws)
          simp only [ite_eq_left
              (⟨i, r, hwr⟩ : ∃ i' r', (⟨w.1, by omega⟩ : Fin (n + N)) = idxCopy i' r'),
            ite_eq_right hnotchain]
          omega
        · simp only [ite_eq_right hcopy, Nat.zero_add, Nat.add_zero]
          split_ifs <;> omega
    · intro v
      rw [varOcc_wrapExistsDR]
      dsimp only [matrix]
      rw [ExplicatedFOL.varOcc_and, hallFanouts_occ, hallTuples_occ]
      have hvfree : ∃ i : Fin n, (⟨N + v.1, by omega⟩ : Fin (n + N)) = idxFree i :=
        ⟨v, Fin.ext rfl⟩
      have hnotcopy :
          ¬ ∃ (i : Fin n) (r : Fin (k + 1)), (⟨N + v.1, by omega⟩ : Fin (n + N)) = idxCopy i r :=
        fun ⟨i, r, hvr⟩ ↦ hcopy_ne_free i r v (hvr.symm.trans rfl)
      have hnotchain :
          ¬ ∃ (i : Fin n) (s : Fin k), (⟨N + v.1, by omega⟩ : Fin (n + N)) = idxChain i s :=
        fun ⟨i, s, hvs⟩ ↦ hchain_ne_free i s v (hvs.symm.trans rfl)
      simp only [ite_eq_left hvfree, ite_eq_right hnotcopy, ite_eq_right hnotchain]
      omega
    · refine isExistentialAndOr_wrapExistsDR _ (ExplicatedFOL.IsExistentialAndOr.and ?_ ?_)
      · refine isExistentialAndOr_iterAnd _ _ (fun j _ ↦ ?_)
        split_ifs <;> dsimp only [coordFanout] <;> split_ifs
        · exact ExplicatedFOL.IsExistentialAndOr.atom _ _ _
        · refine isExistentialAndOr_iterAnd _ _ (fun s _ ↦ ?_)
          dsimp only [fanoutStep]
          split_ifs <;> exact ExplicatedFOL.IsExistentialAndOr.atom _ _ _
        · exact ExplicatedFOL.IsExistentialAndOr.atom _ _ _
        · refine isExistentialAndOr_iterAnd _ _ (fun s _ ↦ ?_)
          dsimp only [fanoutStep]
          split_ifs <;> exact ExplicatedFOL.IsExistentialAndOr.atom _ _ _
      · refine isExistentialAndOr_iterOr _ _ (fun r _ ↦ ?_)
        split_ifs <;> refine isExistentialAndOr_iterAnd _ _ (fun j _ ↦ ?_) <;>
          dsimp only [deltaAtom] <;> split_ifs <;>
          exact ExplicatedFOL.IsExistentialAndOr.atom _ _ _
    · dsimp only [φ]
      rw [maxArity_wrapExistsDR]
      dsimp only [matrix]
      rw [ExplicatedFOL.maxArity_and, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [maxArity_iterAnd_le]
        intro j _
        split_ifs <;> dsimp only [coordFanout] <;> split_ifs
        · rw [ExplicatedFOL.maxArity_atom]; omega
        · rw [maxArity_iterAnd_le]; intro s _; dsimp only [fanoutStep]
          split_ifs
          · rw [ExplicatedFOL.maxArity_atom]
          · rw [ExplicatedFOL.maxArity_atom]
          · rw [ExplicatedFOL.maxArity_atom]; omega
        · rw [ExplicatedFOL.maxArity_atom]; omega
        · rw [maxArity_iterAnd_le]; intro s _; dsimp only [fanoutStep]
          split_ifs
          · rw [ExplicatedFOL.maxArity_atom]
          · rw [ExplicatedFOL.maxArity_atom]
          · rw [ExplicatedFOL.maxArity_atom]; omega
      · rw [maxArity_iterOr_le]
        intro r _
        split_ifs <;> rw [maxArity_iterAnd_le] <;> intro j _ <;> dsimp only [deltaAtom] <;>
          split_ifs <;> rw [ExplicatedFOL.maxArity_atom] <;> omega
    · ext x
      dsimp only [φ]
      rw [eval_wrapExistsDR, hS]
      simp only [matrix, ExplicatedFOL.eval_and, hallFanouts_eval, hallTuples_eval, htupleConj_eval]
      have hfree_val : ∀ (y : Fin N → D) (i : Fin n), consEnvDR x y (idxFree i) = x i := by
        intro y i
        dsimp only [idxFree, drIdxFree, consEnvDR]
        rw [dite_eq_right (by omega)]
        refine congrArg x (Fin.ext ?_)
        dsimp only; omega
      constructor
      · rintro ⟨y, ⟨hcopy_eq, _⟩, r, hdelta⟩
        have hx_eq : x = tup ⟨r.1, by omega⟩ := by
          ext i
          have h1 := hcopy_eq i r
          have h2 := hdelta i
          rw [hfree_val] at h1
          exact h1.symm.trans h2
        rw [hx_eq]
        exact (S.equivFin.symm ⟨r.1, by omega⟩).2
      · intro hxS
        let rS : Fin m := S.equivFin ⟨x, hxS⟩
        let r : Fin (k + 1) := ⟨rS.1, by omega⟩
        let y : Fin N → D := fun w ↦
          if hw : w.1 < n * (k + 1) then
            x ⟨w.1 % n, Nat.mod_lt _ (by omega)⟩
          else
            x ⟨(w.1 - n * (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
        have hy_copy : ∀ (i : Fin n) (r' : Fin (k + 1)),
            consEnvDR x y (idxCopy i r') = x i := by
          intro i r'
          have hlt : (idxCopy i r').1 < N := by
            have hr' : r'.1 ≤ k := Nat.le_of_lt_succ r'.2
            have hi : i.1 < n := i.2
            dsimp only [idxCopy, drIdxCopy, N, drN]; nlinarith
          have hlt1 : (idxCopy i r').1 < n * (k + 1) := by
            have hr' : r'.1 ≤ k := Nat.le_of_lt_succ r'.2
            have hi : i.1 < n := i.2
            dsimp only [idxCopy, drIdxCopy]; nlinarith
          dsimp only [idxCopy, drIdxCopy, consEnvDR]
          have hlt' : r'.1 * n + i.1 < N := hlt
          rw [dite_eq_left hlt']
          dsimp only [y]
          have hlt1' : r'.1 * n + i.1 < n * (k + 1) := hlt1
          rw [dite_eq_left hlt1']
          refine congrArg x (Fin.ext ?_)
          dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hy_chain : ∀ (i : Fin n) (s : Fin k),
            consEnvDR x y (idxChain i s) = x i := by
          intro i s
          have hlt : (idxChain i s).1 < N := by
            have hs : s.1 + 1 ≤ k := s.2
            have hi : i.1 < n := i.2
            dsimp only [idxChain, drIdxChain, N, drN]; nlinarith
          have hge1 : ¬ (idxChain i s).1 < n * (k + 1) := by
            have hs : s.1 + 1 ≤ k := s.2
            have hi : i.1 < n := i.2
            dsimp only [idxChain, drIdxChain]; nlinarith
          dsimp only [idxChain, drIdxChain, consEnvDR]
          have hlt' : n * (k + 1) + s.1 * n + i.1 < N := hlt
          rw [dite_eq_left hlt']
          dsimp only [y]
          have hge1' : ¬ n * (k + 1) + s.1 * n + i.1 < n * (k + 1) := hge1
          rw [dite_eq_right hge1']
          refine congrArg x (Fin.ext ?_)
          dsimp only
          have hsub : n * (k + 1) + s.1 * n + i.1 - n * (k + 1) = i.1 + s.1 * n := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        refine ⟨y, ⟨fun i r' ↦ (hy_copy i r').trans (hfree_val y i).symm,
            fun i s ↦ (hy_chain i s).trans (hfree_val y i).symm⟩, r, fun i ↦ ?_⟩
        rw [hy_copy i r]
        have htup : tup ⟨r.1, by omega⟩ = x := by
          dsimp only [tup, r, rS]
          simp
        rw [htup]

/-- **General reducibility for finite relations**: every finite `n`-ary relation (`n ≥ 3`), with no
smallness bound on the number of tuples, is generally reducible to predicates of arity at most
`3`. -/
theorem finite_relation_generally_reducible_to_triads {D : Type u} {n : ℕ} (hn : 3 ≤ n)
    {R : Relation D n} (S : Finset (Fin n → D)) (hS : ∀ x : Fin n → D, R x ↔ x ∈ S) :
    IsGenerallyReducibleTo R 3 := by
  obtain ⟨φ, hexp, _, hmax, heval⟩ := exists_existentialAndOr_of_finset hn S hS
  exact ⟨φ, hexp, hmax, heval⟩

end Papers.arxiv_2406_14058
