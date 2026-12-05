module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.BooleanFunction.BentDuality
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Preliminaries on Bent Boolean Functions, EA-Equivalence, and Concatenations

This module establishes the foundational definitions and structural lemmas for Boolean functions on
$\mathbb{F}_2^n$ (`Fin n → ZMod 2`), including higher-order directional derivatives, algebraic
normal form degree, and the Walsh–Hadamard transform and bent duality.

## Main declarations

- `firstDeriv`, `secondDeriv`, `iterDeriv`, `iterDeriv_eq_zero_of_not_linearIndependent`:
  first-, second-, and higher-order derivatives of Boolean functions over $\mathbb{F}_2^n$.
- `algDeg`, `algDeg_eq_of_isMultilinearPoly`, `algDeg_le_of_eq_eval`, `algDeg_add_le`,
  `algDeg_mul_le`, `algDeg_const`, `algDeg_coord`: algebraic degree via ANF.
- `walshTransform`, `IsBent`, `bentDual`, `isBent_iff_isBentFunction`, `isBent_bentDual`:
  Walsh–Hadamard transform, bent Boolean functions, and Walsh–Hadamard duals.

## Source correspondence

Section 1 of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16220

open Finset
open scoped Matrix

/-! ### Boolean Derivatives over $\mathbb{F}_2^n$ -/

section Derivatives

variable {n : ℕ}

@[scoped simp]
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

@[scoped simp]
lemma zmod2_two_mul (a : ZMod 2) : (2 : ZMod 2) * a = 0 := by
  fin_cases a <;> rfl

@[scoped simp]
lemma zmod2_mul_two (a : ZMod 2) : a * 2 = 0 := by
  fin_cases a <;> rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (zmod2_eq_one_of_ne_zero ha)

private lemma neg_one_pow_zmod2_zero : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide

private lemma neg_one_pow_zmod2_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

@[scoped simp]
lemma vec_add_self (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma vec_add_cancel_right (x a : Fin n → ZMod 2) : x + a + a = x := by
  rw [add_assoc, vec_add_self, add_zero]

/-- First-order derivative $D_a f(x) = f(x) + f(x + a)$ of $f : \mathbb{F}_2^n \to \mathbb{F}_2$
in direction $a \in \mathbb{F}_2^n$. -/
def firstDeriv (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  f x + f (x + a)

/-- Definitional unfolding of `firstDeriv`. -/
lemma firstDeriv_def (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv a f = fun x ↦ f x + f (x + a) :=
  rfl

/-- Pointwise evaluation of `firstDeriv`. -/
@[simp, grind =]
lemma firstDeriv_apply (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    firstDeriv a f x = f x + f (x + a) :=
  rfl

@[simp]
lemma firstDeriv_zero (f : (Fin n → ZMod 2) → ZMod 2) : firstDeriv 0 f = 0 := by
  ext x
  simp

@[simp]
lemma firstDeriv_fun_zero (a : Fin n → ZMod 2) :
    firstDeriv a (0 : (Fin n → ZMod 2) → ZMod 2) = 0 := by
  ext x
  simp

@[simp]
lemma firstDeriv_const (a : Fin n → ZMod 2) (c : ZMod 2) :
    firstDeriv a (fun _ ↦ c) = 0 := by
  ext x
  simp

@[simp]
lemma firstDeriv_add (a : Fin n → ZMod 2) (f g : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv a (f + g) = firstDeriv a f + firstDeriv a g := by
  ext x
  simp only [firstDeriv_apply, Pi.add_apply]
  generalize f x = u
  generalize f (x + a) = v
  generalize g x = s
  generalize g (x + a) = t
  fin_cases u <;> fin_cases v <;> fin_cases s <;> fin_cases t <;> rfl

@[simp]
lemma firstDeriv_add_const (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) (c : ZMod 2) :
    firstDeriv a (fun x ↦ f x + c) = firstDeriv a f := by
  ext x
  simp only [firstDeriv_apply]
  generalize f x = u
  generalize f (x + a) = v
  fin_cases u <;> fin_cases v <;> fin_cases c <;> rfl

lemma firstDeriv_add_dir (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    firstDeriv (a + b) f x = firstDeriv a f x + firstDeriv b f (x + a) := by
  simp only [firstDeriv_apply, add_assoc]
  generalize f x = u
  generalize f (x + a) = v
  generalize f (x + (a + b)) = w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl

lemma firstDeriv_add_self (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    firstDeriv a f (x + a) = firstDeriv a f x := by
  simp only [firstDeriv_apply]
  rw [vec_add_cancel_right, add_comm]

/-- Second-order derivative $D_a D_b f$ of $f : \mathbb{F}_2^n \to \mathbb{F}_2$ in directions
$a, b \in \mathbb{F}_2^n$. -/
def secondDeriv (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    (Fin n → ZMod 2) → ZMod 2 :=
  firstDeriv a (firstDeriv b f)

/-- Definitional unfolding of `secondDeriv`. -/
lemma secondDeriv_def (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv a b f = firstDeriv a (firstDeriv b f) :=
  rfl

/-- Four-point expansion of `secondDeriv`. -/
@[simp, grind =]
lemma secondDeriv_apply (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    secondDeriv a b f x = f x + f (x + b) + f (x + a) + f (x + a + b) := by
  simp only [secondDeriv_def, firstDeriv_apply, add_assoc]

lemma secondDeriv_comm (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv a b f = secondDeriv b a f := by
  ext x
  simp only [secondDeriv_apply, add_assoc, add_comm a b]
  generalize f x = u
  generalize f (x + b) = v
  generalize f (x + a) = w
  generalize f (x + (b + a)) = z
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;> rfl

@[simp]
lemma secondDeriv_self (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv a a f = 0 := by
  ext x
  simp only [secondDeriv_apply, vec_add_cancel_right, Pi.zero_apply]
  generalize f x = u
  generalize f (x + a) = v
  fin_cases u <;> fin_cases v <;> rfl

@[simp]
lemma secondDeriv_zero_left (b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv 0 b f = 0 := by
  simp [secondDeriv_def]

@[simp]
lemma secondDeriv_zero_right (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv a 0 f = 0 := by
  simp [secondDeriv_def]

@[simp]
lemma secondDeriv_add (a b : Fin n → ZMod 2) (f g : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv a b (f + g) = secondDeriv a b f + secondDeriv a b g := by
  simp [secondDeriv_def]

@[simp]
lemma secondDeriv_add_const (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (c : ZMod 2) :
    secondDeriv a b (fun x ↦ f x + c) = secondDeriv a b f := by
  simp [secondDeriv_def]

lemma secondDeriv_add_left (a₁ a₂ b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    secondDeriv (a₁ + a₂) b f x = secondDeriv a₁ b f x + secondDeriv a₂ b f (x + a₁) :=
  firstDeriv_add_dir a₁ a₂ (firstDeriv b f) x

lemma secondDeriv_add_left_of_eq_zero {a₁ a₂ b : Fin n → ZMod 2}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (h₁ : secondDeriv a₁ b f = 0) (h₂ : secondDeriv a₂ b f = 0) :
    secondDeriv (a₁ + a₂) b f = 0 := by
  ext x
  rw [secondDeriv_add_left, h₁, h₂]
  simp

lemma secondDeriv_add_right_of_eq_zero {a b₁ b₂ : Fin n → ZMod 2}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (h₁ : secondDeriv a b₁ f = 0) (h₂ : secondDeriv a b₂ f = 0) :
    secondDeriv a (b₁ + b₂) f = 0 := by
  rw [secondDeriv_comm]
  exact secondDeriv_add_left_of_eq_zero (secondDeriv_comm a b₁ f ▸ h₁)
    (secondDeriv_comm a b₂ f ▸ h₂)

@[simp]
lemma secondDeriv_affineMap (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)
    (a b : Fin n → ZMod 2) :
    secondDeriv a b l = 0 := by
  ext x
  rcases l with ⟨lf, lc, hl⟩
  have h1 := hl x b
  have h2 := hl x a
  have h3 := hl x (a + b)
  simp only [vadd_eq_add] at h1 h2 h3
  rw [map_add] at h3
  have hab : a + b + x = x + a + b := by
    rw [add_comm (a + b) x, add_assoc]
  have hax : a + x = x + a := add_comm a x
  have hbx : b + x = x + b := add_comm b x
  rw [hbx] at h1
  rw [hax] at h2
  rw [hab] at h3
  simp only [secondDeriv_apply, Pi.zero_apply]
  change lf x + lf (x + b) + lf (x + a) + lf (x + a + b) = 0
  rw [h1, h2, h3]
  generalize lc a = u
  generalize lc b = v
  generalize lf x = w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl

lemma secondDeriv_dotProduct_add_const (u : Fin n → ZMod 2) (c : ZMod 2)
    (a b : Fin n → ZMod 2) :
    secondDeriv a b (fun x ↦ dotProduct u x + c) = 0 := by
  ext x
  simp only [secondDeriv_apply, dotProduct_add, Pi.zero_apply]
  generalize dotProduct u x = p
  generalize dotProduct u a = q
  generalize dotProduct u b = r
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases c <;> rfl

/-- Higher-order directional derivative $D_{a_k} \cdots D_{a_1} f$ indexed by a list of directions
$[a_k, \dots, a_1]$ in $\mathbb{F}_2^n$. -/
def iterDeriv : List (Fin n → ZMod 2) → ((Fin n → ZMod 2) → ZMod 2) →
    (Fin n → ZMod 2) → ZMod 2
  | [], f => f
  | a :: l, f => firstDeriv a (iterDeriv l f)

@[simp, grind =]
lemma iterDeriv_nil (f : (Fin n → ZMod 2) → ZMod 2) : iterDeriv [] f = f :=
  rfl

@[simp, grind =]
lemma iterDeriv_cons (a : Fin n → ZMod 2) (l : List (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv (a :: l) f = firstDeriv a (iterDeriv l f) :=
  rfl

lemma iterDeriv_append (l₁ l₂ : List (Fin n → ZMod 2)) (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv (l₁ ++ l₂) f = iterDeriv l₁ (iterDeriv l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp [ih]

lemma iterDeriv_zero (l : List (Fin n → ZMod 2)) :
    iterDeriv l (0 : (Fin n → ZMod 2) → ZMod 2) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    ext x
    simp [ih]

lemma firstDeriv_comm (a b : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv a (firstDeriv b f) = firstDeriv b (firstDeriv a f) :=
  secondDeriv_comm a b f

lemma firstDeriv_iterDeriv_comm (b : Fin n → ZMod 2) (l : List (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv b (iterDeriv l f) = iterDeriv l (firstDeriv b f) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => rw [iterDeriv_cons, firstDeriv_comm, ih, iterDeriv_cons]

lemma iterDeriv_perm {l₁ l₂ : List (Fin n → ZMod 2)} (h : l₁.Perm l₂)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv l₁ f = iterDeriv l₂ f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [firstDeriv_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

private lemma iterDeriv_head_eq_sum_filter (a : Fin n → ZMod 2) (l : List (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv (a :: l) f = iterDeriv ((a + l.sum) :: l) f := by
  induction l generalizing f with
  | nil => simp
  | cons b l ih =>
    have hstep : iterDeriv (a :: b :: l) f =
        iterDeriv (b :: ((a + l.sum) :: l)) f := by
      calc
        iterDeriv (a :: b :: l) f
          = firstDeriv a (firstDeriv b (iterDeriv l f)) := rfl
        _ = firstDeriv b (firstDeriv a (iterDeriv l f)) := firstDeriv_comm _ _ _
        _ = firstDeriv b (iterDeriv (a :: l) f) := rfl
        _ = firstDeriv b (iterDeriv ((a + l.sum) :: l) f) := by rw [ih]
        _ = iterDeriv (b :: ((a + l.sum) :: l)) f := rfl
    rw [hstep]
    ext x
    simp only [iterDeriv_cons, firstDeriv_apply, List.sum_cons]
    have hsum : a + (b + l.sum) = a + l.sum + b := by
      rw [add_assoc, add_comm b l.sum, ← add_assoc]
    have hbc : x + b + (a + l.sum) = x + (a + l.sum + b) := by
      rw [add_assoc, add_comm b (a + l.sum)]
    have hbb : x + (a + l.sum + b) + b = x + (a + l.sum) := by
      rw [← add_assoc, vec_add_cancel_right]
    rw [hsum, hbc, hbb]
    generalize iterDeriv l f x = u
    generalize iterDeriv l f (x + (a + l.sum)) = v
    generalize iterDeriv l f (x + b) = w
    generalize iterDeriv l f (x + (a + l.sum + b)) = z
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;> rfl

private lemma iterDeriv_eq_zero_of_cons_sum_eq_zero {a : Fin n → ZMod 2}
    {l : List (Fin n → ZMod 2)} (hsum : a + l.sum = 0)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv (a :: l) f = 0 := by
  rw [iterDeriv_head_eq_sum_filter, hsum, iterDeriv_cons, firstDeriv_zero]

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (v : α → (Fin n → ZMod 2)) :
    (s.toList.map v).sum = ∑ x ∈ s, v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hperm : (insert a s).toList.Perm (a :: s.toList) := by
      refine List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
        (List.nodup_cons.mpr ⟨by simp [ha], Finset.nodup_toList _⟩) ?_
      ext x
      simp
    rw [(hperm.map v).sum_eq, List.map_cons, List.sum_cons, ih, Finset.sum_insert ha]

/-- If a finite family of directions `v : Fin k → (Fin n → ZMod 2)` is linearly dependent over
$\mathbb{F}_2$, then `iterDeriv (List.ofFn v) f` vanishes identically. -/
theorem iterDeriv_eq_zero_of_not_linearIndependent {k : ℕ} (v : Fin k → (Fin n → ZMod 2))
    (hdep : ¬ LinearIndependent (ZMod 2) v) (f : (Fin n → ZMod 2) → ZMod 2) :
    iterDeriv (List.ofFn v) f = 0 := by
  classical
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hcsum, ⟨i₀, hi₀⟩⟩
  have hci₀ : c i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ c j = 1
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hci₀⟩
  let l₁ : List (Fin n → ZMod 2) := (S.erase i₀).toList.map v
  let l₂ : List (Fin n → ZMod 2) := (Finset.univ \ S).toList.map v
  have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
  have hn1 : (S.erase i₀).toList.Nodup := Finset.nodup_toList _
  have hn2 : (Finset.univ \ S).toList.Nodup := Finset.nodup_toList _
  have hnodup_all : (i₀ :: ((S.erase i₀).toList ++ (Finset.univ \ S).toList)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hn1, hn2, fun x hx₁ y hx₂ hxy ↦ ?_⟩
    · simp only [List.mem_append, Finset.mem_toList, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_or]
      exact ⟨fun h ↦ h.1 rfl, fun h ↦ h hi₀S⟩
    · subst hxy
      rw [Finset.mem_toList] at hx₁ hx₂
      exact Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ hx₁) hx₂
  have hperm_idx : (List.finRange k).Perm
      (i₀ :: ((S.erase i₀).toList ++ (Finset.univ \ S).toList)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange k) hnodup_all ?_
    ext j
    simp only [List.toFinset_cons, List.toFinset_append, Finset.toList_toFinset,
      List.toFinset_finRange, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hperm : (List.ofFn v).Perm ((v i₀ :: l₁) ++ l₂) := by
    rw [List.ofFn_eq_map]
    simpa [l₁, l₂] using hperm_idx.map v
  have hsum_eq : v i₀ + l₁.sum = 0 := by
    have hl₁_sum : l₁.sum = ∑ j ∈ S.erase i₀, v j := list_sum_map_toList (S.erase i₀) v
    rw [hl₁_sum, Finset.add_sum_erase S v hi₀S, ← hcsum]
    have hfilt : (∑ x ∈ S, v x) = ∑ i : Fin k, if c i = 1 then v i else 0 := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_eq_zero_or_one (c j) with h | h <;> simp [h]
  rw [iterDeriv_perm hperm, iterDeriv_append,
    iterDeriv_eq_zero_of_cons_sum_eq_zero hsum_eq]

end Derivatives

/-! ### Algebraic Normal Form and Algebraic Degree -/

section AlgebraicDegree

variable {n : ℕ}

/-- Algebraic degree $\deg(f)$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$,
defined as the total degree of its unique multilinear Zhegalkin / ANF polynomial. -/
noncomputable def algDeg (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (BooleanFunction.anfPoly f).totalDegree

/-- Definitional unfolding of `algDeg`. -/
lemma algDeg_def (f : (Fin n → ZMod 2) → ZMod 2) :
    algDeg f = (BooleanFunction.anfPoly f).totalDegree :=
  rfl

/-- If `p : MvPolynomial (Fin n) (ZMod 2)` is multilinear, then `algDeg` of its evaluation function
equals `p.totalDegree`. -/
theorem algDeg_eq_of_isMultilinearPoly {p : MvPolynomial (Fin n) (ZMod 2)}
    (hp : BooleanFunction.IsMultilinearPoly p) :
    algDeg (fun x ↦ MvPolynomial.eval x p) = p.totalDegree := by
  rw [algDeg_def, BooleanFunction.anfPoly_eval_eq_self hp]

private lemma prod_X_totalDegree_le (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ S.card := by
  refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
  calc
    ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree
      ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ ↦ by
        simp [MvPolynomial.X]
    _ = S.card := by simp

private lemma sum_single_le_one (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, (Finsupp.single j 1 : Fin n →₀ ℕ)) i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      have h0 : (∑ j ∈ s, (Finsupp.single j 1 : Fin n →₀ ℕ)) a = 0 := by
        clear ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          have hba : b ≠ a := fun h ↦ ha (h ▸ Finset.mem_insert_self b t)
          rw [Finset.sum_insert hb, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hba,
            zero_add]
          exact iht (fun h ↦ ha (Finset.mem_insert_of_mem h))
      omega
    · rw [zero_add]
      exact ih

/-- For any polynomial `p : MvPolynomial (Fin n) (ZMod 2)`, `algDeg` of its evaluation function is
at most `p.totalDegree`. -/
theorem algDeg_le_of_eq_eval (p : MvPolynomial (Fin n) (ZMod 2)) :
    algDeg (fun x ↦ MvPolynomial.eval x p) ≤ p.totalDegree := by
  classical
  let q : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i
  have hq_ml : BooleanFunction.IsMultilinearPoly q := by
    rw [BooleanFunction.isMultilinearPoly_iff]
    intro m hm i
    have hm_supp := MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hm_supp
    rcases hm_supp with ⟨m₀, _, hm₀⟩
    by_cases hc : p.coeff m₀ = 0
    · simp [hc] at hm₀
    · have hc1 : p.coeff m₀ = 1 := zmod2_eq_one_of_ne_zero hc
      rw [hc1, map_one, one_mul] at hm₀
      have hmono : (∏ j ∈ m₀.support, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2))) =
          MvPolynomial.monomial (∑ j ∈ m₀.support, Finsupp.single j 1) 1 := by
        induction m₀.support using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmono] at hm₀
      have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₀)
      subst hm_eq
      exact sum_single_le_one m₀.support i
  have hq_eval : ∀ x : Fin n → ZMod 2, MvPolynomial.eval x q = MvPolynomial.eval x p := by
    intro x
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact (BooleanFunction.pow_eq_self_of_pos hpos).symm
  have hanf : BooleanFunction.anfPoly (fun x ↦ MvPolynomial.eval x p) = q := by
    rw [show (fun x ↦ MvPolynomial.eval x p) = (fun x ↦ MvPolynomial.eval x q) from
      funext fun x ↦ (hq_eval x).symm, BooleanFunction.anfPoly_eval_eq_self hq_ml]
  rw [algDeg_def, hanf]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (prod_X_totalDegree_le m.support).trans ?_
  have hcard : m.support.card ≤ m.sum fun _ e ↦ e := by
    rw [Finsupp.sum]
    calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  exact hcard.trans (MvPolynomial.le_totalDegree hm)

/-- Subadditivity of algebraic degree under addition: $\deg(f + g) \le \max(\deg f, \deg g)$. -/
lemma algDeg_add_le (f g : (Fin n → ZMod 2) → ZMod 2) :
    algDeg (f + g) ≤ max (algDeg f) (algDeg g) := by
  have heq : f + g = fun x ↦ MvPolynomial.eval x
      (BooleanFunction.anfPoly f + BooleanFunction.anfPoly g) := by
    ext x
    simp
  rw [heq]
  exact (algDeg_le_of_eq_eval _).trans (MvPolynomial.totalDegree_add _ _)

/-- Subadditivity of algebraic degree under multiplication: $\deg(f g) \le \deg f + \deg g$. -/
lemma algDeg_mul_le (f g : (Fin n → ZMod 2) → ZMod 2) :
    algDeg (f * g) ≤ algDeg f + algDeg g := by
  have heq : f * g = fun x ↦ MvPolynomial.eval x
      (BooleanFunction.anfPoly f * BooleanFunction.anfPoly g) := by
    ext x
    simp
  rw [heq]
  exact (algDeg_le_of_eq_eval _).trans (MvPolynomial.totalDegree_mul _ _)

@[simp]
lemma algDeg_const (c : ZMod 2) : algDeg (fun _ : Fin n → ZMod 2 ↦ c) = 0 := by
  have heq : (fun _ : Fin n → ZMod 2 ↦ c) = fun x ↦ MvPolynomial.eval x (MvPolynomial.C c) := by
    ext x
    simp
  rw [heq]
  exact Nat.le_zero.mp ((algDeg_le_of_eq_eval (MvPolynomial.C c)).trans (by simp))

/-- Every coordinate projection $x \mapsto x_i$ has algebraic degree $1$. -/
lemma algDeg_coord (i : Fin n) : algDeg (fun x : Fin n → ZMod 2 ↦ x i) = 1 := by
  have hml : BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) := by
    intro m hm j
    rw [MvPolynomial.X] at hm
    have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  have heq : (fun x : Fin n → ZMod 2 ↦ x i) =
      fun x ↦ MvPolynomial.eval x (MvPolynomial.X i) := by
    ext x
    simp
  rw [heq, algDeg_eq_of_isMultilinearPoly hml]
  simp

end AlgebraicDegree

/-! ### Walsh–Hadamard Transform, Bent Functions, and Duality -/

section WalshAndBent

variable {n : ℕ}

/-- Unnormalized integer-valued Walsh–Hadamard transform
$W_f(\omega) = \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x) + \omega \cdot x}$
of $f : \mathbb{F}_2^n \to \mathbb{F}_2$ at frequency $\omega \in \mathbb{F}_2^n$. -/
def walshTransform (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + dotProduct ω x).val

/-- Definitional unfolding of `walshTransform`. -/
lemma walshTransform_def (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) :
    walshTransform f ω =
      ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + dotProduct ω x).val :=
  rfl

private lemma neg_one_pow_zmod2_val (z : ZMod 2) :
    (-1 : ℝ) ^ z.val = CommunicationComplexity.boolSign (z == 1) := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · rw [show ((0 : ZMod 2) == 1) = false from rfl, CommunicationComplexity.boolSign_false]
    norm_num
  · have h1 : (-1 : ℝ) ^ (1 : ZMod 2).val = -1 := by
      exact_mod_cast neg_one_pow_zmod2_one
    rw [h1, show ((1 : ZMod 2) == 1) = true from rfl, CommunicationComplexity.boolSign_true]

lemma neg_one_pow_add_zmod2 (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma neg_one_pow_dotProduct_int {m : ℕ} (u v : Fin m → ZMod 2) :
    (-1 : ℤ) ^ (dotProduct u v).val = ∏ i : Fin m, (-1 : ℤ) ^ (u i * v i).val := by
  simp only [dotProduct]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_add_zmod2, ih]

private lemma neg_one_pow_dotProduct (x ω : Fin n → Bool) :
    (-1 : ℝ) ^ (dotProduct (BooleanFunction.boolVecEquivZMod2 n ω)
      (BooleanFunction.boolVecEquivZMod2 n x)).val =
      CommunicationComplexity.walshChar (BooleanFunction.boolSupport x) ω := by
  rw [BooleanFunction.walshChar_boolSupport_eq_prod]
  have hcast :
      (-1 : ℝ) ^ (dotProduct (BooleanFunction.boolVecEquivZMod2 n ω)
        (BooleanFunction.boolVecEquivZMod2 n x)).val =
        (((-1 : ℤ) ^ (dotProduct (BooleanFunction.boolVecEquivZMod2 n ω)
          (BooleanFunction.boolVecEquivZMod2 n x)).val : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, neg_one_pow_dotProduct_int]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : (-1 : ℝ) ^ (1 : ZMod 2).val = -1 := by
    exact_mod_cast neg_one_pow_zmod2_one
  cases hx : x i <;> cases hω : ω i
  · simp [hx, hω]
  · simp [hx, hω]
  · simp [hx, hω]
  · rw [show BooleanFunction.boolVecEquivZMod2 n ω i = 1 from by simp [hω],
      show BooleanFunction.boolVecEquivZMod2 n x i = 1 from by simp [hx],
      mul_one, h1]
    simp only [Bool.and_self, CommunicationComplexity.boolSign_true]

/-- Bridge connecting `walshTransform` to the normalized Walsh–Hadamard transform
`BooleanFunction.walshHadamardTransform`. -/
theorem walshHadamardTransform_eq_walshTransform (f : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → Bool) :
    BooleanFunction.walshHadamardTransform
        (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 n x) == 1) ω =
      (2 : ℝ) ^ (-(n : ℝ) / 2) *
        (walshTransform f (BooleanFunction.boolVecEquivZMod2 n ω) : ℝ) := by
  rw [BooleanFunction.walshHadamardTransform_def, walshTransform_def]
  congr 1
  rw [Int.cast_sum]
  simp_rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine Fintype.sum_equiv (BooleanFunction.boolVecEquivZMod2 n)
    (fun x : Fin n → Bool ↦
      CommunicationComplexity.boolSign
        (f (BooleanFunction.boolVecEquivZMod2 n x) == 1) *
        CommunicationComplexity.walshChar (BooleanFunction.boolSupport x) ω)
    (fun y : Fin n → ZMod 2 ↦
      (-1 : ℝ) ^ (f y + dotProduct (BooleanFunction.boolVecEquivZMod2 n ω) y).val)
    fun x ↦ ?_
  rw [← neg_one_pow_zmod2_val, ← neg_one_pow_dotProduct x ω]
  exact_mod_cast (neg_one_pow_add_zmod2
    (f (BooleanFunction.boolVecEquivZMod2 n x))
    (dotProduct (BooleanFunction.boolVecEquivZMod2 n ω)
      (BooleanFunction.boolVecEquivZMod2 n x))).symm

/-- A Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is *bent* if $n$ is even and
$|W_f(\omega)| = 2^{n/2}$ for all $\omega \in \mathbb{F}_2^n$. -/
def IsBent (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  Even n ∧ ∀ ω : Fin n → ZMod 2, |walshTransform f ω| = (2 : ℤ) ^ (n / 2)

/-- Definitional unfolding of `IsBent`. -/
lemma isBent_def (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f = (Even n ∧ ∀ ω : Fin n → ZMod 2, |walshTransform f ω| = (2 : ℤ) ^ (n / 2)) :=
  rfl

/-- Logical equivalence for `IsBent`. -/
@[simp, grind =]
lemma isBent_iff {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBent f ↔ Even n ∧ ∀ ω : Fin n → ZMod 2, |walshTransform f ω| = (2 : ℤ) ^ (n / 2) :=
  Iff.rfl

/-- For even $n$, `IsBent f` holds if and only if the corresponding Boolean-valued function
satisfies `BooleanFunction.IsBentFunction`. -/
theorem isBent_iff_isBentFunction (hn : Even n) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f ↔
      BooleanFunction.IsBentFunction
        (fun x ↦ f (BooleanFunction.boolVecEquivZMod2 n x) == 1) := by
  rw [isBent_iff, BooleanFunction.isBentFunction_iff, and_iff_right hn]
  rcases hn with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hpow : (2 : ℝ) ^ (-((m : ℝ) + m) / 2) * (2 : ℝ) ^ m = 1 := by
    have h1 : (-((m : ℝ) + m) / 2) = -(m : ℝ) := by ring
    rw [h1, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  constructor
  · intro h ω
    rw [walshHadamardTransform_eq_walshTransform, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2)),
      ← Int.cast_abs, h (BooleanFunction.boolVecEquivZMod2 (m + m) ω)]
    push_cast
    exact hpow
  · intro h u
    have hω := h ((BooleanFunction.boolVecEquivZMod2 (m + m)).symm u)
    rw [walshHadamardTransform_eq_walshTransform, Equiv.apply_symm_apply, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2))] at hω
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2) := by positivity
    have hcast : |(walshTransform f u : ℝ)| = ((2 : ℤ) ^ m : ℝ) := by
      calc
        |(walshTransform f u : ℝ)|
          = ((2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2))⁻¹ *
              ((2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2) * |(walshTransform f u : ℝ)|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ = ((2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2))⁻¹ * 1 := by rw [hω]
        _ = ((2 : ℤ) ^ m : ℝ) := by
            have hinv : ((2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2))⁻¹ = (2 : ℝ) ^ m := by
              have h1 : (-((m + m : ℕ) : ℝ) / 2) = -(m : ℝ) := by push_cast; ring
              rw [h1, Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast]
            rw [mul_one, hinv]
            norm_cast
    exact_mod_cast (by simpa [Int.cast_abs] using hcast :
      (|walshTransform f u| : ℝ) = ((2 : ℤ) ^ m : ℝ))

/-- The Walsh–Hadamard dual $f^*$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$,
taking value $0$ when $W_f(u) \ge 0$ and $1$ when $W_f(u) < 0$. -/
def bentDual (f : (Fin n → ZMod 2) → ZMod 2) (u : Fin n → ZMod 2) : ZMod 2 :=
  if walshTransform f u < 0 then 1 else 0

/-- Definitional unfolding of `bentDual`. -/
lemma bentDual_def (f : (Fin n → ZMod 2) → ZMod 2) (u : Fin n → ZMod 2) :
    bentDual f u = if walshTransform f u < 0 then 1 else 0 :=
  rfl

/-- For a bent function $f$, $W_f(u) = 2^{n/2} (-1)^{f^*(u)}$. -/
theorem walshTransform_eq_two_pow_mul_bentDual {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (u : Fin n → ZMod 2) :
    walshTransform f u = (2 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (bentDual f u).val := by
  have habs := hf.2 u
  rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (n / 2)) |>.mp habs with hpos | hneg
  · have hnneg : ¬ walshTransform f u < 0 := by
      have : (0 : ℤ) < (2 : ℤ) ^ (n / 2) := by positivity
      omega
    rw [bentDual_def, ite_eq_right hnneg, neg_one_pow_zmod2_zero, mul_one, hpos]
  · have hlt : walshTransform f u < 0 := by
      have : (0 : ℤ) < (2 : ℤ) ^ (n / 2) := by positivity
      omega
    rw [bentDual_def, ite_eq_left hlt, neg_one_pow_zmod2_one, mul_neg_one, hneg]

/-- The Walsh–Hadamard dual $f^*$ of a bent function $f$ is itself bent. -/
theorem isBent_bentDual {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) :
    IsBent (bentDual f) := by
  rw [isBent_iff_isBentFunction hf.1]
  refine BooleanFunction.isBentFunction_dual_of_dual (ξ := fun x ↦
    f (BooleanFunction.boolVecEquivZMod2 n x) == 1) ?_
  intro ω
  rw [walshHadamardTransform_eq_walshTransform,
    walshTransform_eq_two_pow_mul_bentDual hf (BooleanFunction.boolVecEquivZMod2 n ω)]
  rcases hf.1 with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hpow : (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2) * (2 : ℝ) ^ m = 1 := by
    have h1 : (-((m + m : ℕ) : ℝ) / 2) = -(m : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  rw [← mul_assoc, hpow, one_mul]
  rcases zmod2_eq_zero_or_one (bentDual f (BooleanFunction.boolVecEquivZMod2 (m + m) ω))
    with hb | hb <;> rw [hb]
  · rw [neg_one_pow_zmod2_zero, show ((0 : ZMod 2) == 1) = false from rfl,
      CommunicationComplexity.boolSign_false]
    norm_num
  · rw [neg_one_pow_zmod2_one, show ((1 : ZMod 2) == 1) = true from rfl,
      CommunicationComplexity.boolSign_true]
    norm_num

/-- Complementing a Boolean function negates its Walsh–Hadamard transform and preserves bentness. -/
@[simp]
lemma walshTransform_add_one (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) :
    walshTransform (fun x ↦ f x + 1) ω = -walshTransform f ω := by
  rw [walshTransform_def, walshTransform_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : f x + 1 + dotProduct ω x = (f x + dotProduct ω x) + 1 := by ring
  rw [h]
  generalize f x + dotProduct ω x = z
  fin_cases z <;> rfl

lemma isBent_add_one {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) :
    IsBent (fun x ↦ f x + 1) :=
  ⟨hf.1, fun ω ↦ by rw [walshTransform_add_one, abs_neg, hf.2 ω]⟩

end WalshAndBent

end Papers.arxiv_2404_16220
