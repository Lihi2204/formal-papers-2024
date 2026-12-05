module

/-
Source paper attribution (adapted work):
- Authors: Ivan Kaygorodov, Farukh Mashurov
- Title: Mutations of $\mathfrak{perm}$ algebras
- Preprint: arXiv:2410.10823 (arXiv:2410.10823v1), https://arxiv.org/abs/2410.10823
- Copyright / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
  Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as is" without warranties (see CC0 1.0 Section 4).
- Adaptation notice: Adapted into Lean 4 as an AI-generated formalization by Formal Papers.
- Non-endorsement: Neither the authors nor Creative Commons endorse this formalization.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2410_10823.Basis

/-!
# Linear Independence, Basis, and Multilinear Dimension of $P_{p,q}(X)$

This module completes **Theorem 5** of Kaygorodov and Mashurov,
*Mutations of $\mathfrak{perm}$ algebras* (`arXiv:2410.10823v1`): linear independence of $B$,
the resulting `Module.Basis` for $P_{p,q}(X)$, and the multilinear dimension $n + (n - 1)^2$.

## Main declarations

- `linearIndependent_permBasisElem`, `linearIndependent_mutationBasisElem`: linear independence
  of $B = X \cup B_1 \cup B_2 \cup B_3$ in `FreePermAlgebra` and `freeSpecialPermMutation R X`.
- `mutationBasis`: a `Module.Basis (PermBasisIdx X) R (freeSpecialPermMutation R X)` for any
  commutative ring $R$ and linearly ordered generator set $X$.
- `multilinearPermMutation`, `multilinearPermMutation_eq_span`, `finrank_multilinearPermMutation`:
  for $X = \{x_1, \dots, x_n\}$ with $n > 2$ over a field $K$, the multilinear component of
  $P_{p,q}(X)$ has dimension $n + (n - 1)^2$.

## Source correspondence

- `main.tex` (`arXiv:2410.10823v1`):
  - Section 2.2, Theorem 5 — `linearIndependent_mutationBasisElem`,
    `mutationBasis`, `multilinearPermMutation`, `finrank_multilinearPermMutation`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10823

open MutationAlg

section LinearIndependence

variable (R : Type*) (X : Type*) [CommRing R]

private def toMutationLinearEquiv {A : Type*} [AddCommGroup A]
    [Module R A] (p q : A) : A ≃ₗ[R] MutationAlg p q where
  toEquiv := toMutation p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem permWord_of_eq {Y : Type*} (y : Y) :
    PermWord.of y = ⟨0, y⟩ :=
  rfl

private theorem freePermAlgebra_single_eq {Y : Type*} (w : PermWord Y) (r : R) :
    FreePermAlgebra.single w r = MonoidAlgebra.single w r :=
  rfl

private theorem freePermAlgebra_of_eq {Y : Type*} (y : Y) :
    FreePermAlgebra.of R y = MonoidAlgebra.single ⟨0, y⟩ 1 :=
  rfl

private theorem permGenX_eq (x : X) :
    permGenX R x = MonoidAlgebra.single ⟨0, Sum.inl x⟩ 1 :=
  rfl

private theorem permGenP_eq :
    permGenP R X = MonoidAlgebra.single ⟨0, Sum.inr 0⟩ 1 :=
  rfl

private theorem permGenQ_eq :
    permGenQ R X = MonoidAlgebra.single ⟨0, Sum.inr 1⟩ 1 :=
  rfl

theorem list_eq_of_perm_pairwise {α : Type*} [PartialOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => by simp at hp
  | _ :: _, [], hp, _, _ => by simp at hp
  | a :: l₁, b :: l₂, hp, h1, h2 => by
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hp.symm.subset (List.mem_cons_self ..)) with rfl | hb
      · exact le_rfl
      · exact (List.pairwise_cons.mp h1).1 b hb
    have hba : b ≤ a := by
      rcases List.mem_cons.mp (hp.subset (List.mem_cons_self ..)) with rfl | ha
      · exact le_rfl
      · exact (List.pairwise_cons.mp h2).1 a ha
    obtain rfl := le_antisymm hab hba
    rw [list_eq_of_perm_pairwise hp.cons_inv
      (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2]

/-- Convert a list of symbols into its multiplicity `Finsupp`. -/
noncomputable def listToFinsupp {Y : Type*} : List Y → (Y →₀ ℕ)
  | [] => 0
  | y :: l => Finsupp.single y 1 + listToFinsupp l

@[simp]
theorem listToFinsupp_nil {Y : Type*} : listToFinsupp ([] : List Y) = 0 :=
  rfl

@[simp]
theorem listToFinsupp_cons {Y : Type*} (y : Y) (l : List Y) :
    listToFinsupp (y :: l) = Finsupp.single y 1 + listToFinsupp l :=
  rfl

theorem listToFinsupp_append {Y : Type*} (l₁ l₂ : List Y) :
    listToFinsupp (l₁ ++ l₂) = listToFinsupp l₁ + listToFinsupp l₂ := by
  induction l₁ with
  | nil => simp
  | cons y l₁ ih => simp [ih, add_assoc]

theorem listToFinsupp_reverse {Y : Type*} (l : List Y) :
    listToFinsupp l.reverse = listToFinsupp l := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [listToFinsupp_append, ih, add_comm]

theorem listToFinsupp_inj_perm {Y : Type*} {l₁ l₂ : List Y}
    (h : listToFinsupp l₁ = listToFinsupp l₂) : l₁.Perm l₂ := by
  classical
  have hto : ∀ l : List Y, listToFinsupp l = (Multiset.ofList l).toFinsupp := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      ext z
      simp [ih, List.count_cons, Finsupp.single_apply, add_comm]
  rw [hto, hto] at h
  exact Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)

@[simp]
theorem listToFinsupp_map_inl_inr {Y Z : Type*} (l : List Y) (z : Z) :
    listToFinsupp (l.map Sum.inl : List (Y ⊕ Z)) (Sum.inr z) = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih]

@[simp]
theorem listToFinsupp_map_inl_apply_inl {Y Z : Type*} (l : List Y) (y : Y) :
    listToFinsupp (l.map Sum.inl : List (Y ⊕ Z)) (Sum.inl y) = listToFinsupp l y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    classical
    simp [Finsupp.single_apply, ih]

theorem mem_of_zero_lt_listToFinsupp {Y : Type*} {y : Y} :
    ∀ {l : List Y}, 0 < listToFinsupp l y → y ∈ l
  | [], h => by simp at h
  | a :: l, h => by
    classical
    simp only [listToFinsupp_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h
    split_ifs at h with ha
    · exact List.mem_cons.mpr (Or.inl ha.symm)
    · exact List.mem_cons.mpr (Or.inr (mem_of_zero_lt_listToFinsupp (by omega)))

theorem leftProd_gen_eq_single :
    ∀ (y : X ⊕ Fin 2) (ys : List (X ⊕ Fin 2)),
      leftProd ((ys ++ [y]).map (FreePermAlgebra.of R)) =
        FreePermAlgebra.single ⟨listToFinsupp ys, y⟩ 1
  | y, [] => by
    simp [freePermAlgebra_of_eq, freePermAlgebra_single_eq]
  | y, z :: ys => by
    simp only [List.cons_append, List.map_cons]
    rw [leftProd_cons_of_ne_nil _ (by simp), leftProd_gen_eq_single y ys]
    simp only [freePermAlgebra_of_eq, freePermAlgebra_single_eq, MonoidAlgebra.single_mul_single,
      one_mul, listToFinsupp_cons]
    congr 1
    ext u <;> simp

theorem leftProd_x_eq_single (j₁ : X) (rest : List X) :
    leftProd ((j₁ :: rest).reverse.map (permGenX R)) =
      FreePermAlgebra.single ⟨listToFinsupp (rest.map Sum.inl), Sum.inl j₁⟩ 1 := by
  have hrev : ((j₁ :: rest).reverse.map (permGenX R)) =
      ((rest.reverse.map Sum.inl ++ [Sum.inl j₁]).map (FreePermAlgebra.of R)) := by
    simp [permGenX_eq, freePermAlgebra_of_eq, List.map_append]
  rw [hrev, leftProd_gen_eq_single, List.map_reverse, listToFinsupp_reverse]

theorem commCore_eq_sub_single (zs : List X) (j₁ j₂ : X) :
    commCore R X zs j₁ j₂ =
      FreePermAlgebra.single ⟨listToFinsupp ((j₂ :: zs).map Sum.inl), Sum.inl j₁⟩ 1 -
      FreePermAlgebra.single ⟨listToFinsupp ((j₁ :: zs).map Sum.inl), Sum.inl j₂⟩ 1 := by
  rw [commCore_def]
  have h1 : permGenX R j₂ * permGenX R j₁ - permGenX R j₁ * permGenX R j₂ =
      FreePermAlgebra.single ⟨Finsupp.single (Sum.inl j₂) 1, Sum.inl j₁⟩ 1 -
      FreePermAlgebra.single ⟨Finsupp.single (Sum.inl j₁) 1, Sum.inl j₂⟩ 1 := by
    simp only [permGenX_eq, freePermAlgebra_single_eq,
      MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    · congr 1; ext u <;> simp
    · congr 1; ext u <;> simp
  cases zs with
  | nil =>
    simp [h1]
  | cons z zs' =>
    rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton, h1, mul_sub]
    have hfront : leftProd ((z :: zs').reverse.map (permGenX R)) =
        FreePermAlgebra.single ⟨listToFinsupp (zs'.map Sum.inl), Sum.inl z⟩ 1 := by
      have hr : ((z :: zs').reverse.map (permGenX R)) =
          ((zs'.reverse.map Sum.inl ++ [Sum.inl z]).map (FreePermAlgebra.of R)) := by
        simp [permGenX_eq, freePermAlgebra_of_eq, List.map_append]
      rw [hr, leftProd_gen_eq_single, List.map_reverse, listToFinsupp_reverse]
    rw [hfront]
    simp only [freePermAlgebra_single_eq, MonoidAlgebra.single_mul_single, one_mul,
      List.map_cons, listToFinsupp_cons]
    congr 1
    · congr 1
      ext u
      · simp only [PermWord.mul_prefixVars, Finsupp.coe_add, Pi.add_apply]; abel
      · rfl
    · congr 1
      ext u
      · simp only [PermWord.mul_prefixVars, Finsupp.coe_add, Pi.add_apply]; abel
      · rfl

theorem mulPowLeft_p_q_single (a b : ℕ) (M : (X ⊕ Fin 2) →₀ ℕ) (last : X ⊕ Fin 2) (c : R) :
    mulPowLeft (permGenP R X) a
      (mulPowLeft (permGenQ R X) b (FreePermAlgebra.single ⟨M, last⟩ c)) =
      FreePermAlgebra.single
        ⟨Finsupp.single (Sum.inr 0) a + Finsupp.single (Sum.inr 1) b + M, last⟩ c := by
  have hq : mulPowLeft (permGenQ R X) b (FreePermAlgebra.single ⟨M, last⟩ c) =
      FreePermAlgebra.single ⟨Finsupp.single (Sum.inr 1) b + M, last⟩ c := by
    induction b with
    | zero => simp [mulPowLeft_zero]
    | succ b ih =>
      rw [mulPowLeft_succ, ih]
      simp only [permGenQ_eq, freePermAlgebra_single_eq,
        MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      ext u <;> simp [add_comm, add_left_comm]
  rw [hq]
  induction a with
  | zero => simp [mulPowLeft_zero]
  | succ a ih =>
    rw [mulPowLeft_succ, ih]
    simp only [permGenP_eq, freePermAlgebra_single_eq,
      MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext u <;> simp [add_comm, add_left_comm]

private theorem mulPowLeft_sub_single_eval_of_q_zero (k : ℕ) (M : (X ⊕ Fin 2) →₀ ℕ)
    (last : X ⊕ Fin 2) (w : PermWord (X ⊕ Fin 2)) (hq0 : w.prefixVars (Sum.inr 1) = 0) :
    (mulPowLeft (permGenP R X - permGenQ R X) k
      (FreePermAlgebra.single ⟨M, last⟩ 1)).coeff w =
      Finsupp.single (⟨Finsupp.single (Sum.inr 0) k + M, last⟩ :
        PermWord (X ⊕ Fin 2)) (1 : R) w := by
  induction k generalizing M with
  | zero =>
    simp [mulPowLeft_zero, freePermAlgebra_single_eq, MonoidAlgebra.coeff_single]
  | succ k ih =>
    rw [mulPowLeft_succ, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hq_term : (permGenQ R X *
        mulPowLeft (permGenP R X - permGenQ R X) k
          (FreePermAlgebra.single ⟨M, last⟩ 1)).coeff w = 0 := by
      generalize mulPowLeft (permGenP R X - permGenQ R X) k
        (FreePermAlgebra.single ⟨M, last⟩ 1) = z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
      | single w' r' =>
        simp only [permGenQ_eq, MonoidAlgebra.single_mul_single,
          one_mul, MonoidAlgebra.coeff_single]
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        subst heq
        simp at hq0
    have hp_term : permGenP R X *
        mulPowLeft (permGenP R X - permGenQ R X) k (FreePermAlgebra.single ⟨M, last⟩ 1) =
        mulPowLeft (permGenP R X - permGenQ R X) k
          (FreePermAlgebra.single ⟨Finsupp.single (Sum.inr 0) 1 + M, last⟩ 1) := by
      have hcomm : permGenP R X *
          mulPowLeft (permGenP R X - permGenQ R X) k (FreePermAlgebra.single ⟨M, last⟩ 1) =
          mulPowLeft (permGenP R X - permGenQ R X) k
            (permGenP R X * FreePermAlgebra.single ⟨M, last⟩ 1) :=
        mul_mulPowLeft_comm _ _ k _
      rw [hcomm]
      congr 1
      simp only [permGenP_eq, freePermAlgebra_single_eq,
        MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      ext u <;> simp
    rw [hq_term, sub_zero, hp_term, ih]
    refine congrArg (fun x ↦ Finsupp.single x (1 : R) w) ?_
    ext u <;> simp [add_comm, add_left_comm]

/-- Distinguished `PermWord` coordinate isolating each basis element `idx : PermBasisIdx X`. -/
noncomputable def distWord [LinearOrder X] : PermBasisIdx X → PermWord (X ⊕ Fin 2)
  | .b0 i => ⟨0, Sum.inl i⟩
  | .b1 i j => ⟨Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr 0) 1, Sum.inl j⟩
  | .b2 j₁ rest _ _ =>
      ⟨Finsupp.single (Sum.inr 0) rest.length + listToFinsupp (rest.map Sum.inl), Sum.inl j₁⟩
  | .b3 j₁ j₂ tail i _ _ _ _ _ =>
      ⟨Finsupp.single (Sum.inr 0) (tail.length + 1 - i) +
        Finsupp.single (Sum.inr 1) i + listToFinsupp ((j₁ :: tail).map Sum.inl), Sum.inl j₂⟩

theorem distWord_q_zero_or_pos [LinearOrder X] (idx : PermBasisIdx X) :
    (∀ i, idx = .b0 i → (distWord X idx).prefixVars (Sum.inr 0) +
      (distWord X idx).prefixVars (Sum.inr 1) = 0) ∧
    (∀ i j, idx = .b1 i j → (distWord X idx).prefixVars (Sum.inr 0) +
      (distWord X idx).prefixVars (Sum.inr 1) = 1) ∧
    (∀ j₁ rest hlen hs, idx = .b2 j₁ rest hlen hs →
      2 ≤ (distWord X idx).prefixVars (Sum.inr 0) +
        (distWord X idx).prefixVars (Sum.inr 1) ∧
      (distWord X idx).prefixVars (Sum.inr 1) = 0) ∧
    (∀ j₁ j₂ tail i hlen hi1 hi2 hlt hs, idx = .b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs →
      2 ≤ (distWord X idx).prefixVars (Sum.inr 0) +
        (distWord X idx).prefixVars (Sum.inr 1) ∧
      (distWord X idx).prefixVars (Sum.inr 1) = i) := by
  cases idx with
  | b0 i =>
    refine ⟨fun _ _ ↦ by simp [distWord], by simp, by simp, by simp⟩
  | b1 i j =>
    refine ⟨by simp, fun _ _ _ ↦ by simp [distWord], by simp, by simp⟩
  | b2 j₁ rest hlen hs =>
    refine ⟨by simp, by simp, fun _ _ _ _ h ↦ ?_, by simp⟩
    cases h
    simp [distWord, hlen]
  | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
    refine ⟨by simp, by simp, by simp, fun _ _ _ _ _ _ _ _ _ h ↦ ?_⟩
    cases h
    simp only [distWord, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by simp : (Sum.inr 0 : X ⊕ Fin 2) ≠ Sum.inr 1),
      Finsupp.single_eq_of_ne (by simp : (Sum.inr 1 : X ⊕ Fin 2) ≠ Sum.inr 0),
      listToFinsupp_map_inl_inr]
    omega

private theorem coeff_b0_eq [LinearOrder X] (i : X) (w : PermWord (X ⊕ Fin 2)) :
    (permBasisElem R X (.b0 i)).coeff w =
      Finsupp.single (⟨0, Sum.inl i⟩ : PermWord (X ⊕ Fin 2)) (1 : R) w := by
  rw [permBasisElem_b0, permGenX_eq, MonoidAlgebra.coeff_single]

private theorem coeff_b1_eq [LinearOrder X] (i j : X) (w : PermWord (X ⊕ Fin 2)) :
    (permBasisElem R X (.b1 i j)).coeff w =
      Finsupp.single (⟨Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr 0) 1, Sum.inl j⟩ :
        PermWord (X ⊕ Fin 2)) (1 : R) w -
      Finsupp.single (⟨Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr 1) 1, Sum.inl i⟩ :
        PermWord (X ⊕ Fin 2)) (1 : R) w := by
  rw [permBasisElem_b1]
  simp only [permGenX_eq, permGenP_eq, permGenQ_eq,
    MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single]
  congr 1
  · refine congrArg (fun x ↦ Finsupp.single x (1 : R) w) ?_
    ext u <;> simp
  · refine congrArg (fun x ↦ Finsupp.single x (1 : R) w) ?_
    ext u <;> simp

private theorem coeff_b3_eq [LinearOrder X] (j₁ j₂ : X) (tail : List X) (i : ℕ)
    (hlen : 1 ≤ tail.length) (hi1 : 1 ≤ i) (hi2 : i ≤ tail.length + 1)
    (hlt : j₁ < j₂) (hs : (j₁ :: tail).Pairwise (· ≤ ·)) (w : PermWord (X ⊕ Fin 2)) :
    (permBasisElem R X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)).coeff w =
      Finsupp.single (⟨Finsupp.single (Sum.inr 0) (tail.length + 1 - i) +
        Finsupp.single (Sum.inr 1) i + listToFinsupp ((j₂ :: tail).map Sum.inl),
        Sum.inl j₁⟩ : PermWord (X ⊕ Fin 2)) (1 : R) w -
      Finsupp.single (⟨Finsupp.single (Sum.inr 0) (tail.length + 1 - i) +
        Finsupp.single (Sum.inr 1) i + listToFinsupp ((j₁ :: tail).map Sum.inl),
        Sum.inl j₂⟩ : PermWord (X ⊕ Fin 2)) (1 : R) w := by
  rw [permBasisElem_b3, commCore_eq_sub_single]
  simp only [mulPowLeft_sub]
  rw [mulPowLeft_p_q_single, mulPowLeft_p_q_single]
  simp only [freePermAlgebra_single_eq, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single]

private theorem permBasisElem_distWord_self [LinearOrder X] (idx : PermBasisIdx X) :
    (permBasisElem R X idx).coeff (distWord X idx) =
      match idx with
      | .b3 _ _ _ _ _ _ _ _ _ => -1
      | _ => 1 := by
  cases idx with
  | b0 i =>
    rw [coeff_b0_eq]
    simp [distWord]
  | b1 i j =>
    rw [coeff_b1_eq]
    have h2 : (⟨Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr 1) 1, Sum.inl i⟩ :
        PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
      intro h
      have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
      simp [distWord] at this
    rw [Finsupp.single_eq_of_ne h2.symm]
    simp [distWord]
  | b2 j₁ rest hlen hs =>
    rw [permBasisElem_b2, leftProd_x_eq_single,
      mulPowLeft_sub_single_eval_of_q_zero (R := R) (hq0 := by simp [distWord])]
    simp [distWord]
  | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
    rw [coeff_b3_eq]
    have hno_cross : (⟨Finsupp.single (Sum.inr 0) (tail.length + 1 - i) +
        Finsupp.single (Sum.inr 1) i + listToFinsupp ((j₂ :: tail).map Sum.inl),
        Sum.inl j₁⟩ : PermWord (X ⊕ Fin 2)) ≠
        distWord X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) := by
      intro h
      have hj_eq : j₁ = j₂ := Sum.inl.inj (congrArg PermWord.lastVar h)
      exact ne_of_lt hlt hj_eq
    rw [Finsupp.single_eq_of_ne hno_cross.symm]
    simp [distWord]

private theorem permBasisElem_distWord_ne_of_not_b3 [LinearOrder X] {idx idx' : PermBasisIdx X}
    (hne : idx' ≠ idx)
    (hnot_b3 : ∀ j₁ j₂ tail i hlen hi1 hi2 hlt hs,
      idx ≠ .b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) :
    (permBasisElem R X idx').coeff (distWord X idx) = 0 := by
  classical
  cases idx with
  | b0 i =>
    cases idx' with
    | b0 i' =>
      rw [coeff_b0_eq]
      have h1 : (⟨0, Sum.inl i'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        exact hne (by rw [Sum.inl.inj (congrArg PermWord.lastVar h)])
      exact Finsupp.single_eq_of_ne h1.symm
    | b1 i' j' =>
      rw [coeff_b1_eq]
      have h1 : (⟨Finsupp.single (Sum.inl i') 1 + Finsupp.single (Sum.inr 0) 1, Sum.inl j'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp [distWord] at this
      have h2 : (⟨Finsupp.single (Sum.inl j') 1 + Finsupp.single (Sum.inr 1) 1, Sum.inl i'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
    | b2 j₁' rest' hlen' hs' =>
      rw [permBasisElem_b2, leftProd_x_eq_single,
        mulPowLeft_sub_single_eval_of_q_zero (R := R) (hq0 := by simp [distWord])]
      have h1 : (⟨Finsupp.single (Sum.inr 0) rest'.length + listToFinsupp (rest'.map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp only [distWord, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          listToFinsupp_map_inl_inr, add_zero, Finsupp.zero_apply] at this
        omega
      exact Finsupp.single_eq_of_ne h1.symm
    | b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' =>
      rw [coeff_b3_eq]
      have h1 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₂' :: tail').map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      have h2 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₁' :: tail').map Sum.inl),
          Sum.inl j₂'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b0 i) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
  | b1 i j =>
    cases idx' with
    | b0 i' =>
      rw [coeff_b0_eq]
      have h1 : (⟨0, Sum.inl i'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp [distWord] at this
      exact Finsupp.single_eq_of_ne h1.symm
    | b1 i' j' =>
      rw [coeff_b1_eq]
      have h1 : (⟨Finsupp.single (Sum.inl i') 1 + Finsupp.single (Sum.inr 0) 1, Sum.inl j'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have hlast : j' = j := Sum.inl.inj (congrArg PermWord.lastVar h)
        have hpref : i' = i := by
          have hp := congrArg (fun w ↦ w.prefixVars (Sum.inl i')) h
          simp [distWord, Finsupp.single_apply] at hp
          exact hp.symm
        exact hne (by subst hlast; subst hpref; rfl)
      have h2 : (⟨Finsupp.single (Sum.inl j') 1 + Finsupp.single (Sum.inr 1) 1, Sum.inl i'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
    | b2 j₁' rest' hlen' hs' =>
      rw [permBasisElem_b2, leftProd_x_eq_single,
        mulPowLeft_sub_single_eval_of_q_zero (R := R) (hq0 := by simp [distWord])]
      have h1 : (⟨Finsupp.single (Sum.inr 0) rest'.length + listToFinsupp (rest'.map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp [distWord] at this
        omega
      exact Finsupp.single_eq_of_ne h1.symm
    | b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' =>
      rw [coeff_b3_eq]
      have h1 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₂' :: tail').map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      have h2 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₁' :: tail').map Sum.inl),
          Sum.inl j₂'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b1 i j) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
  | b2 j₁ rest hlen hs =>
    cases idx' with
    | b0 i' =>
      rw [coeff_b0_eq]
      have h1 : (⟨0, Sum.inl i'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp [distWord] at this
        omega
      exact Finsupp.single_eq_of_ne h1.symm
    | b1 i' j' =>
      rw [coeff_b1_eq]
      have h1 : (⟨Finsupp.single (Sum.inl i') 1 + Finsupp.single (Sum.inr 0) 1, Sum.inl j'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
        simp [distWord] at this
        omega
      have h2 : (⟨Finsupp.single (Sum.inl j') 1 + Finsupp.single (Sum.inr 1) 1, Sum.inl i'⟩ :
          PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
    | b2 j₁' rest' hlen' hs' =>
      rw [permBasisElem_b2, leftProd_x_eq_single,
        mulPowLeft_sub_single_eval_of_q_zero (R := R) (hq0 := by simp [distWord])]
      have h1 : (⟨Finsupp.single (Sum.inr 0) rest'.length + listToFinsupp (rest'.map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have hj : j₁' = j₁ := Sum.inl.inj (congrArg PermWord.lastVar h)
        have hlen_eq : rest'.length = rest.length := by
          have := congrArg (fun w ↦ w.prefixVars (Sum.inr 0)) h
          simpa [distWord] using this
        have hfs : listToFinsupp rest' = listToFinsupp rest := by
          ext u
          have := congrArg (fun w ↦ w.prefixVars (Sum.inl u)) h
          simpa [distWord, hlen_eq] using this
        have hrest : rest' = rest :=
          list_eq_of_perm_pairwise (listToFinsupp_inj_perm hfs) hs' hs
        exact hne (by subst hj; subst hrest; rfl)
      exact Finsupp.single_eq_of_ne h1.symm
    | b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' =>
      rw [coeff_b3_eq]
      have h1 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₂' :: tail').map Sum.inl),
          Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      have h2 : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
          Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₁' :: tail').map Sum.inl),
          Sum.inl j₂'⟩ : PermWord (X ⊕ Fin 2)) ≠ distWord X (.b2 j₁ rest hlen hs) := by
        intro h
        have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
        simp [distWord] at this
        omega
      rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, sub_self]
  | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
    exact absurd rfl (hnot_b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)

private theorem permBasisElem_b3_distWord_b3_ne [LinearOrder X]
    {j₁ j₂ j₁' j₂' : X} {tail tail' : List X} {i i' : ℕ}
    {hlen : 1 ≤ tail.length} {hi1 : 1 ≤ i} {hi2 : i ≤ tail.length + 1}
    {hlt : j₁ < j₂} {hs : (j₁ :: tail).Pairwise (· ≤ ·)}
    {hlen' : 1 ≤ tail'.length} {hi1' : 1 ≤ i'} {hi2' : i' ≤ tail'.length + 1}
    {hlt' : j₁' < j₂'} {hs' : (j₁' :: tail').Pairwise (· ≤ ·)}
    (hne : PermBasisIdx.b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' ≠
      PermBasisIdx.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) :
    (permBasisElem R X (.b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs')).coeff
      (distWord X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)) = 0 := by
  classical
  rw [coeff_b3_eq]
  have hno_cross : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
      Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₂' :: tail').map Sum.inl),
      Sum.inl j₁'⟩ : PermWord (X ⊕ Fin 2)) ≠
      distWord X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) := by
    intro h
    have hj_eq : j₁' = j₂ := Sum.inl.inj (congrArg PermWord.lastVar h)
    subst j₁'
    have hpos : 0 < (distWord X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)).prefixVars
        (Sum.inl j₁) := by
      simp [distWord]
    rw [← h] at hpos
    simp only [Finsupp.coe_add, Pi.add_apply, listToFinsupp_map_inl_apply_inl] at hpos
    have hpos' : 0 < listToFinsupp (j₂' :: tail') j₁ := by
      simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add] at hpos
      exact hpos
    have hmem_j1 : j₁ ∈ j₂' :: tail' := mem_of_zero_lt_listToFinsupp hpos'
    rcases List.mem_cons.mp hmem_j1 with rfl | htail'
    · exact lt_irrefl _ (lt_trans hlt hlt')
    · have hj1'_le : j₂ ≤ j₁ := (List.pairwise_cons.mp hs').1 j₁ htail'
      exact not_le_of_gt hlt hj1'_le
  have hno_same : (⟨Finsupp.single (Sum.inr 0) (tail'.length + 1 - i') +
      Finsupp.single (Sum.inr 1) i' + listToFinsupp ((j₁' :: tail').map Sum.inl),
      Sum.inl j₂'⟩ : PermWord (X ⊕ Fin 2)) ≠
      distWord X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) := by
    intro h
    have hj2 : j₂' = j₂ := Sum.inl.inj (congrArg PermWord.lastVar h)
    have hi : i' = i := by
      have := congrArg (fun w ↦ w.prefixVars (Sum.inr 1)) h
      simpa [distWord] using this
    have hfs : listToFinsupp (j₁' :: tail') = listToFinsupp (j₁ :: tail) := by
      ext u
      have := congrArg (fun w ↦ w.prefixVars (Sum.inl u)) h
      simp [distWord, Finsupp.single_apply] at this
      simp [Finsupp.single_apply, this]
    have hlist : j₁' :: tail' = j₁ :: tail :=
      list_eq_of_perm_pairwise (listToFinsupp_inj_perm hfs) hs' hs
    cases hlist
    exact hne (by subst hj2; subst hi; rfl)
  rw [Finsupp.single_eq_of_ne hno_cross.symm, Finsupp.single_eq_of_ne hno_same.symm, sub_self]

private theorem finsupp_sum_eval {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- The elements of $B = X \cup B_1 \cup B_2 \cup B_3$ are linearly independent in
`FreePermAlgebra R (X ⊕ Fin 2)`. -/
theorem linearIndependent_permBasisElem [LinearOrder X] :
    LinearIndependent R (permBasisElem R X) := by
  rw [linearIndependent_iff]
  intro c hc
  have hnot_b3 : ∀ idx : PermBasisIdx X,
      (∀ j₁ j₂ tail i hlen hi1 hi2 hlt hs, idx ≠ .b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) →
      c idx = 0 := by
    intro idx hnb3
    have heval := congrArg (fun f : FreePermAlgebra R (X ⊕ Fin 2) ↦ f.coeff (distWord X idx)) hc
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at heval
    rw [finsupp_sum_eval] at heval
    simp only [Finsupp.smul_apply, smul_eq_mul] at heval
    rw [Finset.sum_eq_single idx] at heval
    · rw [permBasisElem_distWord_self] at heval
      cases idx with
      | b0 _ => simpa using heval
      | b1 _ _ => simpa using heval
      | b2 _ _ _ _ => simpa using heval
      | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
        exact absurd rfl (hnb3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)
    · intro idx' _ hne
      simp [permBasisElem_distWord_ne_of_not_b3 R X hne hnb3]
    · intro hnotmem
      simp [Finsupp.notMem_support_iff.mp hnotmem]
  ext idx
  rcases idx with i | ⟨i, j⟩ | ⟨j₁, rest, hlen, hs⟩ | ⟨j₁, j₂, tail, i, hlen, hi1, hi2, hlt, hs⟩
  · exact hnot_b3 _ (by intro _ _ _ _ _ _ _ _ _ h; cases h)
  · exact hnot_b3 _ (by intro _ _ _ _ _ _ _ _ _ h; cases h)
  · exact hnot_b3 _ (by intro _ _ _ _ _ _ _ _ _ h; cases h)
  · let idx0 := PermBasisIdx.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs
    have heval := congrArg (fun f : FreePermAlgebra R (X ⊕ Fin 2) ↦ f.coeff (distWord X idx0)) hc
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at heval
    rw [finsupp_sum_eval] at heval
    simp only [Finsupp.smul_apply, smul_eq_mul] at heval
    rw [Finset.sum_eq_single idx0] at heval
    · have hself := permBasisElem_distWord_self R X idx0
      dsimp only [idx0] at hself
      rw [hself] at heval
      simpa using heval
    · intro idx' _ hne
      cases idx' with
      | b0 i' =>
        rw [hnot_b3 (.b0 i') (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
      | b1 i' j' =>
        rw [hnot_b3 (.b1 i' j') (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
      | b2 j₁' rest' hlen' hs' =>
        rw [hnot_b3 (.b2 j₁' rest' hlen' hs') (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
      | b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' =>
        rw [permBasisElem_b3_distWord_b3_ne R X hne, mul_zero]
    · intro hnotmem
      simp [Finsupp.notMem_support_iff.mp hnotmem]

/-- Linear independence of the basis family inside $P_{p,q}(X)$. -/
theorem linearIndependent_mutationBasisElem [LinearOrder X] :
    LinearIndependent R (mutationBasisElem R X) := by
  have h1 : LinearIndependent R (fun idx : PermBasisIdx X ↦
      toMutationLinearEquiv R (permGenP R X) (permGenQ R X) (permBasisElem R X idx)) :=
    (linearIndependent_permBasisElem R X).map'
      (toMutationLinearEquiv R (permGenP R X) (permGenQ R X)).toLinearMap
      (LinearEquiv.ker _)
  exact LinearIndependent.of_comp (freeSpecialPermMutation R X).toSubmodule.subtype h1

/-- Linear `R`-basis `Module.Basis` of $P_{p,q}(X)$ indexed by `PermBasisIdx X`. -/
noncomputable def mutationBasis [LinearOrder X] :
    Module.Basis (PermBasisIdx X) R (freeSpecialPermMutation R X) :=
  Module.Basis.mk (linearIndependent_mutationBasisElem R X) (by
    rw [← Submodule.map_le_map_iff_of_injective
      (freeSpecialPermMutation R X).toSubmodule.subtype_injective,
      Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact freeSpecialPermMutation_le_span_basis R X)

end LinearIndependence

section MultilinearDimension

/-- Multiplicity of generator `x_i` (`i : Fin n`) in a normal-form word
`w : PermWord (Fin n ⊕ Fin 2)`. -/
def permWordXDeg {n : ℕ} (w : PermWord (Fin n ⊕ Fin 2)) (i : Fin n) : ℕ :=
  w.prefixVars (Sum.inl i) +
    match w.lastVar with
    | Sum.inl j => if j = i then 1 else 0
    | Sum.inr _ => 0

theorem permWordXDeg_mul {n : ℕ} (w₁ w₂ : PermWord (Fin n ⊕ Fin 2)) (i : Fin n) :
    permWordXDeg (w₁ * w₂) i = permWordXDeg w₁ i + permWordXDeg w₂ i := by
  simp only [permWordXDeg, PermWord.mul_prefixVars, PermWord.mul_lastVar, Finsupp.add_apply]
  cases h : w₁.lastVar <;> simp [Finsupp.single_apply] <;> omega

@[simp]
theorem permWordXDeg_of_inl {n : ℕ} (j i : Fin n) :
    permWordXDeg (PermWord.of (Sum.inl j) : PermWord (Fin n ⊕ Fin 2)) i =
      if j = i then 1 else 0 := by
  rw [permWord_of_eq]
  simp [permWordXDeg]

@[simp]
theorem permWordXDeg_of_inr {n : ℕ} (k : Fin 2) (i : Fin n) :
    permWordXDeg (PermWord.of (Sum.inr k) : PermWord (Fin n ⊕ Fin 2)) i = 0 := by
  rw [permWord_of_eq]
  simp [permWordXDeg]

/-- An element `z : FreePermAlgebra R (Fin n ⊕ Fin 2)` has fixed `X`-multidegree
`d : Fin n → ℕ` when every word in its support has `x_i`-degree `d i`. -/
def HasFixedXDeg {R : Type*} [Semiring R] {n : ℕ}
    (z : FreePermAlgebra R (Fin n ⊕ Fin 2)) (d : Fin n → ℕ) : Prop :=
  ∀ w : PermWord (Fin n ⊕ Fin 2), z.coeff w ≠ 0 → ∀ i : Fin n, permWordXDeg w i = d i

theorem hasFixedXDeg_zero {R : Type*} [Semiring R] {n : ℕ} (d : Fin n → ℕ) :
    HasFixedXDeg (0 : FreePermAlgebra R (Fin n ⊕ Fin 2)) d := by
  intro w hw
  simp [MonoidAlgebra.coeff_zero] at hw

theorem hasFixedXDeg_add {R : Type*} [Semiring R] {n : ℕ}
    {u v : FreePermAlgebra R (Fin n ⊕ Fin 2)} {d : Fin n → ℕ}
    (hu : HasFixedXDeg u d) (hv : HasFixedXDeg v d) :
    HasFixedXDeg (u + v) d := by
  intro w hw i
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
  by_cases h1 : u.coeff w = 0
  · rw [h1, zero_add] at hw
    exact hv w hw i
  · exact hu w h1 i

theorem hasFixedXDeg_sub {R : Type*} [Ring R] {n : ℕ}
    {u v : FreePermAlgebra R (Fin n ⊕ Fin 2)} {d : Fin n → ℕ}
    (hu : HasFixedXDeg u d) (hv : HasFixedXDeg v d) :
    HasFixedXDeg (u - v) d := by
  intro w hw i
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hw
  by_cases h1 : u.coeff w = 0
  · rw [h1, zero_sub, neg_ne_zero] at hw
    exact hv w hw i
  · exact hu w h1 i

theorem hasFixedXDeg_smul {R : Type*} [CommSemiring R] {n : ℕ} (r : R)
    {u : FreePermAlgebra R (Fin n ⊕ Fin 2)} {d : Fin n → ℕ} (hu : HasFixedXDeg u d) :
    HasFixedXDeg (r • u) d := by
  intro w hw i
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
  exact hu w (right_ne_zero_of_mul hw) i

theorem hasFixedXDeg_mul {R : Type*} [Semiring R] {n : ℕ}
    {u v : FreePermAlgebra R (Fin n ⊕ Fin 2)} {d₁ d₂ : Fin n → ℕ}
    (hu : HasFixedXDeg u d₁) (hv : HasFixedXDeg v d₂) :
    HasFixedXDeg (u * v) (d₁ + d₂) := by
  classical
  intro w hw i
  rw [MonoidAlgebra.coeff_mul] at hw
  by_contra hne
  apply hw
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  dsimp only
  split_ifs with heq
  · have hp' := hu p (Finsupp.mem_support_iff.mp hp) i
    have hq' := hv q (Finsupp.mem_support_iff.mp hq) i
    have hmul := congrArg (fun z ↦ permWordXDeg z i) heq
    rw [permWordXDeg_mul, hp', hq'] at hmul
    exact absurd hmul.symm hne
  · rfl

private theorem permGenX_single_eq {R : Type*} [Semiring R] {n : ℕ} (j : Fin n) :
    permGenX R j = MonoidAlgebra.single (PermWord.of (Sum.inl j)) 1 :=
  rfl

private theorem permGenP_single_eq {R : Type*} [Semiring R] (n : ℕ) :
    permGenP R (Fin n) = MonoidAlgebra.single (PermWord.of (Sum.inr 0)) 1 :=
  rfl

private theorem permGenQ_single_eq {R : Type*} [Semiring R] (n : ℕ) :
    permGenQ R (Fin n) = MonoidAlgebra.single (PermWord.of (Sum.inr 1)) 1 :=
  rfl

theorem hasFixedXDeg_permGenX (R : Type*) [Semiring R] {n : ℕ} (j : Fin n) :
    HasFixedXDeg (permGenX R j) (fun i ↦ if j = i then 1 else 0) := by
  classical
  intro w hw i
  rw [permGenX_single_eq, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h
    exact permWordXDeg_of_inl j i
  · exact absurd rfl hw

theorem hasFixedXDeg_permGenP (R : Type*) [Semiring R] (n : ℕ) :
    HasFixedXDeg (permGenP R (Fin n)) 0 := by
  classical
  intro w hw i
  rw [permGenP_single_eq, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h
    exact permWordXDeg_of_inr 0 i
  · exact absurd rfl hw

theorem hasFixedXDeg_permGenQ (R : Type*) [Semiring R] (n : ℕ) :
    HasFixedXDeg (permGenQ R (Fin n)) 0 := by
  classical
  intro w hw i
  rw [permGenQ_single_eq, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h
    exact permWordXDeg_of_inr 1 i
  · exact absurd rfl hw

theorem hasFixedXDeg_mulPowLeft {R : Type*} [Semiring R] {n : ℕ}
    {a b : FreePermAlgebra R (Fin n ⊕ Fin 2)} {d : Fin n → ℕ}
    (ha : HasFixedXDeg a 0) (hb : HasFixedXDeg b d) (k : ℕ) :
    HasFixedXDeg (mulPowLeft a k b) d := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    rw [mulPowLeft_succ]
    have h0 : 0 + d = d := zero_add d
    rw [← h0]
    exact hasFixedXDeg_mul ha ih

theorem listToFinsupp_eq_count {Y : Type*} [DecidableEq Y] :
    ∀ (l : List Y) (y : Y), listToFinsupp l y = l.count y
  | [], _ => by simp
  | a :: l, y => by
    simp only [listToFinsupp_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      listToFinsupp_eq_count l y, List.count_cons]
    by_cases h : a = y <;> simp [h, Nat.add_comm]

theorem perm_finRange_of_nodup_length {n : ℕ} {l : List (Fin n)}
    (hnodup : l.Nodup) (hlen : l.length = n) :
    l.Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun x ↦ ?_
  have hnpos : 0 < n := Fin.pos x
  simp only [List.mem_finRange, iff_true]
  by_contra hx
  have hsub : l.toFinset ⊆ Finset.univ.erase x := by
    intro y hy
    simp only [List.mem_toFinset] at hy
    exact Finset.mem_erase.mpr ⟨fun hxy ↦ hx (hxy ▸ hy), Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, hlen, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem listToFinsupp_eq_one_of_nodup_length {n : ℕ} {l : List (Fin n)}
    (hnodup : l.Nodup) (hlen : l.length = n) (i : Fin n) :
    listToFinsupp l i = 1 := by
  rw [listToFinsupp_eq_count, (perm_finRange_of_nodup_length hnodup hlen).count_eq i,
    List.count_finRange]

theorem nodup_length_of_listToFinsupp_eq_one {n : ℕ} (l : List (Fin n))
    (h : ∀ i : Fin n, listToFinsupp l i = 1) :
    l.Nodup ∧ l.length = n := by
  have hcount : ∀ i : Fin n, l.count i = 1 := fun i ↦ by
    rw [← listToFinsupp_eq_count, h i]
  have hnodup : l.Nodup := List.nodup_iff_count_le_one.mpr fun i ↦ by rw [hcount i]
  have hperm : l.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun i ↦ by
      rw [← List.count_pos_iff, hcount i]
      simp
  exact ⟨hnodup, by simpa using hperm.length_eq⟩

private theorem hasFixedXDeg_leftProd_x {R : Type*} [CommRing R] {n : ℕ} (l : List (Fin n)) :
    HasFixedXDeg (leftProd (l.reverse.map (permGenX R))) (fun i ↦ listToFinsupp l i) := by
  classical
  cases l with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, leftProd_nil]
    exact hasFixedXDeg_zero _
  | cons j rest =>
    rw [leftProd_x_eq_single, freePermAlgebra_single_eq]
    intro w hw i
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
    split_ifs at hw with h
    · subst h
      simp [permWordXDeg, Finsupp.single_apply]
      omega
    · exact absurd rfl hw

private theorem hasFixedXDeg_commCore {R : Type*} [CommRing R] {n : ℕ}
    (zs : List (Fin n)) (j₁ j₂ : Fin n) :
    HasFixedXDeg (commCore R (Fin n) zs j₁ j₂) (fun i ↦ listToFinsupp (j₁ :: j₂ :: zs) i) := by
  classical
  rw [commCore_eq_sub_single, freePermAlgebra_single_eq, freePermAlgebra_single_eq]
  refine hasFixedXDeg_sub ?_ ?_ <;>
  · intro w hw i
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
    split_ifs at hw with h
    · subst h
      simp [permWordXDeg, Finsupp.single_apply]
      abel
    · exact absurd rfl hw

/-- Predicate identifying the multilinear basis elements in $X = \{0, \dots, n - 1\}$. -/
def IsMultilinearBasisIdx {n : ℕ} : PermBasisIdx (Fin n) → Prop
  | .b0 _ => False
  | .b1 _ _ => False
  | .b2 j₁ rest _ _ => (j₁ :: rest).Nodup ∧ (j₁ :: rest).length = n
  | .b3 j₁ j₂ tail _ _ _ _ _ _ => (j₁ :: j₂ :: tail).Nodup ∧ (j₁ :: j₂ :: tail).length = n

/-- The multilinear component of $P_{p,q}(\{x_1, \dots, x_n\})$: elements whose support in
`FreePermAlgebra R (Fin n ⊕ Fin 2)` consists solely of words containing each generator `x_i`
(`i : Fin n`) with multiplicity `1`. -/
noncomputable def multilinearPermMutation (R : Type*) (n : ℕ) [CommRing R] :
    Submodule R (freeSpecialPermMutation R (Fin n)) where
  carrier := { u | HasFixedXDeg (ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) u.1)
    (fun _ ↦ 1) }
  zero_mem' := by
    change HasFixedXDeg 0 (fun _ ↦ 1)
    exact hasFixedXDeg_zero _
  add_mem' {u v} hu hv := by
    change HasFixedXDeg (ofMutation _ _ u.1 + ofMutation _ _ v.1) (fun _ ↦ 1)
    exact hasFixedXDeg_add hu hv
  smul_mem' r {u} hu := by
    change HasFixedXDeg (r • ofMutation _ _ u.1) (fun _ ↦ 1)
    exact hasFixedXDeg_smul r hu

theorem mem_multilinearPermMutation_iff {R : Type*} {n : ℕ} [CommRing R]
    {u : freeSpecialPermMutation R (Fin n)} :
    u ∈ multilinearPermMutation R n ↔
      HasFixedXDeg (ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) u.1) (fun _ ↦ 1) :=
  Iff.rfl

private theorem permBasisElem_hasFixedXDeg_of_isMultilinearBasisIdx {R : Type*} [CommRing R]
    {n : ℕ} (idx : PermBasisIdx (Fin n)) (hml : IsMultilinearBasisIdx idx) :
    HasFixedXDeg (permBasisElem R (Fin n) idx) (fun _ ↦ 1) := by
  cases idx with
  | b0 _ => exact False.elim hml
  | b1 _ _ => exact False.elim hml
  | b2 j₁ rest hlen hs =>
    rw [permBasisElem_b2]
    refine hasFixedXDeg_mulPowLeft
      (hasFixedXDeg_sub (hasFixedXDeg_permGenP R n) (hasFixedXDeg_permGenQ R n)) ?_ rest.length
    have hprod := hasFixedXDeg_leftProd_x (R := R) (j₁ :: rest)
    have hdeg : (fun i : Fin n ↦ listToFinsupp (j₁ :: rest) i) = fun _ ↦ 1 :=
      funext (listToFinsupp_eq_one_of_nodup_length hml.1 hml.2)
    rwa [hdeg] at hprod
  | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
    rw [permBasisElem_b3]
    refine hasFixedXDeg_mulPowLeft (hasFixedXDeg_permGenP R n)
      (hasFixedXDeg_mulPowLeft (hasFixedXDeg_permGenQ R n) ?_ i) (tail.length + 1 - i)
    have hcore := hasFixedXDeg_commCore (R := R) tail j₁ j₂
    have hdeg : (fun i : Fin n ↦ listToFinsupp (j₁ :: j₂ :: tail) i) = fun _ ↦ 1 :=
      funext (listToFinsupp_eq_one_of_nodup_length hml.1 hml.2)
    rwa [hdeg] at hcore

private theorem isMultilinearBasisIdx_of_permWordXDeg_distWord {n : ℕ} (hn : 2 < n)
    {idx : PermBasisIdx (Fin n)}
    (h : ∀ i : Fin n, permWordXDeg (distWord (Fin n) idx) i = 1) :
    IsMultilinearBasisIdx idx := by
  cases idx with
  | b0 k =>
    let j : Fin n := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : k ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      by_cases hk0 : k.1 = 0 <;> simp [j, hk0] at hval
    have hj := h j
    simp [distWord, permWordXDeg, hne] at hj
  | b1 k₁ k₂ =>
    have hsum : (∑ i : Fin n, permWordXDeg (distWord (Fin n) (.b1 k₁ k₂)) i) =
        ∑ _ : Fin n, (1 : ℕ) := Finset.sum_congr rfl fun i _ ↦ h i
    have hlhs : (∑ i : Fin n, permWordXDeg (distWord (Fin n) (.b1 k₁ k₂)) i) = 2 := by
      simp [distWord, permWordXDeg, Finsupp.single_apply, Finset.sum_add_distrib]
    rw [hlhs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  | b2 j₁ rest hlen hs =>
    refine nodup_length_of_listToFinsupp_eq_one (j₁ :: rest) fun i ↦ ?_
    have hi := h i
    simpa [distWord, permWordXDeg, Finsupp.single_apply, add_comm] using hi
  | b3 j₁ j₂ tail r hlen hi1 hi2 hlt hs =>
    refine nodup_length_of_listToFinsupp_eq_one (j₁ :: j₂ :: tail) fun i ↦ ?_
    have hi := h i
    simp only [distWord, permWordXDeg, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add, listToFinsupp_map_inl_apply_inl,
      listToFinsupp_cons] at hi ⊢
    omega

/-- **Multilinear span characterization**: for `2 < n`, the intrinsic multilinear component
`multilinearPermMutation R n` equals the $R$-linear span of the multilinear basis elements
`{ idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx }`. -/
theorem multilinearPermMutation_eq_span {R : Type*} (n : ℕ) [CommRing R] (hn : 2 < n) :
    multilinearPermMutation R n = Submodule.span R (Set.range
      (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
        mutationBasisElem R (Fin n) u.1)) := by
  classical
  apply le_antisymm
  · intro v hv
    let b := mutationBasis R (Fin n)
    let c : PermBasisIdx (Fin n) →₀ R := b.repr v
    let s_ml := c.support.filter IsMultilinearBasisIdx
    let s_non := c.support.filter (fun idx ↦ ¬ IsMultilinearBasisIdx idx)
    let v_ml : freeSpecialPermMutation R (Fin n) :=
      ∑ idx ∈ s_ml, c idx • mutationBasisElem R (Fin n) idx
    let v_non : freeSpecialPermMutation R (Fin n) :=
      ∑ idx ∈ s_non, c idx • mutationBasisElem R (Fin n) idx
    have hv_ml_mem : v_ml ∈ Submodule.span R (Set.range
        (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
          mutationBasisElem R (Fin n) u.1)) := by
      refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨idx, (Finset.mem_filter.mp hidx).2⟩, rfl⟩
    have hv_sum : v_ml + v_non = v := by
      have hdecomp := Finset.sum_filter_add_sum_filter_not c.support IsMultilinearBasisIdx
        (fun idx ↦ c idx • b idx)
      have hb_eq : ∀ idx, b idx = mutationBasisElem R (Fin n) idx := fun idx ↦ by
        simp [b, mutationBasis, Module.Basis.mk_apply]
      have hrepr : ∑ idx ∈ c.support, c idx • b idx = v := by
        simpa [c, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
      simpa only [v_ml, v_non, s_ml, s_non, hb_eq] using hdecomp.trans hrepr
    have hv_ml_perm : v_ml ∈ multilinearPermMutation R n := by
      refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
      exact permBasisElem_hasFixedXDeg_of_isMultilinearBasisIdx idx
        (Finset.mem_filter.mp hidx).2
    have hv_non_perm : v_non ∈ multilinearPermMutation R n := by
      have hv_eq : v_non = v - v_ml := eq_sub_of_add_eq' hv_sum
      rw [hv_eq]
      exact (multilinearPermMutation R n).sub_mem hv hv_ml_perm
    have hofv_non : ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) v_non.1 =
        ∑ idx ∈ s_non, c idx • permBasisElem R (Fin n) idx := by
      have hv_coe : v_non.1 = ∑ idx ∈ s_non, c idx • (mutationBasisElem R (Fin n) idx).1 := by
        dsimp only [v_non]
        induction s_non using Finset.induction with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (_ + ·) ih
      let f : MutationAlg (permGenP R (Fin n)) (permGenQ R (Fin n)) →ₗ[R]
          FreePermAlgebra R (Fin n ⊕ Fin 2) :=
        (toMutationLinearEquiv R (permGenP R (Fin n)) (permGenQ R (Fin n))).symm.toLinearMap
      calc
        ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) v_non.1 = f v_non.1 := rfl
        _ = ∑ idx ∈ s_non, c idx • f (mutationBasisElem R (Fin n) idx).1 := by
          rw [hv_coe, map_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul]
        _ = ∑ idx ∈ s_non, c idx • permBasisElem R (Fin n) idx := rfl
    have hzero : ∀ idx ∈ s_non,
        (ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) v_non.1).coeff
          (distWord (Fin n) idx) = 0 := by
      intro idx hidx
      have hnonml : ¬ IsMultilinearBasisIdx idx := (Finset.mem_filter.mp hidx).2
      by_contra hne
      exact hnonml (isMultilinearBasisIdx_of_permWordXDeg_distWord hn
        (hv_non_perm (distWord (Fin n) idx) hne))
    have hcoeff_eval : ∀ idx : PermBasisIdx (Fin n),
        (ofMutation (permGenP R (Fin n)) (permGenQ R (Fin n)) v_non.1).coeff
          (distWord (Fin n) idx) =
          ∑ idx' ∈ s_non, c idx' * (permBasisElem R (Fin n) idx').coeff (distWord (Fin n) idx) := by
      intro idx
      rw [hofv_non, MonoidAlgebra.coeff_sum, finsupp_sum_eval]
      refine Finset.sum_congr rfl fun idx' _ ↦ ?_
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have hnot_b3 : ∀ idx ∈ s_non,
        (∀ j₁ j₂ tail i hlen hi1 hi2 hlt hs, idx ≠ .b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs) →
        c idx = 0 := by
      intro idx hidx hnb3
      have heval := hzero idx hidx
      rw [hcoeff_eval idx, Finset.sum_eq_single idx] at heval
      · rw [permBasisElem_distWord_self] at heval
        cases idx with
        | b0 _ => simpa using heval
        | b1 _ _ => simpa using heval
        | b2 _ _ _ _ => simpa using heval
        | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
          exact absurd rfl (hnb3 j₁ j₂ tail i hlen hi1 hi2 hlt hs)
      · intro idx' _ hne
        rw [permBasisElem_distWord_ne_of_not_b3 R (Fin n) hne hnb3, mul_zero]
      · intro hnotmem
        exact absurd hidx hnotmem
    have hall_zero : ∀ idx ∈ s_non, c idx = 0 := by
      intro idx hidx
      rcases idx with i | ⟨i, j⟩ | ⟨j₁, rest, hlen, hs⟩ |
          ⟨j₁, j₂, tail, i, hlen, hi1, hi2, hlt, hs⟩
      · exact hnot_b3 (.b0 i) hidx (by intro _ _ _ _ _ _ _ _ _ h; cases h)
      · exact hnot_b3 (.b1 i j) hidx (by intro _ _ _ _ _ _ _ _ _ h; cases h)
      · exact hnot_b3 (.b2 j₁ rest hlen hs) hidx (by intro _ _ _ _ _ _ _ _ _ h; cases h)
      · let idx0 := PermBasisIdx.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs
        have heval := hzero idx0 hidx
        rw [hcoeff_eval idx0, Finset.sum_eq_single idx0] at heval
        · have hself := permBasisElem_distWord_self R (Fin n) idx0
          dsimp only [idx0] at hself
          rw [hself] at heval
          simpa using heval
        · intro idx' hidx' hne
          cases idx' with
          | b0 i' =>
            rw [hnot_b3 (.b0 i') hidx' (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
          | b1 i' j' =>
            rw [hnot_b3 (.b1 i' j') hidx' (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
          | b2 j₁' rest' hlen' hs' =>
            rw [hnot_b3 (.b2 j₁' rest' hlen' hs') hidx'
              (by intro _ _ _ _ _ _ _ _ _ h; cases h), zero_mul]
          | b3 j₁' j₂' tail' i' hlen' hi1' hi2' hlt' hs' =>
            rw [permBasisElem_b3_distWord_b3_ne R (Fin n) hne, mul_zero]
        · intro hnotmem
          exact absurd hidx hnotmem
    have hv_non_zero : v_non = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ by rw [hall_zero idx hidx, zero_smul]
    have hv_eq_ml : v = v_ml := by
      rw [← hv_sum, hv_non_zero, add_zero]
    rw [hv_eq_ml]
    exact hv_ml_mem
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨idx, hml⟩, rfl⟩
    exact permBasisElem_hasFixedXDeg_of_isMultilinearBasisIdx idx hml

theorem finRange_erase_pairwise {n : ℕ} (j : Fin n) :
    ((List.finRange n).erase j).Pairwise (· ≤ ·) := by
  have hp : (List.finRange n).Pairwise (· ≤ ·) :=
    List.pairwise_iff_get.mpr (fun a b hab ↦ by simpa using le_of_lt hab)
  exact hp.sublist List.erase_sublist

theorem sorted_nodup_fin_eq {n : ℕ} (l : List (Fin n))
    (hsort : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) (hlen : l.length = n) :
    l = List.finRange n :=
  list_eq_of_perm_pairwise (perm_finRange_of_nodup_length hnodup hlen) hsort
    (List.pairwise_iff_get.mpr (fun a b hab ↦ by simpa using le_of_lt hab))

theorem sorted_nodup_fin_erase_eq {n : ℕ} (j : Fin n) (rest : List (Fin n))
    (hsort : rest.Pairwise (· ≤ ·)) (hnodup : (j :: rest).Nodup)
    (hlen : (j :: rest).length = n) :
    rest = (List.finRange n).erase j := by
  have hcons : (j :: rest).Perm (j :: (List.finRange n).erase j) :=
    (perm_finRange_of_nodup_length hnodup hlen).trans (List.perm_cons_erase (List.mem_finRange j))
  exact list_eq_of_perm_pairwise hcons.cons_inv hsort (finRange_erase_pairwise j)

/-- Bijection between `Fin n ⊕ (Fin (n - 1) × Fin (n - 1))` and multilinear basis indices
for `n > 2`. -/
def multilinearBasisEquiv {n : ℕ} (hn : 2 < n) :
    Fin n ⊕ (Fin (n - 1) × Fin (n - 1)) ≃
      { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } where
  toFun
    | .inl j₁ =>
        ⟨.b2 j₁ ((List.finRange n).erase j₁) (by
            rw [List.length_erase_of_mem (List.mem_finRange j₁), List.length_finRange]
            omega) (finRange_erase_pairwise j₁),
          ⟨List.nodup_cons.mpr ⟨(List.nodup_finRange n).not_mem_erase,
              (List.nodup_finRange n).erase j₁⟩, by
            simp [List.length_erase_of_mem (List.mem_finRange j₁), List.length_finRange]
            omega⟩⟩
    | .inr ⟨k, r⟩ =>
        let j₁ : Fin n := ⟨0, by omega⟩
        let j₂ : Fin n := ⟨k.1 + 1, by omega⟩
        let tail : List (Fin n) := ((List.finRange n).erase j₁).erase j₂
        have hj₂_mem : j₂ ∈ (List.finRange n).erase j₁ :=
          (List.mem_erase_of_ne (by simp [j₁, j₂, Fin.ext_iff])).mpr (List.mem_finRange j₂)
        have htail_len : tail.length = n - 2 := by
          simp only [tail, List.length_erase_of_mem hj₂_mem,
            List.length_erase_of_mem (List.mem_finRange j₁), List.length_finRange]
          omega
        have htail_sort : tail.Pairwise (· ≤ ·) :=
          (finRange_erase_pairwise j₁).sublist List.erase_sublist
        have hj₁_le : ∀ x ∈ tail, j₁ ≤ x := fun x _ ↦ Nat.zero_le x.1
        ⟨.b3 j₁ j₂ tail (r.1 + 1) (by omega) (by omega) (by omega)
            (by simp [j₁, j₂, Fin.lt_def])
            (List.pairwise_cons.mpr ⟨hj₁_le, htail_sort⟩),
          ⟨by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
              ⟨((List.nodup_finRange n).erase j₁).not_mem_erase,
                ((List.nodup_finRange n).erase j₁).erase j₂⟩⟩
            simp only [List.mem_cons, not_or]
            refine ⟨by simp [j₁, j₂, Fin.ext_iff], fun h ↦ ?_⟩
            exact (List.nodup_finRange n).not_mem_erase (List.mem_of_mem_erase h),
            by simp [htail_len]; omega⟩⟩
  invFun u := by
    rcases u with ⟨idx, hml⟩
    cases idx with
    | b0 _ => exact False.elim hml
    | b1 _ _ => exact False.elim hml
    | b2 j₁ _ _ _ => exact .inl j₁
    | b3 j₁ j₂ tail i _ hi1 hi2 hlt _ =>
        have hlen_tot : tail.length + 2 = n := by simpa using hml.2
        have hj₂_pos : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le j₁.1) hlt
        have hj₂_lt : j₂.1 < n := j₂.2
        exact .inr ⟨⟨j₂.1 - 1, by omega⟩, ⟨i - 1, by omega⟩⟩
  left_inv x := by
    rcases x with j₁ | ⟨k, r⟩
    · rfl
    · simp
  right_inv u := by
    rcases u with ⟨idx, hml⟩
    cases idx with
    | b0 _ => exact False.elim hml
    | b1 _ _ => exact False.elim hml
    | b2 j₁ rest hlen hs =>
      apply Subtype.ext
      simp only [PermBasisIdx.b2.injEq, true_and]
      exact (sorted_nodup_fin_erase_eq j₁ rest hs hml.1 hml.2).symm
    | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
      rcases hml with ⟨hnodup, hlen_tot⟩
      have hfull : (j₁ :: j₂ :: tail).Perm (List.finRange n) :=
        perm_finRange_of_nodup_length hnodup hlen_tot
      have hn0 : 0 < n := by simp at hlen_tot; omega
      have hj₁_zero : j₁ = ⟨0, hn0⟩ := by
        have h0_mem : (⟨0, hn0⟩ : Fin n) ∈ j₁ :: j₂ :: tail :=
          hfull.symm.subset (List.mem_finRange (x := ⟨0, hn0⟩))
        simp only [List.mem_cons] at h0_mem
        have hj₁_le0 : j₁ ≤ ⟨0, hn0⟩ := by
          rcases h0_mem with h | h | h
          · exact le_of_eq h.symm
          · exact absurd h.symm (ne_of_gt (lt_of_le_of_lt (Nat.zero_le j₁.1) hlt))
          · exact (List.pairwise_cons.mp hs).1 _ h
        exact le_antisymm hj₁_le0 (Nat.zero_le j₁.1)
      have hj₂_pos : 0 < j₂.1 := by
        have : j₁.1 < j₂.1 := hlt
        rw [hj₁_zero] at this
        exact this
      have htail_eq : tail = ((List.finRange n).erase j₁).erase j₂ := by
        have hp1 : (j₁ :: j₂ :: tail).Perm (j₁ :: (List.finRange n).erase j₁) :=
          hfull.trans (List.perm_cons_erase (List.mem_finRange j₁))
        have hp2 : (j₂ :: tail).Perm ((List.finRange n).erase j₁) := hp1.cons_inv
        have hj₂_mem : j₂ ∈ (List.finRange n).erase j₁ :=
          hp2.subset (List.mem_cons_self ..)
        have hp3 : (j₂ :: tail).Perm (j₂ :: ((List.finRange n).erase j₁).erase j₂) :=
          hp2.trans (List.perm_cons_erase hj₂_mem)
        exact list_eq_of_perm_pairwise hp3.cons_inv
          (List.pairwise_cons.mp hs).2
          ((finRange_erase_pairwise j₁).sublist List.erase_sublist)
      have hi_eq : i - 1 + 1 = i := by omega
      have hj₂_eq : (⟨j₂.1 - 1 + 1, by omega⟩ : Fin n) = j₂ := by
        ext; simp; omega
      apply Subtype.ext
      simp only [PermBasisIdx.b3.injEq]
      refine ⟨hj₁_zero.symm, hj₂_eq, ?_, hi_eq⟩
      calc
        ((List.finRange n).erase ⟨0, by omega⟩).erase ⟨j₂.1 - 1 + 1, by omega⟩
          = ((List.finRange n).erase j₁).erase j₂ := by rw [← hj₁_zero, hj₂_eq]
        _ = tail := htail_eq.symm

/-- For $X = \{x_1, \dots, x_n\}$ with $n > 2$, the multilinear component of $P_{p,q}(X)$ over a
field $K$ has dimension $n + (n - 1)^2$. -/
theorem finrank_multilinearPermMutation (K : Type*) (n : ℕ) [Field K] (hn : 2 < n) :
    Module.finrank K (multilinearPermMutation K n) = n + (n - 1) ^ 2 := by
  let e := multilinearBasisEquiv hn
  have hli : LinearIndependent K
      (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
        (⟨mutationBasisElem K (Fin n) u.1, by
          rw [multilinearPermMutation_eq_span n hn]
          exact Submodule.subset_span ⟨u, rfl⟩⟩ :
          multilinearPermMutation K n)) := by
    have hcomp := (linearIndependent_mutationBasisElem K (Fin n)).comp
      (Subtype.val : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } →
        PermBasisIdx (Fin n))
      Subtype.val_injective
    exact LinearIndependent.of_comp (multilinearPermMutation K n).subtype hcomp
  have hspan : ⊤ ≤ Submodule.span K (Set.range
      (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
        (⟨mutationBasisElem K (Fin n) u.1, by
          rw [multilinearPermMutation_eq_span n hn]
          exact Submodule.subset_span ⟨u, rfl⟩⟩ :
          multilinearPermMutation K n))) := by
    have hmem : ∀ y (hy : y ∈ Submodule.span K (Set.range
        (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
          mutationBasisElem K (Fin n) u.1))),
        (⟨y, by rw [multilinearPermMutation_eq_span n hn]; exact hy⟩ :
          multilinearPermMutation K n) ∈ Submodule.span K (Set.range
            (fun u : { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } ↦
              (⟨mutationBasisElem K (Fin n) u.1, by
                rw [multilinearPermMutation_eq_span n hn]
                exact Submodule.subset_span ⟨u, rfl⟩⟩ :
                multilinearPermMutation K n))) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨u, rfl⟩
        exact Submodule.subset_span ⟨u, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add a b _ _ iha ihb => exact Submodule.add_mem _ iha ihb
      | smul r a _ iha => exact Submodule.smul_mem _ r iha
    rintro ⟨x, hx⟩ _
    rw [multilinearPermMutation_eq_span n hn] at hx
    exact hmem x hx
  let b : Module.Basis { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } K
      (multilinearPermMutation K n) := Module.Basis.mk hli hspan
  let _ : Fintype { idx : PermBasisIdx (Fin n) // IsMultilinearBasisIdx idx } :=
    Fintype.ofEquiv _ e
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr e.symm, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]

end MultilinearDimension

end Papers.arxiv_2410_10823
