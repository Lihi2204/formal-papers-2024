module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.PiLex
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Combinatorics: Sumset Lower Bound and Sub-Multiplicativity

Unconditional proofs under standard Lean axioms of the two additive-combinatorics pillars used
in `arXiv:2410.21942`:

- **Lemma 2.1 (`lem:sumset-lower-bound`, `main.tex:332-340`)**:
  $|A_1| + \dots + |A_K| \le |A_1 + \dots + A_K| + K - 1$ for nonempty finite sets in $\mathbb{Z}$
  and in $\mathbb{N}^d$ (via lexicographical order).
- **Theorem 3.3 (`thm:submultiplicativity`, Gyarmati–Matolcsi–Ruzsa 2010, `main.tex:422-432`)**:
  For finite sets $A_1, \dots, A_K$ ($K \ge 2$) in any commutative semigroup and
  $B_i = \sum_{j \neq i} A_j$,
  $|A_1 + \dots + A_K| \le (\prod_{i=1}^K |B_i|)^{1 / (K - 1)}$,
  together with the Subset Sum and Unbounded Subset Sum sumset-size bounds (`main.tex:436-448`,
  `main.tex:668-671`, `main.tex:767`).
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Lemma 2.1: Sumset cardinality lower bound (`lem:sumset-lower-bound`, `main.tex:332-340`) -/

private theorem add_left_inj_of_strict {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] (c : α) : Function.Injective (c + ·) := by
  intro a b h
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (by simpa [add_comm] using add_lt_add_left hlt c))
  · rfl
  · exact absurd h.symm (ne_of_lt (by simpa [add_comm] using add_lt_add_left hgt c))

private theorem add_right_inj_of_strict {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] (c : α) : Function.Injective (· + c) := by
  intro a b h
  apply add_left_inj_of_strict c
  simpa [add_comm] using h

private theorem add_lt_add_of_lt_of_le_strict {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] {a b c d : α} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have h1 : a + c < b + c := add_lt_add_left hab c
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact h1
  · exact h1.trans (by simpa [add_comm] using add_lt_add_left hlt b)

/-- Two-set sumset lower bound `|A| + |B| ≤ |A + B| + 1` in any strictly ordered commutative
additive monoid (`main.tex:339`). -/
theorem card_add_ge_linearOrder {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] [DecidableEq α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  have ha₀ : a₀ ∈ A := Finset.min'_mem A hA
  have hb₁ : b₁ ∈ B := Finset.max'_mem B hB
  let S₁ : Finset α := B.image (a₀ + ·)
  let S₂ : Finset α := (A.erase a₀).image (· + b₁)
  have hS₁ : S₁ ⊆ A + B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.add_mem_add ha₀ hb
  have hS₂ : S₂ ⊆ A + B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.add_mem_add (Finset.mem_of_mem_erase ha) hb₁
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 hx₂
    have ha_ne : a ≠ a₀ := (Finset.mem_erase.1 ha).1
    have ha_ge : a₀ ≤ a := Finset.min'_le A a (Finset.mem_of_mem_erase ha)
    have ha_gt : a₀ < a := lt_of_le_of_ne ha_ge ha_ne.symm
    have hb_le : b ≤ b₁ := Finset.le_max' B b hb
    have hlt : a₀ + b < a + b₁ := add_lt_add_of_lt_of_le_strict ha_gt hb_le
    exact ne_of_lt hlt heq.symm
  have hcard₁ : S₁.card = B.card :=
    Finset.card_image_of_injective B (add_left_inj_of_strict a₀)
  have hcard₂ : S₂.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_inj_of_strict b₁),
      Finset.card_erase_of_mem ha₀]
  have hApos : 1 ≤ A.card := hA.card_pos
  have hunion : (S₁ ∪ S₂).card ≤ (A + B).card := Finset.card_le_card (Finset.union_subset hS₁ hS₂)
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂] at hunion
  omega

/-- General `K`-fold sumset cardinality lower bound in a strictly ordered commutative additive
monoid. -/
theorem sum_card_le_card_sum_add_pred {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] [DecidableEq α]
    {K : ℕ} (hK : 1 ≤ K) (A : Fin K → Finset α) (hA : ∀ i, (A i).Nonempty) :
    (∑ i : Fin K, (A i).card) ≤ (∑ i : Fin K, A i).card + K - 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      simp
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hih := ih hK1 (fun i ↦ A i.castSucc) (fun i ↦ hA i.castSucc)
      have hsum_ne : (∑ i : Fin K, A i.castSucc).Nonempty := by
        have haux : ∀ (s : Finset (Fin K)), (∑ i ∈ s, A i.castSucc).Nonempty := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.sum_empty]
            exact ⟨0, Finset.mem_singleton_self 0⟩
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha]
            exact Finset.Nonempty.add (hA a.castSucc) ihs
        exact haux Finset.univ
      have hstep := card_add_ge_linearOrder hsum_ne (hA (Fin.last K))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      omega

/-- **Lemma 2.1 (`lem:sumset-lower-bound`, `main.tex:332-340`)**:
For nonempty finite sets $A_1, \dots, A_K \subseteq \mathbb{Z}$,
$|A_1| + \dots + |A_K| \le |A_1 + \dots + A_K| + K - 1$. -/
theorem sumset_lower_bound_int {K : ℕ} (hK : 1 ≤ K) (A : Fin K → Finset ℤ)
    (hA : ∀ i, (A i).Nonempty) :
    (∑ i : Fin K, (A i).card) ≤ (∑ i : Fin K, A i).card + K - 1 :=
  sum_card_le_card_sum_add_pred hK A hA

private theorem vec_card_add_ge {d : ℕ} {A B : Finset (Fin d → ℕ)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let e : (Fin d → ℕ) ≃+ Lex (Fin d → ℕ) :=
    { toFun := toLex
      invFun := ofLex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let hlin : LinearOrder (Lex (Fin d → ℕ)) := Pi.Lex.linearOrder
  have hmono : @AddLeftStrictMono (Lex (Fin d → ℕ)) _ hlin.toLT :=
    ⟨fun c a b hlt ↦ by
      obtain ⟨i, hpre, hlt_i⟩ := hlt
      exact ⟨i, fun j hj ↦ by change c j + a j = c j + b j; rw [hpre j hj],
        Nat.add_lt_add_left hlt_i (c i)⟩⟩
  let A' : Finset (Lex (Fin d → ℕ)) := A.image e
  let B' : Finset (Lex (Fin d → ℕ)) := B.image e
  have h1 := @card_add_ge_linearOrder (Lex (Fin d → ℕ)) _ hlin hmono _ A' B'
    (hA.image e) (hB.image e)
  have hA' : A'.card = A.card := Finset.card_image_of_injective A e.injective
  have hB' : B'.card = B.card := Finset.card_image_of_injective B e.injective
  have hAB' : A' + B' = (A + B).image e := by
    ext x
    simp only [A', B', Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (map_add e a b).symm⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩
  have hcardAB : (A' + B').card = (A + B).card := by
    rw [hAB', Finset.card_image_of_injective _ e.injective]
  omega

/-- High-dimensional version of Lemma 2.1 (`lem:sumset-lower-bound`, used in `main.tex:686` and
`main.tex:702`): for nonempty finite sets $A_1, \dots, A_K \subseteq \mathbb{N}^d$,
$|A_1| + \dots + |A_K| \le |A_1 + \dots + A_K| + K - 1$. -/
theorem sumset_lower_bound_vec {d K : ℕ} (hK : 1 ≤ K) (A : Fin K → Finset (Fin d → ℕ))
    (hA : ∀ i, (A i).Nonempty) :
    (∑ i : Fin K, (A i).card) ≤ (∑ i : Fin K, A i).card + K - 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0; simp
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hih := ih hK1 (fun i ↦ A i.castSucc) (fun i ↦ hA i.castSucc)
      have hsum_ne : (∑ i : Fin K, A i.castSucc).Nonempty := by
        have haux : ∀ (s : Finset (Fin K)), (∑ i ∈ s, A i.castSucc).Nonempty := by
          intro s
          induction s using Finset.induction with
          | empty => rw [Finset.sum_empty]; exact ⟨0, Finset.mem_singleton_self 0⟩
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha]; exact Finset.Nonempty.add (hA a.castSucc) ihs
        exact haux Finset.univ
      have hstep := vec_card_add_ge hsum_ne (hA (Fin.last K))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      omega

/-! ### Theorem 3.3: Sub-multiplicativity of sumsets (Gyarmati–Matolcsi–Ruzsa 2010) -/

private theorem prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Weighted AM-GM / Minkowski inequality for geometric means:
`(∏ x_i)^{1/m} + (∏ y_i)^{1/m} ≤ (∏ (x_i + y_i))^{1/m}` for `m ≥ 1` and `x_i, y_i ≥ 0`. -/
private theorem rpow_prod_add_rpow_prod_le {m : ℕ} (hm : 1 ≤ m) (x y : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∏ i : Fin m, x i) ^ (1 / (m : ℝ)) + (∏ i : Fin m, y i) ^ (1 / (m : ℝ)) ≤
      (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  by_cases hzero : ∃ i : Fin m, x i + y i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hx₀ : x i₀ = 0 := by linarith [hx i₀, hy i₀]
    have hy₀ : y i₀ = 0 := by linarith [hx i₀, hy i₀]
    have hpx : ∏ i : Fin m, x i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hx₀
    have hpy : ∏ i : Fin m, y i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hy₀
    have hpz : ∏ i : Fin m, (x i + y i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hpx, hpy, hpz, Real.zero_rpow (by positivity)]
    simp
  · push Not at hzero
    have hz_pos : ∀ i : Fin m, 0 < x i + y i := fun i ↦
      lt_of_le_of_ne (add_nonneg (hx i) (hy i)) (Ne.symm (hzero i))
    have hPz_pos : 0 < ∏ i : Fin m, (x i + y i) :=
      Finset.prod_pos fun i _ ↦ hz_pos i
    have hPz_rpow_pos : 0 < (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) :=
      Real.rpow_pos_of_pos hPz_pos _
    have hdiv_x : (∏ i : Fin m, x i) ^ (1 / (m : ℝ)) /
        (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) ≤
        ∑ i : Fin m, (1 / (m : ℝ)) * (x i / (x i + y i)) := by
      have h1 : (∏ i : Fin m, x i) ^ (1 / (m : ℝ)) /
          (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) =
          ∏ i : Fin m, (x i / (x i + y i)) ^ (1 / (m : ℝ)) := by
        rw [← Real.div_rpow (Finset.prod_nonneg fun i _ ↦ hx i) hPz_pos.le,
          ← Finset.prod_div_distrib,
          prod_rpow_eq Finset.univ _ (fun i _ ↦ div_nonneg (hx i) (hz_pos i).le)]
      rw [h1]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (m : ℝ))
        (fun i ↦ x i / (x i + y i))
        (fun _ _ ↦ hinv_nonneg)
        (by simp [hm_pos.ne'])
        (fun i _ ↦ div_nonneg (hx i) (hz_pos i).le)
    have hdiv_y : (∏ i : Fin m, y i) ^ (1 / (m : ℝ)) /
        (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) ≤
        ∑ i : Fin m, (1 / (m : ℝ)) * (y i / (x i + y i)) := by
      have h1 : (∏ i : Fin m, y i) ^ (1 / (m : ℝ)) /
          (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) =
          ∏ i : Fin m, (y i / (x i + y i)) ^ (1 / (m : ℝ)) := by
        rw [← Real.div_rpow (Finset.prod_nonneg fun i _ ↦ hy i) hPz_pos.le,
          ← Finset.prod_div_distrib,
          prod_rpow_eq Finset.univ _ (fun i _ ↦ div_nonneg (hy i) (hz_pos i).le)]
      rw [h1]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (m : ℝ))
        (fun i ↦ y i / (x i + y i))
        (fun _ _ ↦ hinv_nonneg)
        (by simp [hm_pos.ne'])
        (fun i _ ↦ div_nonneg (hy i) (hz_pos i).le)
    have hsum_eq : (∑ i : Fin m, (1 / (m : ℝ)) * (x i / (x i + y i))) +
        (∑ i : Fin m, (1 / (m : ℝ)) * (y i / (x i + y i))) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin m, (1 / (m : ℝ)) * (x i / (x i + y i)) +
          (1 / (m : ℝ)) * (y i / (x i + y i)) = 1 / (m : ℝ) := fun i ↦ by
        rw [← mul_add, ← add_div, div_self (hz_pos i).ne', mul_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp [hm_pos.ne']
    have hdiv_sum : ((∏ i : Fin m, x i) ^ (1 / (m : ℝ)) + (∏ i : Fin m, y i) ^ (1 / (m : ℝ))) /
        (∏ i : Fin m, (x i + y i)) ^ (1 / (m : ℝ)) ≤ 1 := by
      rw [add_div]
      linarith
    exact (div_le_one hPz_rpow_pos).1 hdiv_sum

/-- Helper: shifted forbidden set `W = (c + ∑ A_i) \ F`. -/
private def gmrW {M : Type*} [AddCommMonoid M] [DecidableEq M] {K : ℕ}
    (c : M) (A : Fin K → Finset M) (F : Finset M) : Finset M :=
  ((∑ i : Fin K, A i).image (c + ·)) \ F

/-- Helper: shifted delete-one active set `U_i = {u ∈ c + ∑_{j≠i} A_j | ∃ x ∈ A_i, u + x ∉ F}`. -/
private def gmrU {M : Type*} [AddCommMonoid M] [DecidableEq M] {K : ℕ}
    (c : M) (A : Fin K → Finset M) (F : Finset M) (i : Fin K) : Finset M :=
  ((∑ j ∈ Finset.univ.erase i, A j).image (c + ·)).filter fun u ↦ ∃ x ∈ A i, u + x ∉ F

/-- Base case `K = 2` of the shifted-forbidden Gyarmati–Matolcsi–Ruzsa inequality:
`W` injects into `U 0 × U 1` because `(c + a₁, c + a₀)` determines `c + a₀ + a₁`. -/
private theorem gmr_base_two {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (c : M) (A : Fin 2 → Finset M) (F : Finset M) :
    ((gmrW c A F).card : ℝ) ≤ (∏ i : Fin 2, ((gmrU c A F i).card : ℝ)) ^ (1 / (1 : ℝ)) := by
  simp only [div_one, Real.rpow_one, Fin.prod_univ_two]
  have hnat : (gmrW c A F).card ≤ (gmrU c A F 0).card * (gmrU c A F 1).card := by
    classical
    have hrep : ∀ w ∈ gmrW c A F, ∃ a₀ ∈ A 0, ∃ a₁ ∈ A 1, c + (a₀ + a₁) = w := by
      intro w hw
      have hw' := (Finset.mem_sdiff.1 hw).1
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw'
      rw [Fin.sum_univ_two] at hs
      obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Finset.mem_add.1 hs
      exact ⟨a₀, ha₀, a₁, ha₁, rfl⟩
    let f : {w // w ∈ gmrW c A F} → M × M := fun ⟨w, hw⟩ ↦
      let a₀ := (hrep w hw).choose
      let a₁ := (hrep w hw).choose_spec.2.choose
      (c + a₁, c + a₀)
    have hmem : ∀ x : {w // w ∈ gmrW c A F}, f x ∈ gmrU c A F 0 ×ˢ gmrU c A F 1 := by
      rintro ⟨w, hw⟩
      have hspec := (hrep w hw).choose_spec
      set a₀ := (hrep w hw).choose
      have ha₀ : a₀ ∈ A 0 := hspec.1
      have hspec1 := hspec.2.choose_spec
      set a₁ := hspec.2.choose
      have ha₁ : a₁ ∈ A 1 := hspec1.1
      have hweq : c + (a₀ + a₁) = w := hspec1.2
      have hwF : w ∉ F := (Finset.mem_sdiff.1 hw).2
      rw [Finset.mem_product]
      constructor
      · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a₁, ?_, rfl⟩, a₀, ha₀, ?_⟩
        · have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
          rw [herase, Finset.sum_singleton]; exact ha₁
        · have : c + a₁ + a₀ = w := by rw [← hweq]; ac_rfl
          rwa [this]
      · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a₀, ?_, rfl⟩, a₁, ha₁, ?_⟩
        · have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
          rw [herase, Finset.sum_singleton]; exact ha₀
        · have : c + a₀ + a₁ = w := by rw [← hweq]; ac_rfl
          rwa [this]
    have hinj : Function.Injective f := by
      rintro ⟨w, hw⟩ ⟨w', hw'⟩ hfeq
      have hspec := (hrep w hw).choose_spec
      have hspec1 := hspec.2.choose_spec
      have hspec' := (hrep w' hw').choose_spec
      have hspec1' := hspec'.2.choose_spec
      set a₀ := (hrep w hw).choose
      set a₁ := hspec.2.choose
      set a₀' := (hrep w' hw').choose
      set a₁' := hspec'.2.choose
      have h1 : c + a₁ = c + a₁' := congrArg Prod.fst hfeq
      have h2 : c + a₀ = c + a₀' := congrArg Prod.snd hfeq
      apply Subtype.ext
      calc
        w = c + (a₀ + a₁) := hspec1.2.symm
        _ = (c + a₀) + a₁ := (add_assoc c a₀ a₁).symm
        _ = (c + a₀') + a₁ := by rw [h2]
        _ = (c + a₁) + a₀' := by ac_rfl
        _ = (c + a₁') + a₀' := by rw [h1]
        _ = c + (a₀' + a₁') := by ac_rfl
        _ = w' := hspec1'.2
    calc
      (gmrW c A F).card = Fintype.card {w // w ∈ gmrW c A F} := (Fintype.card_coe _).symm
      _ ≤ (gmrU c A F 0 ×ˢ gmrU c A F 1).card := by
        have hcard : Fintype.card {w // w ∈ gmrW c A F} ≤
            Fintype.card {p // p ∈ gmrU c A F 0 ×ˢ gmrU c A F 1} :=
          Fintype.card_le_of_injective (fun x ↦ ⟨f x, hmem x⟩)
            (fun x y h ↦ hinj (congrArg Subtype.val h))
        simpa using hcard
      _ = (gmrU c A F 0).card * (gmrU c A F 1).card := Finset.card_product _ _
  exact_mod_cast hnat

/-- Single-element insertion step on `A 0` for the inductive proof of Gyarmati–Matolcsi–Ruzsa. -/
private theorem gmr_insert_step {M : Type*} [AddCommMonoid M] [DecidableEq M] {K : ℕ}
    (hK2 : 2 ≤ K) (c : M) (a : M) (A0' : Finset M) (tail : Fin K → Finset M) (F : Finset M)
    (ihOuter : ∀ (c' : M) (B : Fin K → Finset M) (F' : Finset M),
      ((gmrW c' B F').card : ℝ) ≤
        (∏ i : Fin K, ((gmrU c' B F' i).card : ℝ)) ^ (1 / ((K - 1 : ℕ) : ℝ)))
    (ihInner : ((gmrW c (Fin.cons (α := fun _ ↦ Finset M) A0' tail) F).card : ℝ) ≤
      (∏ i : Fin (K + 1),
        ((gmrU c (Fin.cons (α := fun _ ↦ Finset M) A0' tail) F i).card : ℝ)) ^ (1 / (K : ℝ))) :
    ((gmrW c (Fin.cons (α := fun _ ↦ Finset M) (insert a A0') tail) F).card : ℝ) ≤
      (∏ i : Fin (K + 1),
        ((gmrU c (Fin.cons (α := fun _ ↦ Finset M) (insert a A0') tail) F i).card : ℝ)) ^
          (1 / (K : ℝ)) := by
  let A' : Fin (K + 1) → Finset M := Fin.cons (α := fun _ ↦ Finset M) A0' tail
  let A'' : Fin (K + 1) → Finset M := Fin.cons (α := fun _ ↦ Finset M) (insert a A0') tail
  let F' : Finset M := F ∪ (∑ i : Fin (K + 1), A' i).image (c + ·)
  -- Step 1: `|W''| ≤ |W'| + |Wa|`.
  have hW_sub : gmrW c A'' F ⊆ gmrW c A' F ∪ gmrW (c + a) tail F' := by
    intro w hw
    obtain ⟨hw_im, hwF⟩ := Finset.mem_sdiff.1 hw
    by_cases hw_old : w ∈ (∑ i : Fin (K + 1), A' i).image (c + ·)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hw_old, hwF⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw_im
        rw [Fin.sum_univ_succ] at hs
        simp only [A'', Fin.cons_zero, Fin.cons_succ] at hs
        obtain ⟨x0, hx0, y, hy, rfl⟩ := Finset.mem_add.1 hs
        rcases Finset.mem_insert.1 hx0 with hx_eq | hx0'
        · rw [hx_eq]
          exact Finset.mem_image.2 ⟨y, hy, add_assoc c a y⟩
        · exfalso
          apply hw_old
          refine Finset.mem_image.2 ⟨x0 + y, ?_, rfl⟩
          rw [Fin.sum_univ_succ]
          simp only [A', Fin.cons_zero, Fin.cons_succ]
          exact Finset.add_mem_add hx0' hy
      · simp [F', hwF, hw_old]
  have hW_card : ((gmrW c A'' F).card : ℝ) ≤
      ((gmrW c A' F).card : ℝ) + ((gmrW (c + a) tail F').card : ℝ) := by
    have h1 : (gmrW c A'' F).card ≤ (gmrW c A' F).card + (gmrW (c + a) tail F').card :=
      (Finset.card_le_card hW_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  -- Step 2: `U' 0 ⊆ U'' 0` and `|Wa| ≤ |U'' 0|`.
  have hU0_mono : gmrU c A' F 0 ⊆ gmrU c A'' F 0 := by
    intro u hu
    obtain ⟨hu_im, x, hx, hux⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨?_, x, Finset.mem_insert_of_mem hx, hux⟩
    have heq : ∑ j ∈ Finset.univ.erase (0 : Fin (K + 1)), A'' j =
        ∑ j ∈ Finset.univ.erase (0 : Fin (K + 1)), A' j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.1 hj).1
      rfl
    simpa [heq] using hu_im
  have hWa_le_U0 : (gmrW (c + a) tail F').card ≤ (gmrU c A'' F 0).card := by
    have hsub : gmrW (c + a) tail F' ⊆ (gmrU c A'' F 0).image (· + a) := by
      intro w hw
      obtain ⟨hw_im, hwF'⟩ := Finset.mem_sdiff.1 hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw_im
      have hwF : c + a + y ∉ F := fun h ↦ hwF' (Finset.mem_union_left _ h)
      refine Finset.mem_image.2 ⟨c + y, ?_, by ac_rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨y, ?_, rfl⟩, a,
        Finset.mem_insert_self a A0', ?_⟩
      · have herase : ∑ j ∈ Finset.univ.erase (0 : Fin (K + 1)), A'' j = ∑ i : Fin K, tail i := by
          refine (Finset.sum_bij (fun i _ ↦ i.succ) ?_ ?_ ?_ ?_).symm
          · intro i _; exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
          · intro i₁ _ i₂ _ h; exact Fin.succ_inj.1 h
          · intro j hj
            obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.1 hj).1
            exact ⟨k, Finset.mem_univ k, rfl⟩
          · intro _ _; rfl
        rw [herase]; exact hy
      · have : c + y + a = c + a + y := by ac_rfl
        rwa [this]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Step 3: For each `i : Fin K`, `U' i.succ` and `V i` are disjoint subsets of `U'' i.succ`.
  have hUV_sum : ∀ i : Fin K, ((gmrU c A' F i.succ).card : ℝ) +
      ((gmrU (c + a) tail F' i).card : ℝ) ≤ ((gmrU c A'' F i.succ).card : ℝ) := by
    intro i
    have hsub_erase : ∀ (B : Finset M),
        ∑ j ∈ Finset.univ.erase i.succ, Fin.cons (α := fun _ ↦ Finset M) B tail j =
          B + ∑ j ∈ Finset.univ.erase i, tail j := by
      intro B
      have h0mem : (0 : Fin (K + 1)) ∈ Finset.univ.erase i.succ :=
        Finset.mem_erase.2 ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0mem, Fin.cons_zero]
      congr 1
      refine (Finset.sum_bij (fun k _ ↦ k.succ) ?_ ?_ ?_ ?_).symm
      · intro k hk
        have hki : k ≠ i := (Finset.mem_erase.1 hk).1
        exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero k,
          Finset.mem_erase.2 ⟨fun h ↦ hki (Fin.succ_inj.1 h), Finset.mem_univ _⟩⟩
      · intro k₁ _ k₂ _ h; exact Fin.succ_inj.1 h
      · intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
        have hji : j ≠ i.succ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        exact ⟨k, Finset.mem_erase.2 ⟨fun h ↦ hji (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    have hU'_sub : gmrU c A' F i.succ ⊆ gmrU c A'' F i.succ := by
      intro u hu
      obtain ⟨hu_im, x, hx, hux⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_filter.2 ⟨?_, x, hx, hux⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu_im
      refine Finset.mem_image.2 ⟨s, ?_, rfl⟩
      rw [hsub_erase A0'] at hs
      rw [hsub_erase (insert a A0')]
      obtain ⟨b, hb, r, hr, rfl⟩ := Finset.mem_add.1 hs
      exact Finset.add_mem_add (Finset.mem_insert_of_mem hb) hr
    have hV_sub : gmrU (c + a) tail F' i ⊆ gmrU c A'' F i.succ := by
      intro u hu
      obtain ⟨hu_im, x, hx, hux⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_filter.2 ⟨?_, x, hx, fun h ↦ hux (Finset.mem_union_left _ h)⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hu_im
      refine Finset.mem_image.2 ⟨a + r, ?_, by ac_rfl⟩
      rw [hsub_erase (insert a A0')]
      exact Finset.add_mem_add (Finset.mem_insert_self a A0') hr
    have hdisj : Disjoint (gmrU c A' F i.succ) (gmrU (c + a) tail F' i) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨hu1_im, _⟩ := Finset.mem_filter.1 hu1
      obtain ⟨_, x, hx, hux⟩ := Finset.mem_filter.1 hu2
      apply hux
      refine Finset.mem_union_right _ ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu1_im
      refine Finset.mem_image.2 ⟨x + s, ?_, by ac_rfl⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
      exact Finset.add_mem_add hx hs
    have hnat : (gmrU c A' F i.succ).card + (gmrU (c + a) tail F' i).card ≤
        (gmrU c A'' F i.succ).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hU'_sub hV_sub)
    exact_mod_cast hnat
  -- Step 4: Combine outer IH, inner IH, and weighted AM-GM.
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hOuter := ihOuter (c + a) tail F'
  let u0 : ℝ := ((gmrU c A'' F 0).card : ℝ)
  let x : Fin K → ℝ := fun i ↦ ((gmrU c A' F i.succ).card : ℝ)
  let y : Fin K → ℝ := fun i ↦ ((gmrU (c + a) tail F' i).card : ℝ)
  let z : Fin K → ℝ := fun i ↦ ((gmrU c A'' F i.succ).card : ℝ)
  have hWa_bound : ((gmrW (c + a) tail F').card : ℝ) ≤
      u0 ^ (1 / (K : ℝ)) * (∏ i : Fin K, y i) ^ (1 / (K : ℝ)) := by
    have hWa_nonneg : (0 : ℝ) ≤ (gmrW (c + a) tail F').card := Nat.cast_nonneg _
    have hP_nonneg : (0 : ℝ) ≤ ∏ i : Fin K, y i := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hu0_nonneg : (0 : ℝ) ≤ u0 := Nat.cast_nonneg _
    have hpow1 : ((gmrW (c + a) tail F').card : ℝ) ^ (1 / (K : ℝ)) ≤ u0 ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow hWa_nonneg (Nat.cast_le.2 hWa_le_U0) (by positivity)
    have hpow2 : ((gmrW (c + a) tail F').card : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (K : ℝ)) ≤
        (∏ i : Fin K, y i) ^ (1 / (K : ℝ)) := by
      have h1 := Real.rpow_le_rpow hWa_nonneg hOuter (div_nonneg hKm1_pos.le hK_pos.le)
      rw [← Real.rpow_mul hP_nonneg] at h1
      have hexp : 1 / ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) / (K : ℝ)) = 1 / (K : ℝ) := by
        field_simp [hKm1_pos.ne', hK_pos.ne']
      rwa [hexp] at h1
    have hsum_exp : 1 / (K : ℝ) + ((K - 1 : ℕ) : ℝ) / (K : ℝ) = 1 := by
      have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      rw [hKcast]
      field_simp [hK_pos.ne']
      ring
    calc
      ((gmrW (c + a) tail F').card : ℝ) = ((gmrW (c + a) tail F').card : ℝ) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
      _ = ((gmrW (c + a) tail F').card : ℝ) ^ (1 / (K : ℝ)) *
            ((gmrW (c + a) tail F').card : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (K : ℝ)) := by
          rw [← Real.rpow_add' hWa_nonneg (by linarith), hsum_exp]
      _ ≤ u0 ^ (1 / (K : ℝ)) * (∏ i : Fin K, y i) ^ (1 / (K : ℝ)) :=
          mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hWa_nonneg _) (Real.rpow_nonneg hu0_nonneg _)
  have hW'_bound : ((gmrW c A' F).card : ℝ) ≤
      u0 ^ (1 / (K : ℝ)) * (∏ i : Fin K, x i) ^ (1 / (K : ℝ)) := by
    have hsplit : ∏ i : Fin (K + 1), ((gmrU c A' F i).card : ℝ) =
        ((gmrU c A' F 0).card : ℝ) * ∏ i : Fin K, x i := Fin.prod_univ_succ _
    have hih : ((gmrW c A' F).card : ℝ) ≤
        ((gmrU c A' F 0).card : ℝ) ^ (1 / (K : ℝ)) * (∏ i : Fin K, x i) ^ (1 / (K : ℝ)) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
        ← hsplit]
      exact ihInner
    have hU0' : ((gmrU c A' F 0).card : ℝ) ^ (1 / (K : ℝ)) ≤ u0 ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Finset.card_le_card hU0_mono))
        (by positivity)
    exact hih.trans (mul_le_mul_of_nonneg_right hU0'
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _))
  have hamgm := rpow_prod_add_rpow_prod_le (m := K) (by omega) x y
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
  have hprod_mono : (∏ i : Fin K, (x i + y i)) ^ (1 / (K : ℝ)) ≤
      (∏ i : Fin K, z i) ^ (1 / (K : ℝ)) := by
    have hle : ∏ i : Fin K, (x i + y i) ≤ ∏ i : Fin K, z i := by
      have haux : ∀ (s : Finset (Fin K)), ∏ i ∈ s, (x i + y i) ≤ ∏ i ∈ s, z i := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert b s hb ihs =>
          rw [Finset.prod_insert hb, Finset.prod_insert hb]
          exact mul_le_mul (hUV_sum b) ihs
            (Finset.prod_nonneg fun i _ ↦ add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      exact haux Finset.univ
    exact Real.rpow_le_rpow
      (Finset.prod_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hle (by positivity)
  have hfinal_split : (∏ i : Fin (K + 1), ((gmrU c A'' F i).card : ℝ)) ^ (1 / (K : ℝ)) =
      u0 ^ (1 / (K : ℝ)) * (∏ i : Fin K, z i) ^ (1 / (K : ℝ)) := by
    rw [Fin.prod_univ_succ, Real.mul_rpow (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  change ((gmrW c A'' F).card : ℝ) ≤
    (∏ i : Fin (K + 1), ((gmrU c A'' F i).card : ℝ)) ^ (1 / (K : ℝ))
  rw [hfinal_split]
  have hcomb : ((gmrW c A' F).card : ℝ) + ((gmrW (c + a) tail F').card : ℝ) ≤
      u0 ^ (1 / (K : ℝ)) * ((∏ i : Fin K, x i) ^ (1 / (K : ℝ)) +
        (∏ i : Fin K, y i) ^ (1 / (K : ℝ))) := by
    rw [mul_add]
    exact add_le_add hW'_bound hWa_bound
  exact (hW_card.trans hcomb).trans
    (mul_le_mul_of_nonneg_left (hamgm.trans hprod_mono)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Key shifted-forbidden generalization of Gyarmati–Matolcsi–Ruzsa (2010) in any commutative
additive monoid `M`. -/
private theorem gmr_shifted_forbidden {M : Type*} [AddCommMonoid M] [DecidableEq M] :
    ∀ (K : ℕ), 2 ≤ K →
      ∀ (c : M) (A : Fin K → Finset M) (F : Finset M),
        ((gmrW c A F).card : ℝ) ≤
          (∏ i : Fin K, ((gmrU c A F i).card : ℝ)) ^ (1 / ((K - 1 : ℕ) : ℝ)) := by
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK1 : K = 1
    · subst hK1
      intro c A F
      simpa using gmr_base_two c A F
    · have hK2 : 2 ≤ K := by omega
      intro c A F
      let tail : Fin K → Finset M := fun i ↦ A i.succ
      have hA_eq : ∀ (A0 : Finset M),
          ((gmrW c (Fin.cons (α := fun _ ↦ Finset M) A0 tail) F).card : ℝ) ≤
            (∏ i : Fin (K + 1),
              ((gmrU c (Fin.cons (α := fun _ ↦ Finset M) A0 tail) F i).card : ℝ)) ^
                (1 / (K : ℝ)) := by
        intro A0
        induction A0 using Finset.induction with
        | empty =>
          have hsum_empty :
              ∑ i : Fin (K + 1), Fin.cons (α := fun _ ↦ Finset M) (∅ : Finset M) tail i = ∅ := by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            exact Finset.empty_add _
          simp only [gmrW, hsum_empty, Finset.image_empty, Finset.empty_sdiff, Finset.card_empty,
            Nat.cast_zero]
          exact Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _
        | insert a A0' _ ihA0 =>
          exact gmr_insert_step hK2 c a A0' tail F (ih hK2) ihA0
      have hA_cons : Fin.cons (α := fun _ ↦ Finset M) (A 0) tail = A := by
        funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      simpa only [hA_cons, Nat.add_sub_cancel] using hA_eq (A 0)

/-- **Theorem 3.3 (`thm:submultiplicativity`, Gyarmati–Matolcsi–Ruzsa 2010, `main.tex:422-432`)**,
in any commutative additive monoid:
$|A_1 + \dots + A_K| \le (\prod_{i=1}^K |B_i|)^{1 / (K - 1)}$ where
$B_i = \sum_{j \neq i} A_j$. -/
theorem submultiplicativity_sumsets_monoid {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {K : ℕ} (hK : 2 ≤ K) (A : Fin K → Finset M) :
    ((∑ i : Fin K, A i).card : ℝ) ≤
      (∏ i : Fin K, ((∑ j ∈ Finset.univ.erase i, A j).card : ℝ)) ^
        (1 / ((K - 1 : ℕ) : ℝ)) := by
  have h := gmr_shifted_forbidden K hK 0 A ∅
  have hW : gmrW 0 A ∅ = ∑ i : Fin K, A i := by
    simp [gmrW]
  rw [hW] at h
  refine h.trans ?_
  gcongr with i _
  intro u hu
  have hu1 := (Finset.mem_filter.1 hu).1
  simpa using hu1

/-- Nonempty `Finset` sum in an arbitrary commutative semigroup (no identity element required). -/
def semigroupSum {S : Type*} [AddCommSemigroup S] [DecidableEq S] :
    ∀ {n : ℕ}, (Fin (n + 1) → Finset S) → Finset S
  | 0, A => A 0
  | _ + 1, A => semigroupSum (fun i ↦ A i.castSucc) + A (Fin.last _)

/-- Delete-one `(K - 1)`-fold sumset $B_i = \sum_{j \in [K] \setminus \{i\}} A_j$ in an arbitrary
commutative semigroup for $K = n + 2 \ge 2$. -/
def semigroupSumErase {S : Type*} [AddCommSemigroup S] [DecidableEq S] {n : ℕ}
    (A : Fin (n + 2) → Finset S) (i : Fin (n + 2)) : Finset S :=
  semigroupSum fun j : Fin (n + 1) ↦ A (i.succAbove j)

/-- Private wrapper adjoining an additive identity to any commutative semigroup. -/
private structure AdjoinZero (S : Type*) where
  val : Option S
deriving DecidableEq

private def AdjoinZero.add {S : Type*} [AddCommSemigroup S] :
    AdjoinZero S → AdjoinZero S → AdjoinZero S
  | ⟨none⟩, y => y
  | x, ⟨none⟩ => x
  | ⟨some a⟩, ⟨some b⟩ => ⟨some (a + b)⟩

private local instance instAddAdjoinZero {S : Type*} [AddCommSemigroup S] :
    Add (AdjoinZero S) := ⟨AdjoinZero.add⟩

private local instance instZeroAdjoinZero {S : Type*} : Zero (AdjoinZero S) := ⟨⟨none⟩⟩

private def AdjoinZero.nsmul {S : Type*} [AddCommSemigroup S] :
    ℕ → AdjoinZero S → AdjoinZero S
  | 0, _ => 0
  | n + 1, x => AdjoinZero.nsmul n x + x

private local instance instAddCommMonoidAdjoinZero {S : Type*} [AddCommSemigroup S] :
    AddCommMonoid (AdjoinZero S) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg (fun x ↦ AdjoinZero.mk (some x)) (add_assoc _ _ _)
  zero_add := by rintro ⟨a⟩; cases a <;> rfl
  add_zero := by rintro ⟨a⟩; cases a <;> rfl
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;>
      first | rfl | exact congrArg (fun x ↦ AdjoinZero.mk (some x)) (add_comm _ _)
  nsmul := AdjoinZero.nsmul
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl

private def AdjoinZero.of {S : Type*} (x : S) : AdjoinZero S := ⟨some x⟩

private theorem AdjoinZero.of_injective (S : Type*) :
    Function.Injective (AdjoinZero.of (S := S)) :=
  fun _ _ h ↦ Option.some.inj (congrArg AdjoinZero.val h)

private theorem semigroupSum_image_adjoin {S : Type*} [AddCommSemigroup S] [DecidableEq S] :
    ∀ {n : ℕ} (A : Fin (n + 1) → Finset S),
      (∑ i : Fin (n + 1), (A i).image AdjoinZero.of) = (semigroupSum A).image AdjoinZero.of
  | 0, A => by simp [semigroupSum]
  | n + 1, A => by
    rw [Fin.sum_univ_castSucc, semigroupSum_image_adjoin (fun i ↦ A i.castSucc), semigroupSum]
    ext y
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨AdjoinZero.of a, ⟨a, ha, rfl⟩, AdjoinZero.of b, ⟨b, hb, rfl⟩, rfl⟩

/-- **Theorem 3.3 (`thm:submultiplicativity`, Gyarmati–Matolcsi–Ruzsa 2010, `main.tex:422-432`)**,
at full commutative-semigroup generality (`[AddCommSemigroup S]`):
for finite sets $A_1, \dots, A_K$ ($K = n + 2 \ge 2$) in any commutative semigroup and
$B_i = \sum_{j \in [K] \setminus \{i\}} A_j$,
$$|A_1 + \dots + A_K| \le \left(\prod_{i=1}^K |B_i|\right)^{\frac{1}{K - 1}}.$$ -/
theorem submultiplicativity_sumsets {S : Type*} [AddCommSemigroup S] [DecidableEq S]
    {n : ℕ} (A : Fin (n + 2) → Finset S) :
    ((semigroupSum A).card : ℝ) ≤
      (∏ i : Fin (n + 2), ((semigroupSumErase A i).card : ℝ)) ^
        (1 / ((n + 1 : ℕ) : ℝ)) := by
  let A' : Fin (n + 2) → Finset (AdjoinZero S) := fun i ↦ (A i).image AdjoinZero.of
  have h := submultiplicativity_sumsets_monoid (K := n + 2) (by omega) A'
  have hsum : ∑ i : Fin (n + 2), A' i = (semigroupSum A).image AdjoinZero.of :=
    semigroupSum_image_adjoin A
  have hcard_lhs : (∑ i : Fin (n + 2), A' i).card = (semigroupSum A).card := by
    rw [hsum, Finset.card_image_of_injective _ (AdjoinZero.of_injective S)]
  have hcard_rhs : ∀ i : Fin (n + 2),
      (∑ j ∈ Finset.univ.erase i, A' j).card = (semigroupSumErase A i).card := by
    intro i
    have herase : ∑ j ∈ Finset.univ.erase i, A' j = ∑ k : Fin (n + 1), A' (i.succAbove k) := by
      refine (Finset.sum_bij (fun k _ ↦ i.succAbove k) ?_ ?_ ?_ ?_).symm
      · intro k _; exact Finset.mem_erase.2 ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
      · intro k₁ _ k₂ _ heq; exact Fin.succAbove_right_injective heq
      · intro j hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hj).1
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro _ _; rfl
    rw [herase, semigroupSum_image_adjoin (fun k ↦ A (i.succAbove k)),
      Finset.card_image_of_injective _ (AdjoinZero.of_injective S)]
    rfl
  rw [hcard_lhs] at h
  have hsub : n + 2 - 1 = n + 1 := rfl
  simpa only [hcard_rhs, hsub] using h

/-! ### Subset Sum and Unbounded Subset Sum applications (`main.tex:436-448, 668-671, 767`) -/

/-- Recursive small-item target
$\lfloor (1 + 1/K) \cdot (t / K) \rfloor = \lfloor (K + 1) t / K^2 \rfloor$. -/
@[expose]
def smallTarget (K t : ℕ) : ℕ :=
  ((K + 1) * t) / (K * K)

/-- Key inequality $(K - 1) \cdot \lfloor (K + 1) t / K^2 \rfloor \le t$ for all $K \ge 1$. -/
theorem mul_smallTarget_le (K t : ℕ) :
    (K - 1) * smallTarget K t ≤ t := by
  by_cases hK : K = 0
  · subst hK; simp [smallTarget]
  · have hK2 : 0 < K * K := Nat.mul_pos (Nat.pos_of_ne_zero hK) (Nat.pos_of_ne_zero hK)
    have hdiv : smallTarget K t * (K * K) ≤ (K + 1) * t := Nat.div_mul_le_self _ _
    have h1 : (K - 1) * (K + 1) ≤ K * K := by
      cases K with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    have h2 : (K - 1) * smallTarget K t * (K * K) ≤ t * (K * K) := by
      calc
        (K - 1) * smallTarget K t * (K * K)
          = (K - 1) * (smallTarget K t * (K * K)) := by ring
        _ ≤ (K - 1) * ((K + 1) * t) := Nat.mul_le_mul_left _ hdiv
        _ = (K - 1) * (K + 1) * t := by ring
        _ ≤ K * K * t := Nat.mul_le_mul_right _ h1
        _ = t * (K * K) := by ring
    exact Nat.le_of_mul_le_mul_right h2 hK2

/-- Real upper bound on `smallTarget K t`: `smallTarget K t ≤ (1 + 1/K) * (t / K)`. -/
theorem smallTarget_cast_le {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    (smallTarget K t : ℝ) ≤ (1 + 1 / (K : ℝ)) * ((t : ℝ) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hdiv : ((smallTarget K t : ℕ) : ℝ) * ((K * K : ℕ) : ℝ) ≤ (((K + 1) * t : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ((K + 1) * t) (K * K)
  have hK2pos : (0 : ℝ) < (K : ℝ) * (K : ℝ) := mul_pos hKpos hKpos
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hdiv
  have hle : (smallTarget K t : ℝ) ≤ ((K : ℝ) + 1) * (t : ℝ) / ((K : ℝ) * (K : ℝ)) :=
    (le_div_iff₀ hK2pos).2 hdiv
  calc
    (smallTarget K t : ℝ) ≤ ((K : ℝ) + 1) * (t : ℝ) / ((K : ℝ) * (K : ℝ)) := hle
    _ = (1 + 1 / (K : ℝ)) * ((t : ℝ) / (K : ℝ)) := by
      field_simp [hKpos.ne']

/-- For `K ≥ 4`, `smallTarget K t ≤ t / 2`. -/
theorem smallTarget_le_half_of_ge_four {K t : ℕ} (hK : 4 ≤ K) :
    smallTarget K t ≤ t / 2 := by
  unfold smallTarget
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have h1 : (K + 1) * t / (K * K) * (K * K) ≤ (K + 1) * t := Nat.div_mul_le_self _ _
  have h2 : 2 * (K + 1) ≤ K * K := by nlinarith
  have h3 : 2 * ((K + 1) * t / (K * K)) * (K * K) ≤ t * (K * K) := by nlinarith
  have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity : 0 < K * K)
  omega

/-- Strict real inequality implied by `smallTarget K t < m`. -/
theorem div_lt_of_smallTarget_lt {K t m : ℕ} (hK : 1 ≤ K) (h : smallTarget K t < m) :
    ((K : ℝ) + 1) * (t : ℝ) / ((K : ℝ) * (K : ℝ)) < (m : ℝ) := by
  unfold smallTarget at h
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hnat : ((K + 1) * t) / (K * K) + 1 ≤ m := by omega
  have hlt_div : (K + 1) * t < m * (K * K) := by
    have h1 := Nat.lt_div_mul_add (a := (K + 1) * t) (b := K * K) (by positivity)
    have h2 : ((K + 1) * t / (K * K) + 1) * (K * K) =
        (K + 1) * t / (K * K) * (K * K) + K * K := by ring
    have h3 := Nat.mul_le_mul_right (K * K) hnat
    omega
  rw [div_lt_iff₀ (mul_pos hKpos hKpos)]
  exact_mod_cast hlt_div

/-- Lower bound characterization `m ≤ smallTarget K t` from `m * K² ≤ (K + 1) * t`. -/
theorem le_smallTarget_of_mul_le {K t m : ℕ} (hK : 1 ≤ K) (h : m * (K * K) ≤ (K + 1) * t) :
    m ≤ smallTarget K t :=
  (Nat.le_div_iff_mul_le (Nat.mul_pos hK hK)).2 h

/-- Real bound `K * smallTarget K t ≤ ((K + 1) / K) * t` for `K ≥ 1`. -/
theorem mul_smallTarget_cast_le {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    (K : ℝ) * (smallTarget K t : ℝ) ≤ (((K : ℝ) + 1) / (K : ℝ)) * (t : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 := mul_le_mul_of_nonneg_left (smallTarget_cast_le hK t) hKpos.le
  refine h1.trans_eq ?_
  field_simp [hKpos.ne']

/-- Application of Theorem 3.3 to bounded subset sums (`main.tex:436-448, 668-671`):
for any partition `X : Fin K → Multiset (Fin d → ℕ)` with `K ≥ 2`,
$\left|\sum_{k=1}^K \mathcal{S}(X_k, t')\right| \le
  |\mathcal{S}(\sum_k X_k, t)|^{1 + 1/(K - 1)}$. -/
theorem card_sum_small_subsetSums_le {d K : ℕ} (hK : 2 ≤ K)
    (X : Fin K → Multiset (Fin d → ℕ)) (t : ℕ) :
    ((∑ k : Fin K, subsetSumsUpTo d (X k) (smallTarget K t)).card : ℝ) ≤
      ((subsetSumsUpTo d (∑ k : Fin K, X k) t).card : ℝ) ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := by
  let A : Fin K → Finset (Fin d → ℕ) := fun k ↦ subsetSumsUpTo d (X k) (smallTarget K t)
  have hsub : ∀ i : Fin K,
      ∑ j ∈ Finset.univ.erase i, A j ⊆ subsetSumsUpTo d (∑ k : Fin K, X k) t := by
    intro i
    have hsum_le : ∑ j ∈ Finset.univ.erase i, smallTarget K t ≤ t := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      exact mul_smallTarget_le K t
    have hX_le : ∑ j ∈ Finset.univ.erase i, X j ≤ ∑ k : Fin K, X k := by
      have hsplit : ∑ k : Fin K, X k = X i + ∑ j ∈ Finset.univ.erase i, X j :=
        (Finset.add_sum_erase Finset.univ X (Finset.mem_univ i)).symm
      rw [hsplit]
      exact Multiset.le_add_left _ _
    exact (sum_subsetSumsUpTo_subset d (Finset.univ.erase i) X
      (fun _ ↦ smallTarget K t) hsum_le).trans (subsetSumsUpTo_mono hX_le)
  have hgmr := submultiplicativity_sumsets_monoid hK A
  set S := ((subsetSumsUpTo d (∑ k : Fin K, X k) t).card : ℝ)
  have hS_pos : 0 < S := Nat.cast_pos.2 (card_subsetSumsUpTo_pos d _ t)
  have hprod : ∏ i : Fin K, ((∑ j ∈ Finset.univ.erase i, A j).card : ℝ) ≤ S ^ K := by
    calc
      ∏ i : Fin K, ((∑ j ∈ Finset.univ.erase i, A j).card : ℝ)
        ≤ ∏ _i : Fin K, S := by
          gcongr with i _
          exact Nat.cast_le.2 (Finset.card_le_card (hsub i))
      _ = S ^ K := by simp
  have hrpow : (∏ i : Fin K, ((∑ j ∈ Finset.univ.erase i, A j).card : ℝ)) ^
      (1 / ((K - 1 : ℕ) : ℝ)) ≤ S ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := by
    calc
      (∏ i : Fin K, ((∑ j ∈ Finset.univ.erase i, A j).card : ℝ)) ^ (1 / ((K - 1 : ℕ) : ℝ))
        ≤ (S ^ K) ^ (1 / ((K - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod (by positivity)
      _ = S ^ ((K : ℝ) * (1 / ((K - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast S K, ← Real.rpow_mul hS_pos.le]
      _ = S ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := by
          congr 1
          have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
          rw [hKcast]
          have hne : (K : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
          field_simp [hne]
          ring
  exact hgmr.trans hrpow

/-- When $K - 1 \ge \ln |\mathcal{S}(X, t)|$, Theorem 3.3 bounds the $K$-fold sumset by
$e \cdot |\mathcal{S}(X, t)|$ (`main.tex:448, 672`). -/
theorem card_sum_small_subsetSums_le_exp_mul {d K : ℕ} (hK : 2 ≤ K)
    (X : Fin K → Multiset (Fin d → ℕ)) (t : ℕ)
    (hKlog : Real.log ((subsetSumsUpTo d (∑ k : Fin K, X k) t).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ)) :
    ((∑ k : Fin K, subsetSumsUpTo d (X k) (smallTarget K t)).card : ℝ) ≤
      Real.exp 1 * ((subsetSumsUpTo d (∑ k : Fin K, X k) t).card : ℝ) := by
  have h1 := card_sum_small_subsetSums_le hK X t
  set S := ((subsetSumsUpTo d (∑ k : Fin K, X k) t).card : ℝ)
  have hS_pos : 0 < S := Nat.cast_pos.2 (card_subsetSumsUpTo_pos d _ t)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hfactor : S ^ (1 / ((K - 1 : ℕ) : ℝ)) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hS_pos]
    refine Real.exp_le_exp.2 ?_
    have : Real.log S / ((K - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hKm1_pos).2 hKlog
    linarith [show Real.log S * (1 / ((K - 1 : ℕ) : ℝ)) = Real.log S / ((K - 1 : ℕ) : ℝ) by ring]
  calc
    ((∑ k : Fin K, subsetSumsUpTo d (X k) (smallTarget K t)).card : ℝ)
      ≤ S ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := h1
    _ = S ^ (1 : ℝ) * S ^ (1 / ((K - 1 : ℕ) : ℝ)) := Real.rpow_add hS_pos _ _
    _ = S * S ^ (1 / ((K - 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
    _ ≤ S * Real.exp 1 := mul_le_mul_of_nonneg_left hfactor hS_pos.le
    _ = Real.exp 1 * S := mul_comm _ _

/-- Application of Theorem 3.3 to $K$-fold sums of unbounded subset sums (`main.tex:767`):
for `Z₀ = unboundedSubsetSumsUpTo d X (smallTarget K t)` and `K ≥ 2`,
$|K \cdot Z_0| \le |\mathcal{S}^*(X, t)|^{1 + \frac{1}{K - 1}}$. -/
theorem card_k_fold_unbounded_le {d K : ℕ} (hK : 2 ≤ K)
    (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    ((∑ _k : Fin K, unboundedSubsetSumsUpTo d X (smallTarget K t)).card : ℝ) ≤
      ((unboundedSubsetSumsUpTo d X t).card : ℝ) ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := by
  let Z₀ := unboundedSubsetSumsUpTo d X (smallTarget K t)
  have hsub : ∀ i : Fin K,
      ∑ _j ∈ Finset.univ.erase i, Z₀ ⊆ unboundedSubsetSumsUpTo d X t := by
    intro i
    have haux : ∀ (s : Finset (Fin K)),
        ∑ _j ∈ s, Z₀ ⊆ unboundedSubsetSumsUpTo d X (s.card * smallTarget K t) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro z hz
        rw [Finset.sum_empty] at hz
        have hz0 : z = 0 := Finset.mem_singleton.1 hz
        subst hz0
        exact zero_mem_unboundedSubsetSumsUpTo d X _
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
        exact (Finset.add_subset_add_left ih).trans
          (unboundedSubsetSumsUpTo_add_subset d X (smallTarget K t) (s.card * smallTarget K t))
    have hcard_erase : (Finset.univ.erase i).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    refine (haux (Finset.univ.erase i)).trans ?_
    rw [hcard_erase]
    exact unboundedSubsetSumsUpTo_mono_target (mul_smallTarget_le K t)
  have hgmr := submultiplicativity_sumsets_monoid hK (fun _ : Fin K ↦ Z₀)
  set S := ((unboundedSubsetSumsUpTo d X t).card : ℝ)
  have hS_pos : 0 < S := Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty d X t).card_pos
  have hprod : ∏ i : Fin K, ((∑ _j ∈ Finset.univ.erase i, Z₀).card : ℝ) ≤ S ^ K := by
    calc
      ∏ i : Fin K, ((∑ _j ∈ Finset.univ.erase i, Z₀).card : ℝ)
        ≤ ∏ _i : Fin K, S := by
          gcongr with i _
          exact Nat.cast_le.2 (Finset.card_le_card (hsub i))
      _ = S ^ K := by simp
  refine hgmr.trans ?_
  calc
    (∏ i : Fin K, ((∑ _j ∈ Finset.univ.erase i, Z₀).card : ℝ)) ^ (1 / ((K - 1 : ℕ) : ℝ))
      ≤ (S ^ K) ^ (1 / ((K - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod (by positivity)
    _ = S ^ ((K : ℝ) * (1 / ((K - 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast S K, ← Real.rpow_mul hS_pos.le]
    _ = S ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := by
        congr 1
        have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hKcast]
        have hne : (K : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
        field_simp [hne]
        ring

end Papers.arxiv_2410_21942
