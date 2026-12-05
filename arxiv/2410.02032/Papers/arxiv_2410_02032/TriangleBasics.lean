module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Triangle Map `(e, e, e)`: Gauss Substitutions and Two-Letter Words

Formalization of Sections 6.1–6.2 of Garrity–Osterman (`arXiv:2410.02032`), under standard Lean
axioms.

## Main declarations

* `gaussSubstEEE`, `gaussSubstEEE_eq_tripGaussSubst`, `gaussLangSeq`, `gaussLang`:
  Gauss substitutions `G_k = S_1^k ∘ S_0` and their shifted coding languages `L^{(n)}`.
* `hasInfinitelyManyZeros_fareySeq_eee_of_linearIndependent`, `codingLanguage_tripEEE_eq_gaussLang`:
  rationally independent points in `△` have infinitely many `0`s in their `(e, e, e)` Farey
  sequence, and their `S`-adic language agrees with `gaussLang`.
* `isPrimitiveCodingSeq_gaussSubstEEE`, `wordLanguage_eq_codingLanguage_eee_of_linearIndependent`,
  `gaussLang_isExtendable`, `factorComplexity_gaussLang_one`:
  primitivity via strictly positive `3`-step products, extendability, and `p(1) = 3`.
* `mem_gaussLang_length_two_iff`, `gaussLang_two_words`, `multiplicity_nil_gaussLang`:
  classification of allowed two-letter factors and multiplicity of `[]`.

## Source correspondence

* Section 6.1 (`sec:e-e-e1`): Lemma (L795–802), equation `\ref{eee-Gauss}`, Proposition
  (L813–855), Corollary (L857–859).
* Section 6.2 (`sec:eee-length2`): Proposition `two words` and multiplicity of `ε`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

/-! ### 1. Gauss Substitutions and Languages for `(e, e, e)` -/

section GaussBasics

/-- The `(e, e, e)` Gauss substitution `G_k : 0 ↦ [1], 1 ↦ 0^k 2, 2 ↦ 0^{k+1} 2`. -/
def gaussSubstEEE (k : ℕ) : Substitution (Fin 3) := fun a ↦ match a with
  | 0 => [1]
  | 1 => List.replicate k 0 ++ [2]
  | 2 => List.replicate (k + 1) 0 ++ [2]

theorem gaussSubstEEE_def (k : ℕ) : gaussSubstEEE k = fun a ↦ match a with
    | 0 => [1]
    | 1 => List.replicate k 0 ++ [2]
    | 2 => List.replicate (k + 1) 0 ++ [2] := rfl

@[simp, grind =] theorem gaussSubstEEE_zero (k : ℕ) : gaussSubstEEE k 0 = [1] := rfl
@[simp, grind =] theorem gaussSubstEEE_one (k : ℕ) :
    gaussSubstEEE k 1 = List.replicate k 0 ++ [2] := rfl
@[simp, grind =] theorem gaussSubstEEE_two (k : ℕ) :
    gaussSubstEEE k 2 = List.replicate (k + 1) 0 ++ [2] := rfl

/-- Every `(e, e, e)` Gauss substitution is non-erasing. -/
theorem gaussSubstEEE_nonErasing (k : ℕ) : NonErasing (gaussSubstEEE k) := by
  intro a; fin_cases a <;> simp

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma substWord_id {A : Type*} (w : List A) : substWord List.singleton w = w := by
  induction w with | nil => rfl | cons a _ ih => rw [substWord_cons, List.singleton, ih]; rfl

private lemma codingSubst_one {A : Type*} (σ : ℕ → Substitution A) : codingSubst σ 1 = σ 0 := by
  funext x; rw [codingSubst_succ, codingSubst_zero, compSubst_apply, substWord_id]

private lemma iterSubst_tripSubst1EEE (k : ℕ) : ∀ a : Fin 3,
    iterSubst (tripSubst1 1 1 1) k a = match a with
      | 0 => [0] | 1 => [1] | 2 => List.replicate k 0 ++ [2] := by
  have h1 : tripSubst1 1 1 1 = tripSubst1EEE := by funext x; fin_cases x <;> rfl
  have hrep : ∀ r, List.flatMap tripSubst1EEE (List.replicate r 0) = List.replicate r 0 :=
    fun r ↦ by induction r with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]
  induction k with
  | zero => intro a; fin_cases a <;> rfl
  | succ k ih =>
    intro a; rw [iterSubst_succ, compSubst_apply, ih a, h1]
    fin_cases a <;>
      simp [substWord_apply, tripSubst1EEE_apply, hrep, List.replicate_succ', List.append_assoc]

/-- Direct equality `gaussSubstEEE k = tripGaussSubst 1 1 1 k`. -/
theorem gaussSubstEEE_eq_tripGaussSubst (k : ℕ) : gaussSubstEEE k = tripGaussSubst 1 1 1 k := by
  funext a; rw [tripGaussSubst_apply, compSubst_apply]
  have h0 : tripSubst0 1 1 1 = tripSubst0EEE := by funext x; fin_cases x <;> rfl
  rw [h0]; fin_cases a <;> simp [iterSubst_tripSubst1EEE, List.replicate_succ]

/-- The `n`-th de-substituted Gauss language `L^{(n)}` for coding sequence `seq`. -/
def gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : Language (Fin 3) :=
  codingLanguage (fun m ↦ gaussSubstEEE (seq (n + m)))

theorem gaussLangSeq_def (seq : ℕ → ℕ) (n : ℕ) :
    gaussLangSeq seq n = codingLanguage (fun m ↦ gaussSubstEEE (seq (n + m))) := rfl

@[simp, grind =] theorem mem_gaussLangSeq_iff (seq : ℕ → ℕ) (n : ℕ) (w : Word3) :
    w ∈ gaussLangSeq seq n ↔
      ∃ m c, w <:+: codingSubst (fun r ↦ gaussSubstEEE (seq (n + r))) m c := Iff.rfl

/-- The `(e, e, e)` Gauss language `L = L^{(0)}` associated to `seq : ℕ → ℕ`. -/
def gaussLang (seq : ℕ → ℕ) : Language (Fin 3) := gaussLangSeq seq 0

theorem gaussLang_def (seq : ℕ → ℕ) : gaussLang seq = gaussLangSeq seq 0 := rfl

theorem gaussLang_eq_codingLanguage (seq : ℕ → ℕ) :
    gaussLang seq = codingLanguage (fun m ↦ gaussSubstEEE (seq m)) := by
  ext w; simp [gaussLang]

@[simp, grind =] theorem mem_gaussLang_iff (seq : ℕ → ℕ) (w : Word3) :
    w ∈ gaussLang seq ↔ ∃ m c, w <:+: codingSubst (fun r ↦ gaussSubstEEE (seq r)) m c := by
  simp [gaussLang]

theorem nil_mem_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [] ∈ gaussLangSeq seq n :=
  ⟨0, 0, List.nil_infix⟩

private lemma codingSubst_shift {A : Type*} (σ : ℕ → Substitution A) (a b : ℕ) :
    codingSubst σ (a + b) =
      compSubst (codingSubst σ a) (codingSubst (fun r ↦ σ (a + r)) b) := by
  induction b with
  | zero =>
    funext x; rw [Nat.add_zero, compSubst_apply, codingSubst_zero]
    exact (substWord_singleton (codingSubst σ a) x).symm
  | succ b ih =>
    rw [← add_assoc, codingSubst_succ, ih, codingSubst_succ]
    funext x; simp only [compSubst_apply, substWord_compSubst]

/-- Every letter `c : Fin 3` belongs to `gaussLangSeq seq n`. -/
theorem letter_mem_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) (c : Fin 3) :
    [c] ∈ gaussLangSeq seq n := by
  rcases fin3_cases c with rfl | rfl | rfl
  · refine ⟨1, 2, [], List.replicate (seq n) 0 ++ [2], ?_⟩
    rw [codingSubst_one, Nat.add_zero, gaussSubstEEE_two, List.replicate_succ]; simp
  · exact ⟨1, 0, by rw [codingSubst_one, Nat.add_zero, gaussSubstEEE_zero]⟩
  · exact ⟨1, 1, List.replicate (seq n) 0, [], by
      rw [codingSubst_one, Nat.add_zero, gaussSubstEEE_one]; simp⟩

/-- Substituting a word in `gaussLangSeq seq (n + 1)` by `G_{seq n}` stays in
`gaussLangSeq seq n`. -/
theorem gaussLangSeq_succ_subst {seq : ℕ → ℕ} {n : ℕ} {v : Word3}
    (hv : v ∈ gaussLangSeq seq (n + 1)) :
    substWord (gaussSubstEEE (seq n)) v ∈ gaussLangSeq seq n := by
  rcases hv with ⟨m, c, p, q, hpq⟩; refine ⟨1 + m, c, ?_⟩
  rw [codingSubst_shift, compSubst_apply, codingSubst_one, Nat.add_zero]
  have hsh : (fun r ↦ gaussSubstEEE (seq (n + (1 + r)))) =
      (fun r ↦ gaussSubstEEE (seq (n + 1 + r))) := funext fun r ↦ by simp only [Nat.add_assoc]
  rw [hsh]
  refine ⟨substWord (gaussSubstEEE (seq n)) p, substWord (gaussSubstEEE (seq n)) q, ?_⟩
  rw [← substWord_append, ← substWord_append, hpq]

/-- Characterization of `gaussLangSeq seq n` via factors of `G_{seq n}`-images of
`gaussLangSeq seq (n + 1)`. -/
theorem mem_gaussLangSeq_iff_factor_subst {seq : ℕ → ℕ} {n : ℕ} {w : Word3} :
    w ∈ gaussLangSeq seq n ↔
      ∃ v ∈ gaussLangSeq seq (n + 1), w <:+: substWord (gaussSubstEEE (seq n)) v := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hw⟩ ↦ (gaussLangSeq seq n).isFactor_mem hw
    (gaussLangSeq_succ_subst hv)⟩
  rcases hw with ⟨m, c, hwc⟩; cases m with
  | zero =>
    simp only [codingSubst_zero] at hwc
    rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
    · exact ⟨[], nil_mem_gaussLangSeq seq (n + 1), List.nil_infix⟩
    · obtain rfl : a = c := List.mem_singleton.1 (hwc.subset List.mem_cons_self)
      rcases fin3_cases a with rfl | rfl | rfl
      · exact ⟨[2], letter_mem_gaussLangSeq seq (n + 1) 2,
          ⟨[], List.replicate (seq n) 0 ++ [2], by simp [List.replicate_succ]⟩⟩
      · exact ⟨[0], letter_mem_gaussLangSeq seq (n + 1) 0, by simp⟩
      · exact ⟨[1], letter_mem_gaussLangSeq seq (n + 1) 1, ⟨List.replicate (seq n) 0, [], by simp⟩⟩
    · have hlen := hwc.length_le; simp [List.singleton] at hlen
  | succ m =>
    rw [show m + 1 = 1 + m by omega, codingSubst_shift, compSubst_apply, codingSubst_one,
      Nat.add_zero] at hwc
    have hsh : (fun r ↦ gaussSubstEEE (seq (n + (1 + r)))) =
        (fun r ↦ gaussSubstEEE (seq (n + 1 + r))) := funext fun r ↦ by simp only [Nat.add_assoc]
    rw [hsh] at hwc; exact ⟨_, ⟨m, c, List.infix_rfl⟩, hwc⟩

end GaussBasics

/-! ### 2. Farey Sequence Zeros, Coding Equivalence, Primitivity, and Extendability -/

section FareyAndPrimitivity

private lemma linearIndependent_fin3_iff {v : Fin 3 → ℝ} :
    LinearIndependent ℚ v ↔ ∀ g : Fin 3 → ℚ, (∑ j, (g j : ℝ) * v j = 0) → g = 0 := by
  rw [linearIndependent_iff']
  refine ⟨fun h g hg ↦ funext fun i ↦ h Finset.univ g
      (by simpa [Rat.smul_def, smul_eq_mul] using hg) i (Finset.mem_univ i),
    fun h s g hg i hi ↦ ?_⟩
  let g' : Fin 3 → ℚ := fun j ↦ if j ∈ s then g j else 0
  have hsum : ∑ j : Fin 3, (g' j : ℝ) * v j = ∑ j ∈ s, g j • v j := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [g', hjs]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [g', hj, Rat.smul_def]
  simpa [g', hi] using congrFun (h g' (hsum.trans hg)) i

private lemma pos_of_linearIndependent_tri {x : Fin 3 → ℝ} (hx : x ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ x) (i : Fin 3) : 0 < x i := by
  refine lt_of_le_of_ne (hx.1 i) fun h0 ↦ ?_
  have hzero : ∑ j : Fin 3, ((Pi.single i (1 : ℚ) : Fin 3 → ℚ) j : ℝ) * x j = 0 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [← h0]
  have hs := congrFun (linearIndependent_fin3_iff.1 hli (Pi.single i 1) hzero) i; simp at hs

private lemma ne_zero_two_of_linearIndependent {x : Fin 3 → ℝ} (hli : LinearIndependent ℚ x) :
    x 0 ≠ x 2 := fun heq ↦ by
  have hzero : ∑ j : Fin 3, ((![(1 : ℚ), 0, -1] j : ℚ) : ℝ) * x j = 0 := by
    simp [Fin.sum_univ_three]; linarith
  have hc0 := congrFun (linearIndependent_fin3_iff.1 hli _ hzero) 0; norm_num at hc0

private lemma linearIndependent_scale {c : ℝ} (hc : c ≠ 0) {y : Fin 3 → ℝ}
    (hli : LinearIndependent ℚ y) : LinearIndependent ℚ (c • y) := by
  rw [linearIndependent_fin3_iff] at hli ⊢; intro g hg; apply hli g
  have hmul : c * (∑ j, (g j : ℝ) * y j) = 0 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_left_comm]).trans hg
  exact (mul_eq_zero.1 hmul).resolve_left hc

private lemma tripMap_eee_linearIndependent_aux {x : Fin 3 → ℝ} {d : ℝ} (hd : 0 < d)
    (v : Fin 3 → ℝ) (hv : ∀ j, 0 ≤ v j) (hsum : ∑ j, v j = d)
    (hform : tripMap 1 1 1 x = d⁻¹ • v) (hinv : LinearIndependent ℚ v) :
    tripMap 1 1 1 x ∈ projectiveTriangle ∧ LinearIndependent ℚ (tripMap 1 1 1 x) := by
  rw [hform]; refine ⟨⟨fun j ↦ mul_nonneg (inv_nonneg.2 hd.le) (hv j), ?_⟩,
    linearIndependent_scale (inv_ne_zero hd.ne') hinv⟩
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum]; exact inv_mul_cancel₀ hd.ne'

private lemma tripMap_eee_linearIndependent_step {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (hli : LinearIndependent ℚ x) :
    tripMap 1 1 1 x ∈ projectiveTriangle ∧ LinearIndependent ℚ (tripMap 1 1 1 x) := by
  have hx0 := pos_of_linearIndependent_tri hx hli 0
  have hx1 := pos_of_linearIndependent_tri hx hli 1
  have hx2 := pos_of_linearIndependent_tri hx hli 2
  by_cases h02 : x 0 ≤ x 2
  · refine tripMap_eee_linearIndependent_aux (by linarith : 0 < x 1 + x 2)
      ![x 1, x 2 - x 0, x 0]
      (fun j ↦ by rcases fin3_cases j with rfl | rfl | rfl <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by rw [tripMap_eee_of_mem0 ((mem_tripSubtriangle0_eee x).2 ⟨hx, h02⟩)]; ext j
          rcases fin3_cases j with rfl | rfl | rfl <;> simp [div_eq_inv_mul, mul_comm]) ?_
    refine linearIndependent_fin3_iff.2 fun g hg ↦ ?_
    have hg' : ∑ j : Fin 3, ((![g 2 - g 1, g 0, g 1] j : ℚ) : ℝ) * x j = 0 := by
      rw [Fin.sum_univ_three] at hg ⊢
      change (g 0 : ℝ) * x 1 + (g 1 : ℝ) * (x 2 - x 0) + (g 2 : ℝ) * x 0 = 0 at hg
      change ((g 2 - g 1 : ℚ) : ℝ) * x 0 + (g 0 : ℝ) * x 1 + (g 1 : ℝ) * x 2 = 0
      push_cast; linarith
    have hz := fun j ↦ congrFun (linearIndependent_fin3_iff.1 hli _ hg') j
    have h0 : g 2 - g 1 = 0 := hz 0; have h1 : g 0 = 0 := hz 1; have h2 : g 1 = 0 := hz 2
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
  · have hmem1 := (mem_tripSubtriangle1_eee x).2 ⟨hx, le_of_not_ge h02⟩
    have hn0 : x ∉ tripSubtriangle0 1 1 1 := fun h0 ↦ h02 ((mem_tripSubtriangle0_eee x).1 h0).2
    refine tripMap_eee_linearIndependent_aux (by linarith : 0 < x 0 + x 1)
      ![x 0 - x 2, x 1, x 2]
      (fun j ↦ by rcases fin3_cases j with rfl | rfl | rfl <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by rw [tripMap_eee_of_mem1 hmem1 hn0]; ext j
          rcases fin3_cases j with rfl | rfl | rfl <;> simp [div_eq_inv_mul, mul_comm]) ?_
    refine linearIndependent_fin3_iff.2 fun g hg ↦ ?_
    have hg' : ∑ j : Fin 3, ((![g 0, g 1, g 2 - g 0] j : ℚ) : ℝ) * x j = 0 := by
      rw [Fin.sum_univ_three] at hg ⊢
      change (g 0 : ℝ) * (x 0 - x 2) + (g 1 : ℝ) * x 1 + (g 2 : ℝ) * x 2 = 0 at hg
      change (g 0 : ℝ) * x 0 + (g 1 : ℝ) * x 1 + ((g 2 - g 0 : ℚ) : ℝ) * x 2 = 0
      push_cast; linarith
    have hz := fun j ↦ congrFun (linearIndependent_fin3_iff.1 hli _ hg') j
    have h0 : g 0 = 0 := hz 0; have h1 : g 1 = 0 := hz 1; have h2 : g 2 - g 0 = 0 := hz 2
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith

private lemma iterate_tripMap_eee_linearIndependent {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (hli : LinearIndependent ℚ x) (n : ℕ) :
    (tripMap 1 1 1)^[n] x ∈ projectiveTriangle ∧
      LinearIndependent ℚ ((tripMap 1 1 1)^[n] x) := by
  induction n with
  | zero => exact ⟨hx, hli⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact tripMap_eee_linearIndependent_step ih.1 ih.2

/-- A point `x ∈ △` with `ℚ`-linearly independent coordinates has a unique well-defined Farey
sequence `fareySeq 1 1 1 x` under `T(e, e, e)`. -/
theorem isFareySeq_fareySeq_eee_of_linearIndependent {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (hli : LinearIndependent ℚ x) :
    IsFareySeq 1 1 1 x (fareySeq 1 1 1 x) := by
  intro n i; obtain ⟨htri, hlin⟩ := iterate_tripMap_eee_linearIndependent hx hli n
  have hne := ne_zero_two_of_linearIndependent hlin
  have h01 : (tripMap 1 1 1)^[n] x ∈ tripCone1 1 1 1 ↔
      (tripMap 1 1 1)^[n] x ∉ tripCone0 1 1 1 :=
    ⟨fun h1 h0 ↦ hne (le_antisymm ((mem_tripSubtriangle0_eee _).1 ⟨h0, htri⟩).2
        ((mem_tripSubtriangle1_eee _).1 ⟨h1, htri⟩).2),
     fun hn0 ↦ ((mem_tripSubtriangle1_eee _).2 ⟨htri, le_of_not_ge fun hle ↦
        hn0 ((mem_tripSubtriangle0_eee _).2 ⟨htri, hle⟩).1⟩).1⟩
  rw [fareySeq_apply]; fin_cases i
  · rw [show (tripMap 1 1 1)^[n] x ∈ tripCylinderCone 1 1 1 [⟨0, by decide⟩] ↔
        (tripMap 1 1 1)^[n] x ∈ tripCone0 1 1 1 by
      simp [tripCylinderCone_def, tripCylinderMatrix_def, tripCone0_def]]
    split_ifs with hy0
    · exact iff_of_true hy0 rfl
    · exact iff_of_false hy0 (by decide)
  · rw [show (tripMap 1 1 1)^[n] x ∈ tripCylinderCone 1 1 1 [⟨1, by decide⟩] ↔
        (tripMap 1 1 1)^[n] x ∈ tripCone1 1 1 1 by
      simp [tripCylinderCone_def, tripCylinderMatrix_def, tripCone1_def]]
    split_ifs with hy0
    · exact iff_of_false (fun h1 ↦ h01.1 h1 hy0) (by decide)
    · exact iff_of_true (h01.2 hy0) rfl

private lemma iterate_tripMap_eee_all_ones {y : Fin 3 → ℝ} (hy : y ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ y)
    (h1 : ∀ k : ℕ, (tripMap 1 1 1)^[k] y ∉ tripCone0 1 1 1) (k : ℕ) :
    ∃ c > (0 : ℝ), (tripMap 1 1 1)^[k] y = c • ![y 0 - (k : ℝ) * y 2, y 1, y 2] := by
  induction k with
  | zero => exact ⟨1, one_pos, by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc, heq⟩
    obtain ⟨htri_k, hli_k⟩ := iterate_tripMap_eee_linearIndependent hy hli k
    have hn0 : (tripMap 1 1 1)^[k] y ∉ tripSubtriangle0 1 1 1 :=
      fun h ↦ h1 k ((mem_tripSubtriangle0_iff 1 1 1 _).1 h).1
    have hlt02 : ((tripMap 1 1 1)^[k] y) 2 < ((tripMap 1 1 1)^[k] y) 0 := by
      by_contra! hle; exact hn0 ((mem_tripSubtriangle0_eee _).2 ⟨htri_k, hle⟩)
    rw [Function.iterate_succ_apply',
      tripMap_eee_of_mem1 ((mem_tripSubtriangle1_eee _).2 ⟨htri_k, hlt02.le⟩) hn0]
    have hsum_pos : 0 < ((tripMap 1 1 1)^[k] y) 0 + ((tripMap 1 1 1)^[k] y) 1 := by
      linarith [htri_k.1 0, pos_of_linearIndependent_tri htri_k hli_k 1]
    have h0' : ((tripMap 1 1 1)^[k] y) 0 = c * (y 0 - (k : ℝ) * y 2) := by rw [heq]; simp
    have h1' : ((tripMap 1 1 1)^[k] y) 1 = c * y 1 := by rw [heq]; simp
    have h2' : ((tripMap 1 1 1)^[k] y) 2 = c * y 2 := by rw [heq]; simp
    have hden_pos : 0 < (y 0 - (k : ℝ) * y 2) + y 1 := by
      rw [h0', h1', ← mul_add] at hsum_pos; exact (mul_pos_iff_of_pos_left hc).1 hsum_pos
    refine ⟨((y 0 - (k : ℝ) * y 2) + y 1)⁻¹, inv_pos.2 hden_pos, ?_⟩
    rw [h0', h1', h2']; ext j; rcases fin3_cases j with rfl | rfl | rfl <;>
      dsimp <;> push_cast <;> field_simp [hc.ne', hden_pos.ne']; ring

/-- Lemma (Section 6.1, L795–802): For any point `x ∈ △` with `ℚ`-linearly independent
coordinates, `fareySeq 1 1 1 x` has infinitely many `0`s. -/
theorem hasInfinitelyManyZeros_fareySeq_eee_of_linearIndependent {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (hli : LinearIndependent ℚ x) :
    HasInfinitelyManyZeros (fareySeq 1 1 1 x) := by
  intro N; by_contra! hno
  have h1 : ∀ k : ℕ, (tripMap 1 1 1)^[k] ((tripMap 1 1 1)^[N] x) ∉ tripCone0 1 1 1 :=
    fun k hk ↦ by
      rw [← Function.iterate_add_apply] at hk
      exact hno (k + N) (Nat.le_add_left N k) (by simp only [fareySeq_apply, hk, ↓reduceIte])
  obtain ⟨hy, hliy⟩ := iterate_tripMap_eee_linearIndependent hx hli N
  set y := (tripMap 1 1 1)^[N] x; have hy2 : 0 < y 2 := pos_of_linearIndependent_tri hy hliy 2
  obtain ⟨k, _⟩ := exists_nat_gt (y 0 / y 2)
  obtain ⟨c, hc, heq⟩ := iterate_tripMap_eee_all_ones hy hliy h1 k
  have hnonneg : 0 ≤ ((tripMap 1 1 1)^[k] y) 0 :=
    (iterate_tripMap_eee_linearIndependent hy hliy k).1.1 0
  rw [heq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hnonneg
  have hdiv : (k : ℝ) ≤ y 0 / y 2 :=
    (le_div_iff₀ hy2).2 (by linarith [(mul_nonneg_iff_of_pos_left hc).1 hnonneg])
  linarith

/-- Any Farey sequence of a `ℚ`-linearly independent point in `△` under `T(e, e, e)` has
infinitely many `0`s. -/
theorem hasInfinitelyManyZeros_of_isFareySeq_eee {x : Fin 3 → ℝ} {seq : ℕ → Fin 2}
    (hx : x ∈ projectiveTriangle) (hli : LinearIndependent ℚ x) (hseq : IsFareySeq 1 1 1 x seq) :
    HasInfinitelyManyZeros seq := by
  rw [hseq.unique (isFareySeq_fareySeq_eee_of_linearIndependent hx hli)]
  exact hasInfinitelyManyZeros_fareySeq_eee_of_linearIndependent hx hli

private lemma infinite_zeros {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    {r : ℕ | i r = 0}.Infinite :=
  Set.infinite_iff_exists_gt.2 fun N ↦ by obtain ⟨n, hn, hz⟩ := hi (N + 1); exact ⟨n, hz, by omega⟩

private lemma nth_zero_strictMono {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    StrictMono (Nat.nth (fun r ↦ i r = 0)) := Nat.nth_strictMono (infinite_zeros hi)

private lemma nth_zero_spec {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) (m : ℕ) :
    i (Nat.nth (fun r ↦ i r = 0) m) = 0 := Nat.nth_mem_of_infinite (infinite_zeros hi) m

private lemma iterSubst_comm_succ {A : Type*} (σ : Substitution A) (k : ℕ) :
    compSubst (iterSubst σ k) σ = iterSubst σ (k + 1) := by
  induction k with
  | zero =>
    funext x; rw [compSubst_apply, iterSubst_zero, substWord_id, iterSubst_succ, iterSubst_zero,
      compSubst_apply]; exact (substWord_singleton σ x).symm
  | succ _ ih =>
    funext x; rw [compSubst_apply, iterSubst_succ, substWord_compSubst]
    have h := congrFun ih x; rw [compSubst_apply] at h; rw [h, ← compSubst_apply, ← iterSubst_succ]

private lemma codingSubst_ones_eq_iterSubst {i : ℕ → Fin 2} {a k : ℕ}
    (h1 : ∀ t < k, i (a + t) = 1) :
    codingSubst (fun r ↦ tripSubst 1 1 1 (i (a + r))) k = iterSubst (tripSubst1 1 1 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codingSubst_succ, ih fun t ht ↦ h1 t (Nat.lt_succ_of_lt ht), h1 k (Nat.lt_succ_self k),
      tripSubst_one, iterSubst_comm_succ]

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h); omega)

/-- Prefix `codingSubst` at the `(m+1)`-st zero of `i` equals the `(m+1)`-st Gauss `codingSubst`. -/
theorem codingSubst_tripEEE_nthZero {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) (m : ℕ) :
    codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) (Nat.nth (fun r ↦ i r = 0) m + 1) =
      codingSubst (fun r ↦ gaussSubstEEE (gaussSeq i r)) (m + 1) := by
  have hmono := nth_zero_strictMono hi; have hz := nth_zero_spec hi
  induction m with
  | zero =>
    have hones := codingSubst_ones_eq_iterSubst (i := i) (a := 0)
      (k := Nat.nth (fun r ↦ i r = 0) 0) fun t ht ↦ by
      by_contra ht0; rw [Nat.zero_add] at ht0
      have h0 : i t = 0 := (Fin.exists_fin_two.1 ⟨i t, rfl⟩).elim id (absurd · ht0)
      obtain ⟨k, _⟩ := Nat.subset_range_nth (p := fun r ↦ i r = 0) h0
      have := hmono.monotone (Nat.zero_le k); omega
    simp only [Nat.zero_add] at hones
    rw [codingSubst_succ, hones, hz 0, tripSubst_zero, ← tripGaussSubst_def,
      ← gaussSubstEEE_eq_tripGaussSubst, show (0 : ℕ) + 1 = 1 by rfl, codingSubst_one,
      gaussSeq_zero]
  | succ m ih =>
    have hlt := hmono (Nat.lt_succ_self m); simp only [Nat.succ_eq_add_one] at hlt ⊢
    have hdecomp : Nat.nth (fun r ↦ i r = 0) (m + 1) + 1 =
        (Nat.nth (fun r ↦ i r = 0) m + 1) + (gaussSeq i (m + 1) + 1) := by rw [gaussSeq_succ]; omega
    have hmid : ∀ t < gaussSeq i (m + 1), i (Nat.nth (fun r ↦ i r = 0) m + 1 + t) = 1 :=
      fun t ht ↦ by
        rw [gaussSeq_succ] at ht; by_cases ht0 : i (Nat.nth (fun r ↦ i r = 0) m + 1 + t) = 0
        · obtain ⟨k, _⟩ := Nat.subset_range_nth (p := fun r ↦ i r = 0) ht0
          have hm_lt : m < k := by by_contra! hle; have := hmono.monotone hle; omega
          have := hmono.monotone (show m + 1 ≤ k by omega); omega
        · exact fin2_eq_one_of_ne_zero ht0
    have htail : codingSubst (fun r ↦ tripSubst 1 1 1
        (i (Nat.nth (fun r ↦ i r = 0) m + 1 + r))) (gaussSeq i (m + 1) + 1) =
        gaussSubstEEE (gaussSeq i (m + 1)) := by
      rw [codingSubst_succ, codingSubst_ones_eq_iterSubst hmid,
        show Nat.nth (fun r ↦ i r = 0) m + 1 + gaussSeq i (m + 1) =
          Nat.nth (fun r ↦ i r = 0) (m + 1) by rw [gaussSeq_succ]; omega,
        hz (m + 1), tripSubst_zero, ← tripGaussSubst_def, ← gaussSubstEEE_eq_tripGaussSubst]
    rw [hdecomp, codingSubst_shift, ih, htail, codingSubst_succ]
    funext x; simp [compSubst_apply]

private lemma letter_mem_codingSubst_tripEEE (i : ℕ → Fin 2) (a r : ℕ) (c : Fin 3) :
    ∃ d : Fin 3, c ∈ codingSubst (fun t ↦ tripSubst 1 1 1 (i (a + t))) r d := by
  induction r generalizing c with
  | zero => exact ⟨c, by simp [List.singleton]⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih c
    have hd : ∃ d : Fin 3, e ∈ tripSubst 1 1 1 (i (a + r)) d := by
      rcases Fin.exists_fin_two.1 ⟨i (a + r), rfl⟩ with h | h <;> rw [h]
      · rcases fin3_cases e with rfl | rfl | rfl <;>
          [exact ⟨2, by simp [tripSubst0_apply, tripSubst0EEE_apply]⟩;
           exact ⟨0, by simp [tripSubst0_apply, tripSubst0EEE_apply]⟩;
           exact ⟨1, by simp [tripSubst0_apply, tripSubst0EEE_apply]⟩]
      · rcases fin3_cases e with rfl | rfl | rfl <;>
          [exact ⟨0, by simp [tripSubst1_apply, tripSubst1EEE_apply]⟩;
           exact ⟨1, by simp [tripSubst1_apply, tripSubst1EEE_apply]⟩;
           exact ⟨2, by simp [tripSubst1_apply, tripSubst1EEE_apply]⟩]
    obtain ⟨d, hd⟩ := hd; refine ⟨d, ?_⟩
    rw [codingSubst_succ, compSubst_apply, substWord_apply, List.mem_flatMap]; exact ⟨e, hd, he⟩

/-- For any Farey coding `i : ℕ → Fin 2` with infinitely many `0`s, the TRIP `(e, e, e)` coding
language equals the Gauss language `gaussLang (gaussSeq i)`. -/
theorem codingLanguage_tripEEE_eq_gaussLang {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    codingLanguage (fun n ↦ tripSubst 1 1 1 (i n)) = gaussLang (gaussSeq i) := by
  ext w; simp only [mem_codingLanguage_iff, mem_gaussLang_iff]
  constructor
  · rintro ⟨n, c, hwc⟩
    have hnm : n ≤ Nat.nth (fun r ↦ i r = 0) n + 1 :=
      Nat.le_succ_of_le ((nth_zero_strictMono hi).id_le n)
    obtain ⟨d, hd⟩ := letter_mem_codingSubst_tripEEE i n (Nat.nth (fun r ↦ i r = 0) n + 1 - n) c
    have hsplit : codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) (Nat.nth (fun r ↦ i r = 0) n + 1) d =
        substWord (codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) n)
          (codingSubst (fun r ↦ tripSubst 1 1 1 (i (n + r)))
            (Nat.nth (fun r ↦ i r = 0) n + 1 - n) d) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hnm, codingSubst_shift, compSubst_apply]
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hd
    refine ⟨n + 1, d, hwc.trans ?_⟩
    rw [← codingSubst_tripEEE_nthZero hi n, hsplit, hpq, substWord_append, substWord_cons]
    exact ⟨substWord (codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) n) p,
      substWord (codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) n) q, by simp [List.append_assoc]⟩
  · rintro ⟨m, c, hwc⟩; cases m with
    | zero => exact ⟨0, c, hwc⟩
    | succ m => exact ⟨Nat.nth (fun r ↦ i r = 0) m + 1, c, by
        rwa [codingSubst_tripEEE_nthZero hi m]⟩

/-- Explicit abelianization matrix of `gaussSubstEEE k`. -/
theorem abelianizationSubst_gaussSubstEEE (k : ℕ) :
    abelianizationSubst (gaussSubstEEE k) = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 1 => (k : ℝ) | 0, 2 => (k + 1 : ℝ)
      | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abelianizationSubst_apply, List.count_append, List.count_replicate]

private lemma gauss_four_mat_ge_one (k₀ k₁ k₂ k₃ : ℕ) (i j : Fin 3) :
    (1 : ℝ) ≤ (abelianizationSubst (gaussSubstEEE k₀) * abelianizationSubst (gaussSubstEEE k₁) *
       abelianizationSubst (gaussSubstEEE k₂) * abelianizationSubst (gaussSubstEEE k₃)) i j := by
  rw [abelianizationSubst_gaussSubstEEE, abelianizationSubst_gaussSubstEEE,
    abelianizationSubst_gaussSubstEEE, abelianizationSubst_gaussSubstEEE]
  have hk₀ : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀; have hk₁ : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
  have hk₂ : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂; have hk₃ : (0 : ℝ) ≤ k₃ := Nat.cast_nonneg k₃
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

private lemma prod_range_four {α : Type*} [Monoid α] (f : ℕ → α) :
    ((List.range 4).map f).prod = f 0 * f 1 * f 2 * f 3 := by simp [List.range_succ, mul_assoc]

/-- Proposition (Section 6.1, L813–855): Any `(e, e, e)` Gauss coding sequence is primitive.
Note: `M_{k₀} M_{k₁} M_{k₂}` has `(1, 0)`-entry `k₁` (zero when `k₁ = 0`); taking `4` steps
`M_{k₀} M_{k₁} M_{k₂} M_{k₃}` guarantees all entries are `≥ 1` for every `seq`. -/
theorem isPrimitiveCodingSeq_gaussSubstEEE (seq : ℕ → ℕ) :
    IsPrimitiveCodingSeq (fun m ↦ gaussSubstEEE (seq m)) := fun m ↦ ⟨m + 4, by omega, fun i j ↦ by
  rw [show m + 4 - m = 4 by omega, prod_range_four]
  exact lt_of_lt_of_le zero_lt_one (gauss_four_mat_ge_one _ _ _ _ i j)⟩

/-- Any `(e, e, e)` Farey coding sequence with infinitely many `0`s is primitive. -/
theorem isPrimitiveCodingSeq_tripEEE {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    IsPrimitiveCodingSeq (fun m ↦ tripSubst 1 1 1 (i m)) := by
  intro m; let i' : ℕ → Fin 2 := fun r ↦ i (m + r)
  have hi' : HasInfinitelyManyZeros i' := fun N ↦ by
    obtain ⟨n, hn, hz⟩ := hi (m + N)
    exact ⟨n - m, by omega, by simpa [i', show m + (n - m) = n by omega] using hz⟩
  let k := Nat.nth (fun r ↦ i' r = 0) 3 + 1; refine ⟨m + k, by omega, fun r s ↦ ?_⟩
  have hmat := congrArg abelianizationSubst (codingSubst_tripEEE_nthZero hi' 3)
  rw [abel_codingSubst, abel_codingSubst, show (3 : ℕ) + 1 = 4 by rfl, prod_range_four] at hmat
  rw [show m + k - m = k by omega]
  change 0 < ((List.range k).map (fun t ↦ abelianizationSubst (tripSubst 1 1 1 (i' t)))).prod r s
  rw [hmat]; exact lt_of_lt_of_le zero_lt_one (gauss_four_mat_ge_one _ _ _ _ r s)

private lemma nonErasing_codingSubst {A : Type*} {σ : ℕ → Substitution A}
    (hσ : ∀ m, NonErasing (σ m)) (n : ℕ) : NonErasing (codingSubst σ n) := by
  induction n with
  | zero => intro a; exact List.cons_ne_nil a []
  | succ n ih =>
    intro a; rw [codingSubst_succ, compSubst_apply, substWord_apply]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hσ n a)
    exact fun hnil ↦ ih b (List.flatMap_eq_nil_iff.1 hnil b hb)

private lemma substWord_ne_nil_of_ne_nil {A : Type*} {σ : Substitution A} (hσ : NonErasing σ)
    {w : List A} (hw : w ≠ []) : substWord σ w ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  exact fun hnil ↦ hσ a (List.flatMap_eq_nil_iff.1 hnil a ha)

private lemma length_le_substWord {A : Type*} {σ : Substitution A} (hσ : NonErasing σ)
    (w : List A) : w.length ≤ (substWord σ w).length := by
  induction w with
  | nil => simp
  | cons a _ ih => have := hσ.length_pos a; simp only [List.length_cons, substWord_cons,
      List.length_append]; omega

private lemma desubst_codingSubst' {u : InfWord3} {σ : ℕ → Substitution (Fin 3)}
    (hu : HasCodingSeq u σ) : ∃ w : ℕ → InfWord3,
      (∀ m, w m = substInfWord (σ m) (w (m + 1))) ∧
      (∀ m, u = substInfWord (codingSubst σ m) (w m)) := by
  rcases hu with ⟨hnoner, w, hw0, hwm⟩; refine ⟨w, hwm, fun m ↦ ?_⟩
  induction m with
  | zero =>
    ext n; rw [codingSubst_zero, substInfWord_apply, hw0, substWord_id]
    have hlen : n < (List.infSlice u 0 (n + 1)).length := by rw [List.length_infSlice]; omega
    rw [dite_eq_left_of_eq_true (eq_true hlen), List.getElem_infSlice, Nat.zero_add]
  | succ m ih =>
    rw [codingSubst_succ, substInfWord_comp (nonErasing_codingSubst hnoner m) (hnoner m),
      ← hwm m, ← ih]

private lemma length_codingSubst_gauss_four_pow (seq : ℕ → ℕ) (k : ℕ) (i j : Fin 3) :
    (3 : ℝ) ^ k ≤
      abelianizationSubst (codingSubst (fun r ↦ gaussSubstEEE (seq r)) (4 * (k + 1))) i j := by
  induction k generalizing seq i j with
  | zero =>
    rw [pow_zero, Nat.mul_one, abel_codingSubst, prod_range_four]
    exact gauss_four_mat_ge_one _ _ _ _ i j
  | succ k ih =>
    rw [show 4 * (k + 1 + 1) = 4 + 4 * (k + 1) by omega, codingSubst_shift, abel_compSubst,
      Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    have h1 := ih (fun r ↦ seq (4 + r))
    have ha : ∀ l, (1 : ℝ) * (3 : ℝ) ^ k ≤
        abelianizationSubst (codingSubst (fun r ↦ gaussSubstEEE (seq r)) 4) i l *
        abelianizationSubst (codingSubst (fun r ↦ gaussSubstEEE (seq (4 + r)))
          (4 * (k + 1))) l j := fun l ↦ by
      have h0 : (1 : ℝ) ≤ abelianizationSubst
          (codingSubst (fun r ↦ gaussSubstEEE (seq r)) 4) i l := by
        rw [abel_codingSubst, prod_range_four]; exact gauss_four_mat_ge_one _ _ _ _ i l
      exact mul_le_mul h0 (h1 l j) (by positivity) (by linarith)
    linarith [ha 0, ha 1, ha 2]

private lemma sum_count_eq_length {A : Type*} [Fintype A] [DecidableEq A] (w : List A) :
    ∑ i : A, w.count i = w.length := by
  induction w with | nil => simp | cons a w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- Any infinite word with an `(e, e, e)` Farey coding sequence containing infinitely many `0`s
is automatically singly generated. -/
theorem isSinglyGenerated_of_hasCodingSeq_tripEEE {u : InfWord3} {i : ℕ → Fin 2}
    (hu : HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m))) (hi : HasInfinitelyManyZeros i) :
    IsSinglyGenerated (fun m ↦ tripSubst 1 1 1 (i m)) u := by
  obtain ⟨w, _, hwu⟩ := desubst_codingSubst' hu; intro N
  let m := Nat.nth (fun r ↦ i r = 0) (4 * (N + 1) - 1) + 1; refine ⟨w m 0, m, ?_⟩
  have hpref := infSlice_substInfWord_prefix (nonErasing_codingSubst hu.1 m) (w m) 1
  rw [← hwu m, List.infSlice_one, substWord_singleton] at hpref
  have h3pow : ∀ k : ℕ, k ≤ 3 ^ (k + 1) := fun k ↦ by
    induction k with | zero => decide | succ k _ =>
      have := Nat.one_le_pow (k + 1) 3 (by decide); rw [pow_succ]; omega
  have hlen_ge : N ≤ (codingSubst (fun m ↦ tripSubst 1 1 1 (i m)) m (w m 0)).length := by
    have hsub := congrFun (codingSubst_tripEEE_nthZero hi (4 * (N + 1) - 1)) (w m 0)
    change codingSubst (fun r ↦ tripSubst 1 1 1 (i r)) m (w m 0) =
      codingSubst (fun r ↦ gaussSubstEEE (gaussSeq i r)) (4 * (N + 1)) (w m 0) at hsub
    have hsum : ∑ a : Fin 3, abelianizationSubst
        (codingSubst (fun r ↦ gaussSubstEEE (gaussSeq i r)) (4 * (N + 1))) a (w m 0) =
        ((codingSubst (fun r ↦ gaussSubstEEE (gaussSeq i r))
          (4 * (N + 1)) (w m 0)).length : ℝ) := by
      simp only [abelianizationSubst_apply, ← Nat.cast_sum, sum_count_eq_length]
    have hpow := length_codingSubst_gauss_four_pow (gaussSeq i) N
    have h3 : (N : ℝ) ≤ 3 * (3 : ℝ) ^ N := by
      exact_mod_cast (h3pow N).trans_eq (by rw [pow_succ, mul_comm])
    exact_mod_cast (by rw [hsub, ← hsum, Fin.sum_univ_three]
                       linarith [hpow 0 (w m 0), hpow 1 (w m 0), hpow 2 (w m 0), h3] :
      (N : ℝ) ≤ ((codingSubst (fun m ↦ tripSubst 1 1 1 (i m)) m (w m 0)).length : ℝ))
  have hslice := congrArg (List.take N) hpref
  rw [List.infSlice_take, Nat.min_eq_left hlen_ge] at hslice
  rw [hslice]; exact List.take_prefix N _

private lemma infSlice_substInfWord_split {τ : Substitution (Fin 3)} (hτ : NonErasing τ)
    (v : InfWord3) (n : ℕ) :
    ∃ t, (substWord τ (List.infSlice v 0 t)).length ≤ n ∧
      List.infSlice (substInfWord τ v) 0 n = substWord τ (List.infSlice v 0 t) ++
        (τ (v t)).take (n - (substWord τ (List.infSlice v 0 t)).length) ∧
      n - (substWord τ (List.infSlice v 0 t)).length < (τ (v t)).length := by
  let K : ℕ → ℕ := fun k ↦ (substWord τ (List.infSlice v 0 k)).length
  have hex : ∃ m, n < K m := ⟨n + 1, by
    have h := length_le_substWord hτ (List.infSlice v 0 (n + 1))
    rw [List.length_infSlice] at h; dsimp only [K]; omega⟩
  let t₁ := Nat.find hex
  have ht₁_pos : 0 < t₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    have hsp := Nat.find_spec hex; change n < K t₁ at hsp; rw [h0] at hsp; simp [K] at hsp
  let t := t₁ - 1
  have ht_le : K t ≤ n := not_lt.1 (Nat.find_min hex (Nat.sub_lt ht₁_pos one_pos))
  have ht_lt : n < K (t + 1) := by rw [show t + 1 = t₁ by omega]; exact Nat.find_spec hex
  have hKsucc : K (t + 1) = K t + (τ (v t)).length := by
    simp only [K, List.infSlice_succ, Nat.zero_add, substWord_append, substWord_singleton,
      List.length_append]
  have hpref := infSlice_substInfWord_prefix hτ v (t + 1)
  rw [List.infSlice_succ, Nat.zero_add, substWord_append, substWord_singleton] at hpref
  have htake := congrArg (List.take n) hpref
  rw [List.infSlice_take, show (substWord τ (List.infSlice v 0 t) ++ τ (v t)).length = K (t + 1)
      by rw [List.length_append, ← hKsucc],
    Nat.min_eq_left ht_lt.le, List.take_append, List.take_of_length_le ht_le] at htake
  dsimp only [K] at ht_le ht_lt hKsucc; exact ⟨t, ht_le, htake, by omega⟩

private lemma tripSubst1_eee_eq : tripSubst1 1 1 1 = tripSubst1EEE := by
  funext x; fin_cases x <;> rfl

private lemma substInfWord_iter_tail {w : ℕ → InfWord3} {N : ℕ}
    (hw : ∀ r, w (N + r) = substInfWord tripSubst1EEE (w (N + r + 1))) (k : ℕ) :
    w N = substInfWord (iterSubst tripSubst1EEE k) (w (N + k)) := by
  induction k with
  | zero =>
    ext n; rw [iterSubst_zero, substInfWord_apply, substWord_id, Nat.add_zero]
    have hlen : n < (List.infSlice (w N) 0 (n + 1)).length := by rw [List.length_infSlice]; omega
    rw [dite_eq_left_of_eq_true (eq_true hlen), List.getElem_infSlice, Nat.zero_add]
  | succ k ih =>
    have hne_it : NonErasing (iterSubst tripSubst1EEE k) := fun a ↦ by
      rw [← tripSubst1_eee_eq]; fin_cases a <;> simp [iterSubst_tripSubst1EEE]
    have hne_1 : NonErasing tripSubst1EEE := fun a ↦ by fin_cases a <;> simp [tripSubst1EEE_apply]
    rw [← iterSubst_comm_succ, substInfWord_comp hne_it hne_1, ← Nat.add_assoc, ← hw k, ih]

private lemma ortho_fin3_int (c₀ c₁ : Fin 3 → ℤ) (hc₀ : c₀ ≠ 0) :
    ∃ q : Fin 3 → ℤ, q ≠ 0 ∧ (∑ i, q i * c₀ i = 0) ∧ (∑ i, q i * c₁ i = 0) := by
  let cr : Fin 3 → ℤ :=
    ![c₀ 1 * c₁ 2 - c₀ 2 * c₁ 1, c₀ 2 * c₁ 0 - c₀ 0 * c₁ 2, c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0]
  by_cases hcr : cr ≠ 0
  · refine ⟨cr, hcr, ?_, ?_⟩ <;> (rw [Fin.sum_univ_three]; dsimp [cr]; ring)
  · rw [not_not] at hcr
    have h0 := congrFun hcr 0; have h1 := congrFun hcr 1; have h2 := congrFun hcr 2
    dsimp [cr] at h0 h1 h2
    by_cases hz0 : c₀ 0 ≠ 0
    · refine ⟨![-c₀ 1, c₀ 0, 0], fun h ↦ hz0 (by simpa using congrFun h 1),
        by rw [Fin.sum_univ_three]; dsimp; ring, ?_⟩
      rw [Fin.sum_univ_three]; dsimp; linarith
    · by_cases hz1 : c₀ 1 ≠ 0
      · refine ⟨![0, -c₀ 2, c₀ 1], fun h ↦ hz1 (by simpa using congrFun h 2),
          by rw [Fin.sum_univ_three]; dsimp; ring, ?_⟩
        rw [Fin.sum_univ_three]; dsimp; linarith
      · rw [not_not] at hz0 hz1
        have hz2 : c₀ 2 ≠ 0 := fun h ↦ hc₀ (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hz0, zero_mul, sub_zero] at h1
        exact ⟨![1, 0, 0], fun h ↦ by simpa using congrFun h 0, by simp [Fin.sum_univ_three, hz0],
          by simp [Fin.sum_univ_three, (mul_eq_zero.1 h1).resolve_left hz2]⟩

private lemma iterSubst_tripSubst1_take_count2 (k r : ℕ) (c : Fin 3)
    (hr : r < (iterSubst (tripSubst1 1 1 1) k c).length) :
    ((iterSubst (tripSubst1 1 1 1) k c).take r).count 2 = 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rw [iterSubst_tripSubst1EEE] at hr ⊢
  · rw [show r = 0 by simp at hr; omega]; rfl
  · rw [show r = 0 by simp at hr; omega]; rfl
  · rw [List.take_append_of_le_length (by simp at hr ⊢; omega)]; simp [List.count_replicate]

private lemma iterSubst_tripSubst1_count2_len (k : ℕ) (s : Word3) :
    (substWord (iterSubst (tripSubst1 1 1 1) k) s).count 2 = s.count 2 ∧
      (k + 1) * s.count 2 ≤ (substWord (iterSubst (tripSubst1 1 1 1) k) s).length := by
  have hlen : ∀ c : Fin 3, (iterSubst (tripSubst1 1 1 1) k c).length =
      if c = 2 then k + 1 else 1 := fun c ↦ by
    rcases fin3_cases c with rfl | rfl | rfl <;> simp [iterSubst_tripSubst1EEE]
  have hcnt : ∀ c : Fin 3, (iterSubst (tripSubst1 1 1 1) k c).count 2 =
      if c = 2 then 1 else 0 := fun c ↦ by
    rcases fin3_cases c with rfl | rfl | rfl <;>
      simp [iterSubst_tripSubst1EEE, List.count_replicate]
  induction s with
  | nil => simp
  | cons a l ih =>
    rw [substWord_cons, List.count_append, List.length_append, List.count_cons, hlen a, hcnt a]
    rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [beq_iff_eq, mul_add, mul_one, ↓reduceIte, Fin.reduceEq] <;> omega

/-- If an infinite word `u` has an `(e, e, e)` Farey coding sequence `i` and a `ℚ`-linearly
independent frequency vector `f`, then `i` must have infinitely many `0`s. -/
theorem hasInfinitelyManyZeros_of_hasFreqVector {u : InfWord3} {i : ℕ → Fin 2} {f : Fin 3 → ℝ}
    (hu : HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m)))
    (hf : HasFreqVector u f) (hli : LinearIndependent ℚ f) : HasInfinitelyManyZeros i := by
  by_contra hno; rw [hasInfinitelyManyZeros_iff] at hno; push Not at hno
  obtain ⟨N, hN⟩ := hno; obtain ⟨w, hwm, hwu⟩ := desubst_codingSubst' hu
  have hwN := substInfWord_iter_tail (w := w) (N := N) fun r ↦ by
    have hr := hwm (N + r)
    rwa [fin2_eq_one_of_ne_zero (hN (N + r) (Nat.le_add_right N r)), tripSubst_one,
      tripSubst1_eee_eq] at hr
  let sub := codingSubst (fun m ↦ tripSubst 1 1 1 (i m)) N
  have hsub_ne : NonErasing sub := nonErasing_codingSubst hu.1 N
  let c₀ : Fin 3 → ℤ := fun j ↦ ((sub 0).count j : ℤ)
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hsub_ne 0 (List.length_eq_zero_iff.1 <| by
    exact_mod_cast (by rw [← sum_count_eq_length (sub 0), Nat.cast_sum]; simp [c₀, h] :
      ((sub 0).length : ℤ) = 0))
  obtain ⟨q, hq_ne, hqc0, hqc1⟩ := ortho_fin3_int c₀ (fun j ↦ ((sub 1).count j : ℤ)) hc₀_ne
  let Mmax : ℕ := max (sub 0).length (max (sub 1).length (sub 2).length)
  have hMmax : ∀ c : Fin 3, (sub c).length ≤ Mmax := fun c ↦ by
    fin_cases c <;> simp [Mmax, le_max_iff]
  let C : ℝ := |∑ j : Fin 3, (q j : ℝ) * ((sub 2).count j : ℝ)|
  let D : ℝ := (∑ j : Fin 3, |(q j : ℝ)|) * (Mmax : ℝ)
  let φ : ℕ → ℝ := fun n ↦ ∑ j : Fin 3, (q j : ℝ) * (((List.infSlice u 0 n).count j : ℝ) / n)
  have hbound : ∀ k n : ℕ, 1 ≤ n → |φ n| ≤ C / ((k : ℝ) + 1) + D / (n : ℝ) := by
    intro k n hn; obtain ⟨L, _, hdec, _⟩ := infSlice_substInfWord_split hsub_ne (w N) n
    let rem := (sub (w N L)).take (n - (substWord sub (List.infSlice (w N) 0 L)).length)
    have hrem_len : rem.length ≤ Mmax :=
      (List.length_take.symm ▸ min_le_right _ _).trans (hMmax _)
    have hL_le_n : L ≤ n := by
      have hl := length_le_substWord hsub_ne (List.infSlice (w N) 0 L)
      rw [List.length_infSlice] at hl; omega
    have hcnt2_bound : (k + 1) * (List.infSlice (w N) 0 L).count 2 ≤ L := by
      let B := iterSubst (tripSubst1 1 1 1) k
      have hB_ne : NonErasing B := fun a ↦ by fin_cases a <;> simp [B, iterSubst_tripSubst1EEE]
      obtain ⟨t, _, hdecB, hremB⟩ := infSlice_substInfWord_split hB_ne (w (N + k)) L
      have hwk := hwN k; rw [← tripSubst1_eee_eq] at hwk; rw [← hwk] at hdecB
      have ⟨hc2, hlen2⟩ := iterSubst_tripSubst1_count2_len k (List.infSlice (w (N + k)) 0 t)
      have hlen_B : (substWord B (List.infSlice (w (N + k)) 0 t)).length ≤ L := by
        have hl := congrArg List.length hdecB; rw [List.length_infSlice, List.length_append] at hl
        omega
      have htake := iterSubst_tripSubst1_take_count2 k
        (L - (substWord B (List.infSlice (w (N + k)) 0 t)).length) (w (N + k) t) hremB
      rw [show (List.infSlice (w N) 0 L).count 2 = (List.infSlice (w (N + k)) 0 t).count 2 from by
        rw [hdecB, List.count_append, htake, Nat.add_zero]; exact hc2]
      exact hlen2.trans hlen_B
    have hsplit_sum : ∑ j : Fin 3, (q j : ℝ) * ((List.infSlice u 0 n).count j : ℝ) =
        ((List.infSlice (w N) 0 L).count 2 : ℝ) *
          (∑ j : Fin 3, (q j : ℝ) * ((sub 2).count j : ℝ)) +
          ∑ j : Fin 3, (q j : ℝ) * (rem.count j : ℝ) := by
      have h_sub : ∀ j : Fin 3, ((substWord sub (List.infSlice (w N) 0 L)).count j : ℝ) =
          ∑ c : Fin 3, ((sub c).count j : ℝ) * ((List.infSlice (w N) 0 L).count c : ℝ) :=
        fun j ↦ by simpa [abelianizationVec_apply, abelianizationSubst_apply, Matrix.mulVec_apply,
          dotProduct] using congrFun (abel_substWord sub (List.infSlice (w N) 0 L)) j
      have h_eq : ∀ j : Fin 3, ((List.infSlice u 0 n).count j : ℝ) =
          ((substWord sub (List.infSlice (w N) 0 L)).count j : ℝ) + (rem.count j : ℝ) :=
        fun j ↦ by rw [hwu N, hdec, List.count_append, Nat.cast_add]
      simp_rw [h_eq, mul_add, Finset.sum_add_distrib, h_sub]; congr 1
      calc ∑ j : Fin 3, (q j : ℝ) *
            ∑ c : Fin 3, ((sub c).count j : ℝ) * ((List.infSlice (w N) 0 L).count c : ℝ)
          = ∑ c : Fin 3, ((List.infSlice (w N) 0 L).count c : ℝ) *
              ∑ j : Fin 3, (q j : ℝ) * ((sub c).count j : ℝ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((List.infSlice (w N) 0 L).count 2 : ℝ) *
              ∑ j : Fin 3, (q j : ℝ) * ((sub 2).count j : ℝ) := by
            rw [Fin.sum_univ_three, show ∑ j : Fin 3, (q j : ℝ) * ((sub 0).count j : ℝ) = 0 from by
              exact_mod_cast hqc0, show ∑ j : Fin 3, (q j : ℝ) * ((sub 1).count j : ℝ) = 0 from by
              exact_mod_cast hqc1]; simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hdiv_eq : φ n = (∑ j : Fin 3, (q j : ℝ) * ((List.infSlice u 0 n).count j : ℝ)) / n := by
      dsimp only [φ]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiv_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, hsplit_sum]
    have ht1 : |((List.infSlice (w N) 0 L).count 2 : ℝ) *
        ∑ j : Fin 3, (q j : ℝ) * ((sub 2).count j : ℝ)| ≤ C / ((k : ℝ) + 1) * (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc2 : ((List.infSlice (w N) 0 L).count 2 : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast (hcnt2_bound.trans hL_le_n).trans_eq' (by ring)
      calc ((List.infSlice (w N) 0 L).count 2 : ℝ) * C
          ≤ ((n : ℝ) / ((k : ℝ) + 1)) * C :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 hc2) (abs_nonneg _)
        _ = C / ((k : ℝ) + 1) * (n : ℝ) := by ring
    have ht2 : |∑ j : Fin 3, (q j : ℝ) * (rem.count j : ℝ)| ≤ D :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (rem.count j : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 (List.count_le_length.trans hrem_len)) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm
    exact (abs_add_le _ _).trans <| (add_le_add ht1 ht2).trans_eq (by field_simp [hn_pos.ne'])
  have hS0 : ∑ j : Fin 3, ((q j : ℚ) : ℝ) * f j = 0 := by
    by_contra hne; set S := ∑ j : Fin 3, ((q j : ℚ) : ℝ) * f j
    have hε : 0 < |S| / 3 := by positivity
    let M : ℝ := |(q 0 : ℝ)| + |(q 1 : ℝ)| + |(q 2 : ℝ)| + 1
    have hM : 0 < M := by positivity
    have hft : ∀ j : Fin 3, ∃ Mj : ℕ, ∀ n ≥ Mj,
        |(q j : ℝ)| * |((List.infSlice u 0 n).count j : ℝ) / n - f j| < |S| / 9 := fun j ↦ by
      obtain ⟨Mj, hMj⟩ := Metric.tendsto_atTop.1 (hf j) (|S| / (9 * M)) (by positivity)
      refine ⟨Mj, fun n hn ↦ ?_⟩
      have hq : |(q j : ℝ)| ≤ M := by
        rcases fin3_cases j with rfl | rfl | rfl <;> dsimp [M] <;>
          linarith [abs_nonneg (q 0 : ℝ), abs_nonneg (q 1 : ℝ), abs_nonneg (q 2 : ℝ)]
      calc |(q j : ℝ)| * |((List.infSlice u 0 n).count j : ℝ) / n - f j|
          ≤ M * |((List.infSlice u 0 n).count j : ℝ) / n - f j| :=
            mul_le_mul_of_nonneg_right hq (abs_nonneg _)
        _ < M * (|S| / (9 * M)) := mul_lt_mul_of_pos_left (Real.dist_eq _ _ ▸ hMj n hn) hM
        _ = |S| / 9 := by field_simp
    obtain ⟨M0, hM0⟩ := hft 0; obtain ⟨M1, hM1⟩ := hft 1; obtain ⟨M2, hM2⟩ := hft 2
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (|S| / 3))
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (D / (|S| / 3))
    let n := max 1 (max N₁ (max M0 (max M1 M2))); have hn1 : 1 ≤ n := le_max_left _ _
    have hnD : D / (n : ℝ) < |S| / 3 := (div_lt_iff₀ (Nat.cast_pos.2 hn1)).2 <| by
      rw [mul_comm]; exact (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN₁ (Nat.cast_le.2 (by omega)))
    have hkC : C / ((k : ℝ) + 1) < |S| / 3 := (div_lt_iff₀ (by positivity)).2 <| by
      rw [mul_comm]; exact (div_lt_iff₀ hε).1 (by linarith)
    have hSφ : S - φ n =
        ∑ j : Fin 3, (q j : ℝ) * (f j - ((List.infSlice u 0 n).count j : ℝ) / n) := by
      simp only [S, φ, ← Finset.sum_sub_distrib, Rat.cast_intCast]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff : |S - φ n| < |S| / 3 := by
      rw [hSφ]
      calc |∑ j : Fin 3, (q j : ℝ) * (f j - ((List.infSlice u 0 n).count j : ℝ) / n)|
          ≤ ∑ j : Fin 3, |(q j : ℝ)| * |((List.infSlice u 0 n).count j : ℝ) / n - f j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
              rw [abs_mul, abs_sub_comm])
        _ < |S| / 9 + |S| / 9 + |S| / 9 := by
            rw [Fin.sum_univ_three]; linarith [hM0 n (by omega), hM1 n (by omega), hM2 n (by omega)]
        _ = |S| / 3 := by ring
    have hb := hbound k n hn1
    have htri := abs_add_le (S - φ n) (φ n); simp only [sub_add_cancel] at htri; linarith
  have hqz := linearIndependent_fin3_iff.1 hli (fun j ↦ (q j : ℚ)) hS0
  exact hq_ne (funext fun j ↦ by have hj : (q j : ℚ) = 0 := congrFun hqz j; exact_mod_cast hj)

/-- For a singly-generated `(e, e, e)` word whose coding sequence has infinitely many `0`s,
`wordLanguage u = codingLanguage σ = gaussLang (gaussSeq i)`. -/
theorem wordLanguage_eq_codingLanguage_eee_of_infZeros {u : InfWord3} {i : ℕ → Fin 2}
    (hu : HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m)))
    (hsg : IsSinglyGenerated (fun m ↦ tripSubst 1 1 1 (i m)) u)
    (hi : HasInfinitelyManyZeros i) :
    wordLanguage u = codingLanguage (fun m ↦ tripSubst 1 1 1 (i m)) ∧
      wordLanguage u = gaussLang (gaussSeq i) :=
  have h := wordLanguage_eq_codingLanguage_of_primitive hu hsg (isPrimitiveCodingSeq_tripEEE hi)
  ⟨h, h.trans (codingLanguage_tripEEE_eq_gaussLang hi)⟩

/-- Corollary (Section 6.1, L857–859): any `(e, e, e)` `S`-adic word `u` with rationally
independent frequency vector `f` satisfies
`wordLanguage u = codingLanguage σ = gaussLang (gaussSeq i)`. -/
theorem wordLanguage_eq_codingLanguage_eee_of_linearIndependent {u : InfWord3}
    {i : ℕ → Fin 2} {f : Fin 3 → ℝ} (hu : HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m)))
    (hf : HasFreqVector u f) (hli : LinearIndependent ℚ f) :
    wordLanguage u = codingLanguage (fun m ↦ tripSubst 1 1 1 (i m)) ∧
      wordLanguage u = gaussLang (gaussSeq i) :=
  have hi := hasInfinitelyManyZeros_of_hasFreqVector hu hf hli
  wordLanguage_eq_codingLanguage_eee_of_infZeros hu
    (isSinglyGenerated_of_hasCodingSeq_tripEEE hu hi) hi

/-- For a singly-generated Gauss word, `wordLanguage u = gaussLang seq`. -/
theorem wordLanguage_eq_gaussLang_of_isSinglyGenerated {u : InfWord3} {seq : ℕ → ℕ}
    (hu : HasCodingSeq u (fun m ↦ gaussSubstEEE (seq m)))
    (hsg : IsSinglyGenerated (fun m ↦ gaussSubstEEE (seq m)) u) :
    wordLanguage u = gaussLang seq :=
  (wordLanguage_eq_codingLanguage_of_primitive hu hsg
    (isPrimitiveCodingSeq_gaussSubstEEE seq)).trans (gaussLang_eq_codingLanguage seq).symm

private lemma exists_snoc_ne_nil {A : Type*} {w : List A} (hw : w ≠ []) :
    ∃ p a, w = p ++ [a] := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw | append_singleton p a _ => exact ⟨p, a, rfl⟩

/-- Every de-substituted Gauss language `gaussLangSeq seq n` is extendable. -/
theorem gaussLangSeq_isExtendable (seq : ℕ → ℕ) (n : ℕ) : (gaussLangSeq seq n).IsExtendable := by
  let τ : ℕ → Substitution (Fin 3) := fun r ↦ gaussSubstEEE (seq (n + r))
  have hne_τ : ∀ r, NonErasing (τ r) := fun r ↦ gaussSubstEEE_nonErasing _
  have hfour_pos : ∀ s (c d : Fin 3), c ∈ codingSubst (fun r ↦ τ (s + r)) 4 d := fun s c d ↦ by
    rw [← List.count_pos_iff]
    have hge : (1 : ℝ) ≤ abelianizationSubst (codingSubst (fun r ↦ τ (s + r)) 4) c d := by
      rw [abel_codingSubst, prod_range_four]; exact gauss_four_mat_ge_one _ _ _ _ c d
    rw [abelianizationSubst_apply] at hge; exact Nat.cast_pos.1 (lt_of_lt_of_le zero_lt_one hge)
  have hinterior : ∀ m (c : Fin 3), ∃ p q : Word3,
      p ≠ [] ∧ q ≠ [] ∧ p ++ codingSubst τ m c ++ q = codingSubst τ (m + 8) 0 := by
    intro m c
    have hlen3 : 3 ≤ (codingSubst (fun r ↦ τ (m + 4 + r)) 4 0).length := by
      rw [← sum_count_eq_length, Fin.sum_univ_three]
      exact Nat.add_le_add (Nat.add_le_add (List.count_pos_iff.2 (hfour_pos (m + 4) 0 0))
        (List.count_pos_iff.2 (hfour_pos (m + 4) 1 0)))
        (List.count_pos_iff.2 (hfour_pos (m + 4) 2 0))
    rcases hU : codingSubst (fun r ↦ τ (m + 4 + r)) 4 0 with _ | ⟨a, _ | ⟨b, _ | ⟨d, l''⟩⟩⟩
    · simp [hU] at hlen3
    · simp [hU] at hlen3
    · simp [hU] at hlen3
    · obtain ⟨p₀, q₀, hpq₀⟩ := List.append_of_mem (hfour_pos m c b)
      have h44 : codingSubst (fun r ↦ τ (m + r)) 8 0 =
          substWord (codingSubst (fun r ↦ τ (m + r)) 4)
            (codingSubst (fun r ↦ τ (m + 4 + r)) 4 0) := by
        rw [show (8 : ℕ) = 4 + 4 by rfl, codingSubst_shift, compSubst_apply]
        congr 2; ext r; simp only [τ, Nat.add_assoc]
      rw [hU, substWord_cons, substWord_cons, hpq₀] at h44
      have h8 : codingSubst τ (m + 8) 0 =
          substWord (codingSubst τ m) (codingSubst (fun r ↦ τ (m + r)) 8 0) := by
        rw [codingSubst_shift, compSubst_apply]
      let σm := codingSubst τ m; let σm4 := codingSubst (fun r ↦ τ (m + r)) 4
      rw [h44, show p₀ ++ c :: q₀ = p₀ ++ ([c] ++ q₀) by simp, substWord_append, substWord_append,
        substWord_append, substWord_append, substWord_singleton] at h8
      refine ⟨substWord σm (σm4 a ++ p₀), substWord σm (q₀ ++ substWord σm4 (d :: l'')),
        substWord_ne_nil_of_ne_nil (nonErasing_codingSubst hne_τ m)
          (List.append_ne_nil_of_left_ne_nil
            (nonErasing_codingSubst (fun r ↦ hne_τ (m + r)) 4 a) _),
        substWord_ne_nil_of_ne_nil (nonErasing_codingSubst hne_τ m)
          (List.append_ne_nil_of_right_ne_nil _ (substWord_ne_nil_of_ne_nil
            (nonErasing_codingSubst (fun r ↦ hne_τ (m + r)) 4) (List.cons_ne_nil d l''))),
        by simp only [substWord_append, List.append_assoc] at h8 ⊢; exact h8.symm⟩
  refine ⟨fun w ⟨m, c, u₁, u₂, hu⟩ ↦ ?_, fun w ⟨m, c, u₁, u₂, hu⟩ ↦ ?_⟩
  · obtain ⟨p, q, hp, _, hpq⟩ := hinterior m c
    obtain ⟨p', a, hpa⟩ := exists_snoc_ne_nil (List.append_ne_nil_of_left_ne_nil hp u₁)
    refine ⟨a, m + 8, 0, p', u₂ ++ q, ?_⟩; change u₁ ++ w ++ u₂ = codingSubst τ m c at hu
    rw [← hpq, ← hu]; simp only [← List.append_assoc] at hpa ⊢; rw [hpa]
  · obtain ⟨p, q, _, hq, hpq⟩ := hinterior m c
    cases hq' : u₂ ++ q with
    | nil => exact absurd hq' (List.append_ne_nil_of_right_ne_nil u₂ hq)
    | cons b q' =>
      refine ⟨b, m + 8, 0, p ++ u₁, q', ?_⟩; change u₁ ++ w ++ u₂ = codingSubst τ m c at hu
      rw [← hpq, ← hu]; simp only [List.append_assoc, List.singleton_append, ← hq']

theorem gaussLang_isExtendable (seq : ℕ → ℕ) : (gaussLang seq).IsExtendable :=
  gaussLangSeq_isExtendable seq 0

/-- Every Gauss language `gaussLangSeq seq n` has factor complexity `p(1) = 3`. -/
theorem factorComplexity_gaussLangSeq_one (seq : ℕ → ℕ) (n : ℕ) :
    factorComplexity (gaussLangSeq seq n) 1 = 3 := by
  have heq : languageOfLength (gaussLangSeq seq n) 1 = {[(0 : Fin 3)], [1], [2]} := by
    ext w; simp only [mem_languageOfLength_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hlen⟩ ↦ ?_, fun hw ↦ ?_⟩
    · cases w with | nil => simp at hlen | cons a t =>
      cases t with | nil => fin_cases a <;> simp | cons _ _ => simp at hlen
    · rcases hw with rfl | rfl | rfl <;> exact ⟨letter_mem_gaussLangSeq seq n _, rfl⟩
  rw [factorComplexity_def, heq, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

theorem factorComplexity_gaussLang_one (seq : ℕ → ℕ) :
    factorComplexity (gaussLang seq) 1 = 3 := factorComplexity_gaussLangSeq_one seq 0

end FareyAndPrimitivity

/-! ### 3. Two-Letter Words and Multiplicity of `[]` (Section 6.2) -/

section TwoWords

private lemma prefix_of_append_length_le {α : Type*} {u v w : List α}
    (h : u <+: v ++ w) (hlen : u.length ≤ v.length) : u <+: v := by
  obtain ⟨t, ht⟩ := h; have htake := congrArg (List.take u.length) ht
  rw [List.take_append_of_le_length hlen, List.take_append_of_le_length le_rfl,
    List.take_length] at htake
  rw [htake]; exact List.take_prefix u.length v

private lemma suffix_of_append_length_le {α : Type*} {u v w : List α}
    (h : u <:+ v ++ w) (hlen : u.length ≤ w.length) : u <:+ w := by
  have hrev := h.reverse; rw [List.reverse_append] at hrev
  simpa using (prefix_of_append_length_le hrev (by simpa using hlen)).reverse

private lemma length_two_infix_substWord_iff {k : ℕ} {a b : Fin 3} {v : Word3} :
    [a, b] <:+: substWord (gaussSubstEEE k) v ↔
      (∃ c ∈ v, [a, b] <:+: gaussSubstEEE k c) ∨
      (∃ c d : Fin 3, [c, d] <:+: v ∧
        (gaussSubstEEE k c).getLast? = some a ∧ (gaussSubstEEE k d)[0]? = some b) := by
  constructor
  · intro h; induction v with
    | nil => simp only [substWord_nil] at h; exact absurd h.length_le (by simp)
    | cons c v ih =>
      rw [substWord_cons] at h; obtain ⟨p, q, hpq⟩ := h
      by_cases hlt : p.length + 1 < (gaussSubstEEE k c).length
      · have hpf := prefix_of_append_length_le ⟨q, hpq⟩ (by simp; omega)
        exact Or.inl ⟨c, List.mem_cons_self, p, hpf.choose, hpf.choose_spec⟩
      · rcases (by omega : p.length + 1 = (gaussSubstEEE k c).length ∨
            (gaussSubstEEE k c).length ≤ p.length) with heq | hge
        · right; obtain ⟨hpa, hbq⟩ := List.append_inj (show (p ++ [a]) ++ (b :: q) =
              gaussSubstEEE k c ++ substWord (gaussSubstEEE k) v by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpq)
            (by simp [heq])
          cases v with | nil => simp at hbq | cons d v' =>
            rw [substWord_cons] at hbq
            cases hd : gaussSubstEEE k d with
            | nil => exact absurd hd (gaussSubstEEE_nonErasing k d)
            | cons _ _ =>
              rw [hd, List.cons_append, List.cons.injEq] at hbq
              exact ⟨c, d, ⟨[], v', rfl⟩, by rw [← hpa]; simp, by rw [hd, hbq.1]; rfl⟩
        · have hlen_le : ([a, b] ++ q).length ≤ (substWord (gaussSubstEEE k) v).length := by
            have hl := congrArg List.length hpq; simp at hl ⊢; omega
          obtain ⟨r, hr⟩ := suffix_of_append_length_le ⟨p, by simpa [List.append_assoc] using hpq⟩
            hlen_le
          rcases ih ⟨r, q, by simpa [List.append_assoc] using hr⟩ with
            ⟨e, hev, hab⟩ | ⟨e₁, e₂, ⟨u, w, huw⟩, he₁, he₂⟩
          · exact Or.inl ⟨e, List.mem_cons_of_mem c hev, hab⟩
          · exact Or.inr ⟨e₁, e₂, ⟨c :: u, w, by rw [← huw]; simp⟩, he₁, he₂⟩
  · rintro (⟨c, hc, p, q, hpq⟩ | ⟨c, d, ⟨u, w, rfl⟩, ha, hb⟩)
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hc; rw [substWord_append, substWord_cons, ← hpq]
      exact ⟨substWord (gaussSubstEEE k) u ++ p, q ++ substWord (gaussSubstEEE k) w,
        by simp [List.append_assoc]⟩
    · have hne := gaussSubstEEE_nonErasing k c
      have hlast : gaussSubstEEE k c = (gaussSubstEEE k c).dropLast ++ [a] := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at ha
        rw [← ha]; exact (List.dropLast_append_getLast hne).symm
      cases hd : gaussSubstEEE k d with
      | nil => exact absurd hd (gaussSubstEEE_nonErasing k d)
      | cons _ s =>
        rw [hd] at hb; simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
        rw [substWord_append, substWord_append, substWord_cons, substWord_cons, substWord_nil,
          List.append_nil, hlast, hd]
        exact ⟨substWord (gaussSubstEEE k) u ++ (gaussSubstEEE k c).dropLast,
          s ++ substWord (gaussSubstEEE k) w, by simp [List.append_assoc]⟩

private lemma mem_two_gaussLangSeq_iff {seq : ℕ → ℕ} {n : ℕ} {a b : Fin 3} :
    [a, b] ∈ gaussLangSeq seq n ↔
      (∃ c : Fin 3, [a, b] <:+: gaussSubstEEE (seq n) c) ∨
      (∃ c d : Fin 3, [c, d] ∈ gaussLangSeq seq (n + 1) ∧
        (gaussSubstEEE (seq n) c).getLast? = some a ∧
        (gaussSubstEEE (seq n) d)[0]? = some b) := by
  rw [mem_gaussLangSeq_iff_factor_subst]; constructor
  · rintro ⟨v, hv, h⟩
    rcases length_two_infix_substWord_iff.1 h with ⟨c, _, hc⟩ | ⟨c, d, hcd, ha, hb⟩
    · exact Or.inl ⟨c, hc⟩
    · exact Or.inr ⟨c, d, (gaussLangSeq seq (n + 1)).isFactor_mem hcd hv, ha, hb⟩
  · rintro (⟨c, hc⟩ | ⟨c, d, hcd, ha, hb⟩)
    · exact ⟨[c], letter_mem_gaussLangSeq seq (n + 1) c,
        length_two_infix_substWord_iff.2 (Or.inl ⟨c, List.mem_cons_self, hc⟩)⟩
    · exact ⟨[c, d], hcd, length_two_infix_substWord_iff.2 (Or.inr ⟨c, d, List.infix_rfl, ha, hb⟩)⟩

private lemma gaussSubstEEE_getLast? (k : ℕ) (c : Fin 3) :
    (gaussSubstEEE k c).getLast? = some (if c = 0 then (1 : Fin 3) else 2) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp

private lemma gaussSubstEEE_head? (k : ℕ) (d : Fin 3) :
    (gaussSubstEEE k d)[0]? = match d with
      | 0 => some (1 : Fin 3) | 1 => some (if k = 0 then 2 else 0) | 2 => some 0 := by
  rcases fin3_cases d with rfl | rfl | rfl <;> cases k <;> simp [List.replicate_succ]

private lemma two_infix_rep_zero_two_iff {m : ℕ} {a b : Fin 3} :
    [a, b] <:+: List.replicate m 0 ++ [2] ↔ a = 0 ∧ ((b = 2 ∧ 1 ≤ m) ∨ (b = 0 ∧ 2 ≤ m)) := by
  induction m with
  | zero => exact ⟨fun h ↦ absurd h.length_le (by simp), by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega⟩
  | succ m ih =>
    cases m with
    | zero =>
      change [a, b] <:+: [0, 2] ↔ _
      refine ⟨fun ⟨p, q, hpq⟩ ↦ ?_, fun ⟨rfl, h⟩ ↦ ?_⟩
      · have hl := congrArg List.length hpq
        rcases p with _ | _ <;> rcases q with _ | _ <;> simp at hl hpq <;> omega
      · rcases h with ⟨rfl, _⟩ | ⟨_, _⟩
        · exact List.infix_rfl
        · omega
    | succ m =>
      rw [List.replicate_succ (n := m + 1), List.cons_append]; constructor
      · rintro ⟨_ | ⟨_, p⟩, q, hpq⟩
        · rw [List.nil_append, List.replicate_succ (n := m), List.cons_append,
            List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, rfl, _⟩; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
        · simp only [List.cons_append, List.cons.injEq] at hpq
          rcases ih.1 ⟨p, q, hpq.2⟩ with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
            [exact ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩]
      · rintro ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact (ih.2 ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩).trans ⟨[0], [], by simp⟩
        · exact ⟨[], List.replicate m 0 ++ [2], by rw [List.replicate_succ (n := m)]; simp⟩

private lemma two_infix_gaussSubstEEE_iff (k : ℕ) (a b : Fin 3) :
    (∃ c : Fin 3, [a, b] <:+: gaussSubstEEE k c) ↔ a = 0 ∧ (b = 2 ∨ (b = 0 ∧ 0 < k)) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha; exact ⟨2, two_infix_rep_zero_two_iff.2
    ⟨rfl, hb.elim (fun h ↦ Or.inl ⟨h, by omega⟩) (fun ⟨h, hk⟩ ↦ Or.inr ⟨h, by omega⟩)⟩⟩⟩
  rcases fin3_cases c with rfl | rfl | rfl
  · exact absurd hc.length_le (by simp)
  · rcases two_infix_rep_zero_two_iff.1 hc with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
  · rcases two_infix_rep_zero_two_iff.1 hc with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩

/-- `[0, 1]` (`12` in 1-indexed notation) never occurs in `gaussLangSeq seq n`. -/
theorem not_mem_01_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [0, 1] ∉ gaussLangSeq seq n := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff]
  rintro (⟨_, h | ⟨h, _⟩⟩ | ⟨c, _, _, ha, _⟩) <;> try exact absurd h (by decide)
  rw [gaussSubstEEE_getLast?] at ha; split_ifs at ha <;> simp at ha

/-- `[0, 2]` (`13`) always occurs in `gaussLangSeq seq n`. -/
theorem mem_02_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [0, 2] ∈ gaussLangSeq seq n :=
  mem_two_gaussLangSeq_iff.2
    (Or.inl ((two_infix_gaussSubstEEE_iff (seq n) 0 2).2 ⟨rfl, Or.inl rfl⟩))

/-- `[0, 0]` (`11`) belongs to `gaussLangSeq seq n` if and only if `0 < seq n`. -/
theorem mem_00_gaussLangSeq_iff (seq : ℕ → ℕ) (n : ℕ) :
    [0, 0] ∈ gaussLangSeq seq n ↔ 0 < seq n := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff]
  refine ⟨?_, fun hk ↦ Or.inl ⟨rfl, Or.inr ⟨rfl, hk⟩⟩⟩
  rintro (⟨_, h | ⟨_, hk⟩⟩ | ⟨c, _, _, ha, _⟩)
  · exact absurd h (by decide)
  · exact hk
  · rw [gaussSubstEEE_getLast?] at ha; split_ifs at ha <;> simp at ha

/-- `[1, 2]` (`23`) never occurs in `gaussLangSeq seq n`. -/
theorem not_mem_12_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [1, 2] ∉ gaussLangSeq seq n := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff]
  rintro (⟨h, _⟩ | ⟨c, d, hcd, ha, hb⟩)
  · exact absurd h (by decide)
  · rw [gaussSubstEEE_getLast?] at ha; rw [gaussSubstEEE_head?] at hb
    obtain rfl : c = 0 := by rcases fin3_cases c with rfl | rfl | rfl <;> simp_all
    rcases fin3_cases d with rfl | rfl | rfl <;> simp at hb
    exact absurd hcd (not_mem_01_gaussLangSeq seq (n + 1))

/-- `[1, 0]` (`21`) always occurs in `gaussLangSeq seq n`. -/
theorem mem_10_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [1, 0] ∈ gaussLangSeq seq n :=
  mem_two_gaussLangSeq_iff.2 (Or.inr ⟨0, 2, mem_02_gaussLangSeq seq (n + 1),
    by rw [gaussSubstEEE_getLast?]; simp, by rw [gaussSubstEEE_head?]⟩)

/-- `[2, 1]` (`32`) always occurs in `gaussLangSeq seq n`. -/
theorem mem_21_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) : [2, 1] ∈ gaussLangSeq seq n :=
  mem_two_gaussLangSeq_iff.2 (Or.inr ⟨1, 0, mem_10_gaussLangSeq seq (n + 1),
    by rw [gaussSubstEEE_getLast?]; simp, by rw [gaussSubstEEE_head?]⟩)

/-- `[1, 1]` (`22`) belongs to `gaussLangSeq seq n` if and only if `0 < seq (n + 1)`. -/
theorem mem_11_gaussLangSeq_iff (seq : ℕ → ℕ) (n : ℕ) :
    [1, 1] ∈ gaussLangSeq seq n ↔ 0 < seq (n + 1) := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff, ← mem_00_gaussLangSeq_iff seq (n + 1)]
  refine ⟨?_, fun h ↦ Or.inr ⟨0, 0, h, by rw [gaussSubstEEE_getLast?]; simp,
    by rw [gaussSubstEEE_head?]⟩⟩
  rintro (⟨h, _⟩ | ⟨c, d, hcd, ha, hb⟩)
  · exact absurd h (by decide)
  · rw [gaussSubstEEE_getLast?] at ha; rw [gaussSubstEEE_head?] at hb
    obtain rfl : c = 0 := by rcases fin3_cases c with rfl | rfl | rfl <;> simp_all
    obtain rfl : d = 0 := by
      rcases fin3_cases d with rfl | rfl | rfl <;> simp at hb ⊢; split_ifs at hb <;> simp at hb
    exact hcd

/-- `[2, 2]` (`33`) belongs to `gaussLangSeq seq n` if and only if `seq n = 0`. -/
theorem mem_22_gaussLangSeq_iff (seq : ℕ → ℕ) (n : ℕ) :
    [2, 2] ∈ gaussLangSeq seq n ↔ seq n = 0 := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff]
  refine ⟨?_, fun hz ↦ Or.inr ⟨2, 1, mem_21_gaussLangSeq seq (n + 1),
    by rw [gaussSubstEEE_getLast?]; simp, by rw [gaussSubstEEE_head?, hz]; simp⟩⟩
  rintro (⟨h, _⟩ | ⟨_, d, _, _, hb⟩)
  · exact absurd h (by decide)
  · rw [gaussSubstEEE_head?] at hb; rcases fin3_cases d with rfl | rfl | rfl <;> simp_all

/-- `[2, 0]` (`31`) belongs to `gaussLangSeq seq n` if and only if `0 < seq n ∨ seq (n + 1) = 0`. -/
theorem mem_20_gaussLangSeq_iff (seq : ℕ → ℕ) (n : ℕ) :
    [2, 0] ∈ gaussLangSeq seq n ↔ 0 < seq n ∨ seq (n + 1) = 0 := by
  rw [mem_two_gaussLangSeq_iff, two_infix_gaussSubstEEE_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hk ↦ Or.inr ⟨2, 1, mem_21_gaussLangSeq seq (n + 1),
      by rw [gaussSubstEEE_getLast?]; simp, by rw [gaussSubstEEE_head?]; simp [hk.ne']⟩)
    fun hz ↦ Or.inr ⟨2, 2, (mem_22_gaussLangSeq_iff seq (n + 1)).2 hz,
      by rw [gaussSubstEEE_getLast?]; simp, by rw [gaussSubstEEE_head?]⟩⟩
  rintro (⟨h, _⟩ | ⟨c, d, hcd, ha, hb⟩)
  · exact absurd h (by decide)
  · by_cases hk : seq n = 0
    · right; rw [gaussSubstEEE_getLast?] at ha; rw [gaussSubstEEE_head?, hk] at hb
      have hc : c = 1 ∨ c = 2 := by rcases fin3_cases c with rfl | rfl | rfl <;> simp_all
      obtain rfl : d = 2 := by rcases fin3_cases d with rfl | rfl | rfl <;> simp_all
      rcases hc with rfl | rfl
      · exact absurd hcd (not_mem_12_gaussLangSeq seq (n + 1))
      · exact (mem_22_gaussLangSeq_iff seq (n + 1)).1 hcd
    · exact Or.inl (Nat.pos_of_ne_zero hk)

/-- Classification of two-letter words in `gaussLangSeq seq n` (Proposition `two words`). -/
theorem mem_gaussLangSeq_length_two_iff (seq : ℕ → ℕ) (n : ℕ) (a b : Fin 3) :
    [a, b] ∈ gaussLangSeq seq n ↔ match a, b with
      | 0, 0 => 0 < seq n | 0, 1 => False | 0, 2 => True
      | 1, 0 => True | 1, 1 => 0 < seq (n + 1) | 1, 2 => False
      | 2, 0 => 0 < seq n ∨ seq (n + 1) = 0 | 2, 1 => True | 2, 2 => seq n = 0 := by
  fin_cases a <;> fin_cases b <;> first
    | exact mem_00_gaussLangSeq_iff seq n | exact iff_of_false (not_mem_01_gaussLangSeq seq n) id
    | exact iff_of_true (mem_02_gaussLangSeq seq n) trivial
    | exact iff_of_true (mem_10_gaussLangSeq seq n) trivial
    | exact mem_11_gaussLangSeq_iff seq n | exact iff_of_false (not_mem_12_gaussLangSeq seq n) id
    | exact mem_20_gaussLangSeq_iff seq n | exact iff_of_true (mem_21_gaussLangSeq seq n) trivial
    | exact mem_22_gaussLangSeq_iff seq n

theorem mem_gaussLang_length_two_iff (seq : ℕ → ℕ) (a b : Fin 3) :
    [a, b] ∈ gaussLang seq ↔ match a, b with
      | 0, 0 => 0 < seq 0 | 0, 1 => False | 0, 2 => True
      | 1, 0 => True | 1, 1 => 0 < seq 1 | 1, 2 => False
      | 2, 0 => 0 < seq 0 ∨ seq 1 = 0 | 2, 1 => True | 2, 2 => seq 0 = 0 :=
  mem_gaussLangSeq_length_two_iff seq 0 a b

/-- Proposition `two words` (Section 6.2, L936–946): explicit 4-case set of allowed length-2
words in `gaussLang seq`. -/
theorem gaussLang_two_words (seq : ℕ → ℕ) :
    languageOfLength (gaussLang seq) 2 =
      if seq 0 = 0 then
        if seq 1 = 0 then {[(0 : Fin 3), 2], [1, 0], [2, 0], [2, 1], [2, 2]}
        else {[0, 2], [1, 0], [1, 1], [2, 1], [2, 2]}
      else
        if seq 1 = 0 then {[0, 0], [0, 2], [1, 0], [2, 0], [2, 1]}
        else {[0, 0], [0, 2], [1, 0], [1, 1], [2, 0], [2, 1]} := by
  ext w; simp only [mem_languageOfLength_iff]; constructor
  · rintro ⟨hw, hlen⟩
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hlen; done)
    rw [mem_gaussLang_length_two_iff] at hw; fin_cases a <;> fin_cases b <;> split_ifs <;> simp_all
  · intro hw; split_ifs at hw with h0 h1 h1 <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(mem_gaussLang_length_two_iff seq _ _).2 (by simp [*, Nat.pos_of_ne_zero]), rfl⟩

theorem leftExtensions_nil_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) :
    leftExtensions (gaussLangSeq seq n) [] = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ letter_mem_gaussLangSeq seq n a

theorem rightExtensions_nil_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) :
    rightExtensions (gaussLangSeq seq n) [] = Set.univ :=
  Set.eq_univ_of_forall fun b ↦ letter_mem_gaussLangSeq seq n b

theorem biExtensions_nil_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) :
    biExtensions (gaussLangSeq seq n) [] =
      {p : Fin 3 × Fin 3 | [p.1, p.2] ∈ gaussLangSeq seq n} := by
  ext ⟨a, b⟩; simp [mem_biExtensions_iff]

theorem nil_isBispecial_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) :
    (gaussLangSeq seq n).IsBispecial [] := by
  simp [Language.isBispecial_iff, leftExtensions_nil_gaussLangSeq, rightExtensions_nil_gaussLangSeq]

/-- Multiplicity of `[]` in `gaussLangSeq seq n`: `1` if `0 < seq n ∧ 0 < seq (n + 1)`,
else `0`. -/
theorem multiplicity_nil_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) :
    multiplicity (gaussLangSeq seq n) [] = if 0 < seq n ∧ 0 < seq (n + 1) then 1 else 0 := by
  rw [multiplicity_apply, leftExtensions_nil_gaussLangSeq, rightExtensions_nil_gaussLangSeq,
    Set.ncard_univ, Nat.card_fin]
  let p : Bool → Bool → Fin 3 × Fin 3 → Bool := fun b0 b1 xy ↦ match xy.1, xy.2 with
    | 0, 0 => b0 | 0, 1 => false | 0, 2 => true | 1, 0 => true | 1, 1 => b1 | 1, 2 => false
    | 2, 0 => b0 || !b1 | 2, 1 => true | 2, 2 => !b0
  have hdec : ∀ b0 b1 : Bool, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun xy ↦
      p b0 b1 xy).card = if b0 && b1 then 6 else 5 := by decide
  have hcard : (biExtensions (gaussLangSeq seq n) []).ncard =
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun xy ↦
        p (decide (0 < seq n)) (decide (0 < seq (n + 1))) xy).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ⟨a, b⟩
    simp only [biExtensions_nil_gaussLangSeq, Set.mem_ofPred_eq,
      mem_gaussLangSeq_length_two_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases a <;> fin_cases b <;> simp [p]
  rw [hcard, hdec]; by_cases h0 : 0 < seq n <;> by_cases h1 : 0 < seq (n + 1) <;> simp [h0, h1]

theorem leftExtensions_nil_gaussLang (seq : ℕ → ℕ) :
    leftExtensions (gaussLang seq) [] = Set.univ := leftExtensions_nil_gaussLangSeq seq 0

theorem rightExtensions_nil_gaussLang (seq : ℕ → ℕ) :
    rightExtensions (gaussLang seq) [] = Set.univ := rightExtensions_nil_gaussLangSeq seq 0

theorem biExtensions_nil_gaussLang (seq : ℕ → ℕ) :
    biExtensions (gaussLang seq) [] = {p : Fin 3 × Fin 3 | [p.1, p.2] ∈ gaussLang seq} :=
  biExtensions_nil_gaussLangSeq seq 0

theorem multiplicity_nil_gaussLang (seq : ℕ → ℕ) :
    multiplicity (gaussLang seq) [] = if 0 < seq 0 ∧ 0 < seq 1 then 1 else 0 :=
  multiplicity_nil_gaussLangSeq seq 0

end TwoWords

end Papers.arxiv_2410_02032

