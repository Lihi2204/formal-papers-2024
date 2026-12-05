module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Papers.arxiv_2403_17952.Bell
public import Papers.arxiv_2403_17952.BinomialSums
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.IteratedIntegrals
public import Papers.arxiv_2403_17952.LogBinomialIntegrals
public import Papers.arxiv_2403_17952.LogIntegrals
public import Papers.arxiv_2403_17952.Stirling

import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higher-Weight Mneimneh-type Binomial Sums (Section 3.2; Theorems 1.2–1.3)

This module formalizes the second part of Section 3.2 and Theorems 1.2 and 1.3 of Ende Pan and
Ce Xu, *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- Equation `\label{equ:Mneimneh-type-mhtss-2-anh}`: iterated-integral evaluation of
  $\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 1; z)$ as an antitone
  multiple sum of length $p + m$, in both cleared-denominator polynomial form and rational form;
- Theorem 1.2: double Bell–Stirling evaluation of
  $\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 1; z)$;
- Theorem 1.3: multiple harmonic star sum evaluation of
  $\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 2, \{1\}_{r-1})$,
  obtained by integrating equation `\label{equ:Mneimneh-type-mhtss-2-anh}` against
  $\log^{r-1}(1 - z) / z$ on $(0, 1)$ and applying Lemma 3.1 and Proposition 3.5.

## Main declarations

- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_append_eq_cleared`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_append_eq_antitone`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_append_eq`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_two_block_eq_cleared`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_two_block_eq`

## Source correspondence

- Equation `\label{equ:Mneimneh-type-mhtss-2-anh}`:
  `binomial_sum_mhtss_replicate_one_append_eq_antitone`,
  `binomial_sum_mhtss_replicate_one_append_eq_cleared`
- Theorem 1.2:
  `binomial_sum_mhtss_replicate_one_append_eq`
- Theorem 1.3:
  `binomial_sum_unsignedHarmonicStar_two_block_eq`,
  `binomial_sum_unsignedHarmonicStar_two_block_eq_cleared`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Finset MeasureTheory Set

section Helpers

private lemma poly_eq_of_eval_eq_real {P Q : Polynomial ℝ}
    (h : ∀ r : ℝ, P.eval r = Q.eval r) : P = Q := by
  by_contra hne
  have hsub : (Set.univ : Set ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t _ ↦ by
    simp [Polynomial.mem_roots (sub_ne_zero.mpr hne), h t]
  exact Set.infinite_univ ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma poly_eval_eq_of_eq_on_ne_zero {P Q : Polynomial ℝ}
    (h : ∀ y : ℝ, y ≠ 0 → P.eval y = Q.eval y) (y : ℝ) : P.eval y = Q.eval y := by
  suffices P = Q by rw [this]
  by_contra hne
  have hsub : Set.Ioi (0 : ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t ht ↦ by
    simp [Polynomial.mem_roots (sub_ne_zero.mpr hne), h t (Set.mem_Ioi.mp ht).ne']
  exact (Set.Ioi_infinite (0 : ℝ)) ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

private lemma eval₂_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℂ) :
    (∑ i ∈ s, f i).eval₂ Complex.ofRealHom t = ∑ i ∈ s, (f i).eval₂ Complex.ofRealHom t :=
  map_sum (Polynomial.eval₂RingHom Complex.ofRealHom t) f s

private lemma mhtss_replicate_one_append_eq_sum_antitone (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    (z : ℝ) :
    mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z =
      ∑ u : {u : Fin p → Fin k // Antitone u},
        z ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
          (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ^ m *
            ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel]
  have hne : (List.replicate q 1 ++ [m + 1]) ≠ [] := by simp
  obtain ⟨c, cs, hcc⟩ := List.exists_cons_of_ne_nil hne
  have hlen : (c :: cs).length = q + 1 := by rw [← hcc]; simp
  rw [hcc, mhtss_cons_eq_sum_antitone]
  let e : {u : Fin (c :: cs).length → Fin k // Antitone u} ≃
      {u : Fin (q + 1) → Fin k // Antitone u} :=
    ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ h ↦ u.2 h⟩,
     fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ h ↦ u.2 h⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  have hcs_len : cs.length = q := by have := hlen; simp at this; omega
  have hlast_idx : (e.symm u).1 ⟨cs.length, by simp⟩ = u.1 ⟨q, Nat.lt_succ_self q⟩ := by
    simp [e, hcs_len]
  rw [hlast_idx]
  have hprod : (∏ i : Fin (c :: cs).length,
        1 / (((((e.symm u).1 i : ℕ) : ℝ) + 1) ^ (c :: cs)[i])) =
      1 / ((((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1 : ℝ) ^ m) *
        ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) := by
    rw [← (finCongr hlen.symm).prod_comp, prod_div_distrib, prod_const_one,
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hinit : ∀ i : Fin q,
        (c :: cs)[(finCongr hlen.symm i.castSucc : Fin _)] = 1 := fun i ↦ by
      have hget : (List.replicate q 1 ++ [m + 1])[i.1]'(by simp) = 1 := by
        rw [List.getElem_append_left (by simp)]; simp
      simpa [hcc] using hget
    have hfin : (c :: cs)[(finCongr hlen.symm (Fin.last q) : Fin _)] = m + 1 := by
      have hget : (List.replicate q 1 ++ [m + 1])[q]'(by simp) = m + 1 := by
        rw [List.getElem_append_right (by simp)]; simp
      simpa [hcc, hcs_len] using hget
    have hpref : (∏ i : Fin q,
          ((((e.symm u).1 (finCongr hlen.symm i.castSucc) : ℕ) : ℝ) + 1) ^
            (c :: cs)[(finCongr hlen.symm i.castSucc : Fin _)]) =
        ∏ i : Fin q, (((u.1 i.castSucc : ℕ) + 1 : ℝ)) :=
      prod_congr rfl fun i _ ↦ by
        rw [hinit i, pow_one]; simp [e]
    have hlast_val : (e.symm u).1 (finCongr hlen.symm (Fin.last q)) = u.1 (Fin.last q) := by
      simp [e]
    rw [hpref, hfin, hlast_val, pow_succ]
    have hl : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := rfl
    rw [hl]
    ring
  rw [hprod]; ring

private lemma intervalIntegrable_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

private lemma foldlStepIntegrableOn_sum {ι : Type*} (s : Finset ι) {a b : ℂ} {fs : List (ℂ → ℂ)}
    {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, MultipleZeta.FoldlStepIntegrableOn a b fs (g i)) :
    MultipleZeta.FoldlStepIntegrableOn a b fs (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MultipleZeta.foldlStepIntegrableOn_zero a b fs
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using MultipleZeta.foldlStepIntegrableOn_add h1 h2

private lemma foldlStepIntegrableOn_inv_pow (m n : ℕ) (z : ℂ) :
    MultipleZeta.FoldlStepIntegrableOn 0 z (List.replicate m MultipleZeta.invForm)
      (fun t : ℂ ↦ t ^ (n + 1)) := fun i hi w _ ↦ by
  have htake : (List.replicate m MultipleZeta.invForm).take i =
      List.replicate i MultipleZeta.invForm := by
    rw [List.take_replicate, Nat.min_eq_left (by simp at hi; omega)]
  have hget : (List.replicate m MultipleZeta.invForm)[i]'hi = MultipleZeta.invForm :=
    List.getElem_replicate ..
  rw [htake, hget]
  have hfold : ∀ t : ℂ,
      ((List.replicate i MultipleZeta.invForm).foldl (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
        (fun t : ℂ ↦ t ^ (n + 1))) t = t ^ (n + 1) / ((n + 1 : ℂ) ^ i) := fun t ↦
    MultipleZeta.foldl_pathIntStep_inv_pow i n t
  have hcont : IntervalIntegrable
      (fun u : ℝ ↦ ((u : ℂ) * w) ^ n / ((n + 1 : ℂ) ^ i) * w) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      ((u : ℂ) * w) ^ n / ((n + 1 : ℂ) ^ i) * w).intervalIntegrable 0 1
  by_cases hw : w = 0
  · subst hw; simp [hfold]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hcont ⊢
    refine hcont.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    rw [zero_add, sub_zero, hfold, MultipleZeta.invForm_apply, pow_succ]
    field_simp [hu0, hw]

private lemma foldl_invForm_mhtss_replicate_one (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (z : ℝ) :
    ((List.replicate m MultipleZeta.invForm).foldl
      (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
      (fun t : ℂ ↦ ∑ u : {u : Fin p → Fin k // Antitone u},
        t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ)))) (z : ℂ) =
      (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z : ℂ) := by
  have hfun : (fun t : ℂ ↦ ∑ u : {u : Fin p → Fin k // Antitone u},
        t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) =
      fun t : ℂ ↦ ∑ u : {u : Fin p → Fin k // Antitone u},
        (1 / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) * t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
    ext t; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  rw [MultipleZeta.foldl_pathIntStep_sum univ fun u _ ↦
    MultipleZeta.foldlStepIntegrableOn_const_mul _
      (foldlStepIntegrableOn_inv_pow m (u.1 ⟨p - 1, by omega⟩ : ℕ) (z : ℂ))]
  simp_rw [MultipleZeta.foldl_pathIntStep_const_mul,
    show MultipleZeta.invForm = fun t : ℂ ↦ 1 / t from rfl,
    MultipleZeta.foldl_pathIntStep_inv_pow]
  rw [mhtss_replicate_one_append_eq_sum_antitone k hp m z, Complex.ofReal_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

private def appendAntitone {a b n : ℕ} (ha : 1 ≤ a)
    (u₁ : {u : Fin a → Fin n // Antitone u})
    (u₂ : {u : Fin b → Fin ((u₁.1 ⟨a - 1, by omega⟩ : ℕ) + 1) // Antitone u}) :
    {u : Fin (a + b) → Fin n // Antitone u} :=
  ⟨Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
      have := (u₂.1 i).2; have := (u₁.1 ⟨a - 1, by omega⟩).2; omega⟩), by
    intro x y hxy
    revert hxy
    refine Fin.addCases (fun x₁ ↦ ?_) (fun x₂ ↦ ?_) x <;>
      refine Fin.addCases (fun y₁ ↦ ?_) (fun y₂ ↦ ?_) y <;> intro hxy
    · simp only [Fin.append_left]
      exact u₁.2 (Fin.le_def.mpr (by simpa only [Fin.le_def, Fin.val_castAdd] using hxy))
    · simp only [Fin.append_left, Fin.append_right]
      have h1 : (u₁.1 ⟨a - 1, by omega⟩ : ℕ) ≤ (u₁.1 x₁ : ℕ) :=
        u₁.2 (Fin.mk_le_mk.mpr (by have := x₁.2; omega))
      have h2 := (u₂.1 y₂).2
      exact Fin.le_def.mpr (by dsimp; omega)
    · exfalso
      have hx : a ≤ (Fin.natAdd a x₂ : ℕ) := by simp
      have hy : (Fin.castAdd b y₁ : ℕ) < a := y₁.2
      exact absurd hxy (not_le_of_gt (Fin.lt_def.mpr (by omega)))
    · simp only [Fin.append_right]
      exact Fin.mk_le_mk.mpr
        (u₂.2 (Fin.le_def.mpr (by have := Fin.le_def.mp hxy; simp at this; omega)))⟩

private lemma antitone_concat_sum {α : Type*} [AddCommMonoid α] (a b n : ℕ) (ha : 1 ≤ a)
    (f : {u : Fin (a + b) → Fin n // Antitone u} → α) :
    (∑ u : {u : Fin (a + b) → Fin n // Antitone u}, f u) =
      ∑ u₁ : {u : Fin a → Fin n // Antitone u},
        ∑ u₂ : {u : Fin b → Fin ((u₁.1 ⟨a - 1, by omega⟩ : ℕ) + 1) // Antitone u},
          f ⟨Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
              have := (u₂.1 i).2; have := (u₁.1 ⟨a - 1, by omega⟩).2; omega⟩),
            (appendAntitone ha u₁ u₂).2⟩ := by
  let T := Σ u₁ : {u : Fin a → Fin n // Antitone u},
    {u : Fin b → Fin ((u₁.1 ⟨a - 1, by omega⟩ : ℕ) + 1) // Antitone u}
  let e : {u : Fin (a + b) → Fin n // Antitone u} ≃ T :=
    { toFun := fun u ↦
        ⟨⟨fun i ↦ u.1 (Fin.castAdd b i),
          fun _ _ h ↦ u.2 (Fin.le_def.mpr (by simpa only [Fin.val_castAdd] using Fin.le_def.mp h))⟩,
         ⟨fun i ↦ ⟨(u.1 (Fin.natAdd a i) : ℕ), by
            have hle : (u.1 (Fin.natAdd a i) : ℕ) ≤
                (u.1 (Fin.castAdd b ⟨a - 1, by omega⟩) : ℕ) :=
              u.2 (Fin.le_def.mpr (by simp; omega))
            exact Nat.lt_succ_of_le hle⟩,
          fun _ _ h ↦ Fin.mk_le_mk.mpr (u.2 (Fin.le_def.mpr (by simp; omega)))⟩⟩
      invFun := fun q ↦ appendAntitone ha q.1 q.2
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦
        Fin.addCases (fun i₁ ↦ by simp [appendAntitone]) (fun i₂ ↦ by simp [appendAntitone]) i)
      right_inv := fun ⟨u₁, u₂⟩ ↦ by
        have hq : ∀ (v₁ : {u : Fin a → Fin n // Antitone u}) (hv₁ : v₁ = u₁)
            (v₂ : {u : Fin b → Fin ((v₁.1 ⟨a - 1, by omega⟩ : ℕ) + 1) // Antitone u}),
            (∀ i, (v₂.1 i : ℕ) = (u₂.1 i : ℕ)) → (⟨v₁, v₂⟩ : T) = ⟨u₁, u₂⟩ := by
          rintro _ rfl v₂ hv₂
          exact congrArg (Sigma.mk _) (Subtype.ext (funext fun i ↦ Fin.ext (hv₂ i)))
        exact hq _ (Subtype.ext (funext fun _ ↦ by simp [appendAntitone])) _
          fun _ ↦ by simp [appendAntitone] }
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  rfl

private lemma foldl_invForm_one_add_mul_sub_one (a : ℝ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    ((List.replicate m MultipleZeta.invForm).foldl (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
      (fun t : ℂ ↦ ((a : ℂ) * t + 1) ^ j - 1)) z =
      MultipleZeta.iteratedIntegral 0 z
        (polyKernel a j :: List.replicate (m - 1) MultipleZeta.invForm) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, List.replicate_succ, List.foldl_cons,
    MultipleZeta.iteratedIntegral_def]
  have h1 : MultipleZeta.pathIntStep 0 MultipleZeta.invForm
        (fun t : ℂ ↦ ((a : ℂ) * t + 1) ^ j - 1) =
      MultipleZeta.pathIntStep 0 (polyKernel a j) (fun _ ↦ 1) := by
    ext w
    rw [MultipleZeta.pathIntStep_def, MultipleZeta.pathIntStep_def]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp only [MultipleZeta.invForm_apply, polyKernel_def, one_mul, mul_one_div]
  rw [h1]

private lemma foldlStepIntegrableOn_one_add_mul_sub_one (a : ℝ) (j m : ℕ) (z : ℂ) :
    MultipleZeta.FoldlStepIntegrableOn 0 z (List.replicate m MultipleZeta.invForm)
      (fun t : ℂ ↦ ((a : ℂ) * t + 1) ^ j - 1) := fun i hi w _ ↦ by
  have htake : (List.replicate m MultipleZeta.invForm).take i =
      List.replicate i MultipleZeta.invForm := by
    rw [List.take_replicate, Nat.min_eq_left (by simp at hi; omega)]
  have hget : (List.replicate m MultipleZeta.invForm)[i]'hi = MultipleZeta.invForm :=
    List.getElem_replicate ..
  rw [htake, hget]
  cases i with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil]
    exact intervalIntegrable_polyKernel_mul a j w
  | succ i' =>
    have hfold : ∀ t : ℂ,
        ((List.replicate (i' + 1) MultipleZeta.invForm).foldl
          (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
          (fun t : ℂ ↦ ((a : ℂ) * t + 1) ^ j - 1)) t =
          ∑ u : {u : Fin (i' + 1) → Fin j // Antitone u},
            (1 / ∏ r : Fin (i' + 1), (((u.1 r : ℕ) + 1 : ℂ))) *
              (((a : ℂ) * t + 1) ^ ((u.1 (Fin.last i') : ℕ) + 1) - 1) := fun t ↦ by
      rw [foldl_invForm_one_add_mul_sub_one a j (Nat.succ_pos i') t, Nat.succ_sub_one,
        iteratedIntegral_polyKernel_complex]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hsum_int : IntervalIntegrable (fun u : ℝ ↦
        ∑ v : {v : Fin (i' + 1) → Fin j // Antitone v},
          (1 / ∏ r : Fin (i' + 1), (((v.1 r : ℕ) + 1 : ℂ))) *
            ((((a : ℂ) * (0 + (u : ℂ) * (w - 0)) + 1) ^ ((v.1 (Fin.last i') : ℕ) + 1) - 1) *
              MultipleZeta.invForm (0 + (u : ℂ) * (w - 0)) * (w - 0))) volume 0 1 :=
      intervalIntegrable_finset_sum fun v _ ↦
        (intervalIntegrable_polyKernel_mul a ((v.1 (Fin.last i') : ℕ) + 1) w).const_mul _
    refine hsum_int.congr fun u _ ↦ ?_
    rw [hfold, sum_mul, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring

private lemma complex_binomial_sum_mhtss_replicate_one (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (x y : ℝ)
    (t : ℂ) :
    (∑ k ∈ range (n + 1), (x : ℂ) ^ k * (y : ℂ) ^ (n - k) * (n.choose k : ℂ) *
        ∑ u : {u : Fin p → Fin k // Antitone u},
          t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) =
      ∑ u : {u : Fin p → Fin n // Antitone u},
        ((x : ℂ) + (y : ℂ)) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          (((x : ℂ) * t + (y : ℂ)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            (y : ℂ) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ)) := by
  let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
    Polynomial.C (x ^ k * y ^ (n - k) * (n.choose k : ℝ)) *
      ∑ u : {u : Fin p → Fin k // Antitone u},
        Polynomial.C (1 / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) *
          Polynomial.X ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)
  let PR : Polynomial ℝ := ∑ u : {u : Fin p → Fin n // Antitone u},
    Polynomial.C ((x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
        ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) *
      ((Polynomial.C x * Polynomial.X + Polynomial.C y) ^
          ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
        Polynomial.C (y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)))
  have hreal : ∀ z : ℝ, PL.eval z = PR.eval z := fun z ↦ by
    have hL : PL.eval z = ∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate p 1) z := by
      simp only [PL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine sum_congr rfl fun k _ ↦ ?_
      have hm := mhtss_replicate_one_append_eq_sum_antitone k hp 0 z
      have hrep : List.replicate (p - 1) 1 ++ [1] = List.replicate p 1 := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
        simp [List.replicate_succ']
      rw [hrep] at hm
      simp only [pow_zero, one_mul] at hm
      rw [hm]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    have hR : PR.eval z = ∑ u : {u : Fin p → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)) := by
      simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR]
    exact binomial_sum_mhtss_replicate_one_eq_cleared n hp x y z
  have hPQ : PL = PR := poly_eq_of_eval_eq_real hreal
  have hev := congrArg (Polynomial.eval₂ Complex.ofRealHom t) hPQ
  have hcoe : ∀ r : ℝ, Complex.ofRealHom r = (r : ℂ) := fun _ ↦ rfl
  simp only [PL, PR, eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
    hcoe, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add] at hev
  calc (∑ k ∈ range (n + 1), (x : ℂ) ^ k * (y : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          ∑ u : {u : Fin p → Fin k // Antitone u},
            t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ)))
      = ∑ k ∈ range (n + 1), (x : ℂ) ^ k * (y : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          ∑ u : {u : Fin p → Fin k // Antitone u},
            (1 / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) *
              t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) :=
        sum_congr rfl fun _ _ ↦ congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
    _ = ∑ u : {u : Fin p → Fin n // Antitone u},
          (((x : ℂ) + (y : ℂ)) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
            ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) *
          (((x : ℂ) * t + (y : ℂ)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            (y : ℂ) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) := hev
    _ = ∑ u : {u : Fin p → Fin n // Antitone u},
          ((x : ℂ) + (y : ℂ)) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            (((x : ℂ) * t + (y : ℂ)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
              (y : ℂ) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
            ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ)) :=
        sum_congr rfl fun _ _ ↦ by ring

end Helpers

section Theorem12

/-- Cleared-denominator polynomial form of the antitone Mneimneh-type binomial sum for
$\zeta_k^\star(\{1\}_{p-1}, m + 1; z)$: for all $x, y, z \in \mathbb{R}$,
$n, m \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 1; z)
  = \sum_{n \ge n_1 \ge \cdots \ge n_{p+m} \ge 1}
      \frac{(x + y)^{n - n_p} y^{n_p - n_{p+m}} \bigl((x z + y)^{n_{p+m}} - y^{n_{p+m}}\bigr)}
        {n_1 \cdots n_{p+m}}$. -/
theorem binomial_sum_mhtss_replicate_one_append_eq_cleared (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    (x y z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z) =
      ∑ u : {u : Fin (p + m) → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ)) := by
  cases m with
  | zero =>
    have hrep : List.replicate (p - 1) 1 ++ [0 + 1] = List.replicate p 1 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
      simp [List.replicate_succ']
    rw [hrep, binomial_sum_mhtss_replicate_one_eq_cleared n hp x y z]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
  | succ d =>
    -- Prove first for y ≠ 0 via m-fold iterated integration of the complex identity, then extend
    have hne_y : ∀ b : ℝ, b ≠ 0 →
        (∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (p - 1) 1 ++ [d + 1 + 1]) z) =
          ∑ u : {u : Fin (p + (d + 1)) → Fin n // Antitone u},
            (x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
              b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
                ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) *
              ((x * z + b) ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) /
              ∏ i : Fin (p + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ)) := fun b hb ↦ by
      apply Complex.ofReal_injective
      have hfun :
          (fun t : ℂ ↦ ∑ k ∈ range (n + 1), (x : ℂ) ^ k * (b : ℂ) ^ (n - k) * (n.choose k : ℂ) *
            ∑ u : {u : Fin p → Fin k // Antitone u},
              t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) =
          fun t : ℂ ↦ ∑ u : {u : Fin p → Fin n // Antitone u},
            (((x + b : ℝ) : ℂ) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                (b : ℂ) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
              ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) *
              ((((x / b : ℝ) : ℂ) * t + 1) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - 1) := by
        ext t
        rw [complex_binomial_sum_mhtss_replicate_one n hp x b t]
        refine sum_congr rfl fun u _ ↦ ?_
        have hlin : (x : ℂ) * t + (b : ℂ) = (b : ℂ) * (((x / b : ℝ) : ℂ) * t + 1) := by
          rw [Complex.ofReal_div]
          have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
          field_simp [hbc]
        rw [hlin, mul_pow, Complex.ofReal_add]
        ring
      have hfold_eq := congrArg (fun F : ℂ → ℂ ↦
        ((List.replicate (d + 1) MultipleZeta.invForm).foldl
          (fun h f ↦ MultipleZeta.pathIntStep 0 f h) F) (z : ℂ)) hfun
      -- Evaluate LHS of hfold_eq
      have hint_lhs : ∀ k ∈ range (n + 1), MultipleZeta.FoldlStepIntegrableOn 0 (z : ℂ)
          (List.replicate (d + 1) MultipleZeta.invForm)
          (fun t : ℂ ↦ (x : ℂ) ^ k * (b : ℂ) ^ (n - k) * (n.choose k : ℂ) *
            ∑ u : {u : Fin p → Fin k // Antitone u},
              t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
                ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) := fun k _ ↦ by
        have hrew : (fun t : ℂ ↦ (x : ℂ) ^ k * (b : ℂ) ^ (n - k) * (n.choose k : ℂ) *
              ∑ u : {u : Fin p → Fin k // Antitone u},
                t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) =
            fun t : ℂ ↦ (x : ℂ) ^ k * (b : ℂ) ^ (n - k) * (n.choose k : ℂ) *
              ∑ u : {u : Fin p → Fin k // Antitone u},
                (1 / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) *
                  t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
          ext t; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]
        exact MultipleZeta.foldlStepIntegrableOn_const_mul _
          (foldlStepIntegrableOn_sum univ fun u _ ↦
            MultipleZeta.foldlStepIntegrableOn_const_mul _
              (foldlStepIntegrableOn_inv_pow (d + 1) (u.1 ⟨p - 1, by omega⟩ : ℕ) (z : ℂ)))
      have hlhs_eval :
          ((List.replicate (d + 1) MultipleZeta.invForm).foldl
            (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
            (fun t : ℂ ↦ ∑ k ∈ range (n + 1), (x : ℂ) ^ k * (b : ℂ) ^ (n - k) * (n.choose k : ℂ) *
              ∑ u : {u : Fin p → Fin k // Antitone u},
                t ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
                  ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ)))) (z : ℂ) =
          ((∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (p - 1) 1 ++ [d + 1 + 1]) z : ℝ) : ℂ) := by
        rw [MultipleZeta.foldl_pathIntStep_sum (range (n + 1)) hint_lhs]
        simp_rw [MultipleZeta.foldl_pathIntStep_const_mul,
          foldl_invForm_mhtss_replicate_one _ hp (d + 1) z]
        push_cast
        rfl
      -- Evaluate RHS of hfold_eq
      have hrhs_eval :
          ((List.replicate (d + 1) MultipleZeta.invForm).foldl
            (fun h f ↦ MultipleZeta.pathIntStep 0 f h)
            (fun t : ℂ ↦ ∑ u : {u : Fin p → Fin n // Antitone u},
              (((x + b : ℝ) : ℂ) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                  (b : ℂ) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
                ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℂ))) *
                ((((x / b : ℝ) : ℂ) * t + 1) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - 1))) (z : ℂ) =
          ((∑ u : {u : Fin (p + (d + 1)) → Fin n // Antitone u},
              (x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
                  ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) *
                ((x * z + b) ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1) -
                  b ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) /
                ∏ i : Fin (p + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
        rw [MultipleZeta.foldl_pathIntStep_sum univ fun u _ ↦
          MultipleZeta.foldlStepIntegrableOn_const_mul _
            (foldlStepIntegrableOn_one_add_mul_sub_one (x / b)
              ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) (d + 1) (z : ℂ))]
        simp_rw [MultipleZeta.foldl_pathIntStep_const_mul,
          foldl_invForm_one_add_mul_sub_one (x / b) _ (Nat.succ_pos d) (z : ℂ),
          iteratedIntegral_one_add_mul_sub_one_eq_antitone (x / b) z _ (Nat.succ_pos d)]
        rw [antitone_concat_sum p (d + 1) n hp, Complex.ofReal_sum]
        refine sum_congr rfl fun u₁ _ ↦ ?_
        rw [Complex.ofReal_sum, Complex.ofReal_sum, mul_sum]
        refine sum_congr rfl fun u₂ _ ↦ ?_
        have hle : (u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1 ≤ (u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 :=
          (u₂.1 ⟨d, Nat.lt_succ_self d⟩).2
        have hprod : (∏ i : Fin (p + (d + 1)),
              ((((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                i : Fin n) : ℕ) + 1 : ℝ))) =
            (∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℝ))) *
              ∏ i : Fin (d + 1), (((u₂.1 i : ℕ) + 1 : ℝ)) := by
          rw [Fin.prod_univ_add]
          congr 1
          · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
          · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
        have hidx1 : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
              have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
            ⟨p - 1, by omega⟩ : Fin n) : ℕ) = (u₁.1 ⟨p - 1, by omega⟩ : ℕ) := by
          have hc : (⟨p - 1, by omega⟩ : Fin (p + (d + 1))) =
              Fin.castAdd (d + 1) ⟨p - 1, by omega⟩ := Fin.ext rfl
          rw [hc, Fin.append_left]
        have hidx2 : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
              have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
            ⟨p + (d + 1) - 1, by omega⟩ : Fin n) : ℕ) = (u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) := by
          have hc : (⟨p + (d + 1) - 1, by omega⟩ : Fin (p + (d + 1))) =
              Fin.natAdd p ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp)
          rw [hc, Fin.append_right]
        rw [hprod, hidx1, hidx2]
        have hpow_b : b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
              ((x / b * z + 1) ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) - 1) =
            b ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
                ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1)) *
              ((x * z + b) ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) -
                b ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1)) := by
          have hlin : x * z + b = b * (x / b * z + 1) := by field_simp [hb]
          have hb_pow : b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
              b ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1)) *
                b ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hlin, mul_pow, hb_pow]
          ring
        have hpow_bc := congrArg (Complex.ofReal) hpow_b
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod,
          Complex.ofReal_natCast] at hpow_bc ⊢
        calc (((x : ℂ) + (b : ℂ)) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                (b : ℂ) ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
              ∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℂ))) *
              ((((x : ℂ) / (b : ℂ) * (z : ℂ) + 1) ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) - 1) /
                ∏ i : Fin (d + 1), (((u₂.1 i : ℕ) + 1 : ℂ)))
            = ((x : ℂ) + (b : ℂ)) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                ((b : ℂ) ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
                  (((x : ℂ) / (b : ℂ) * (z : ℂ) + 1) ^
                    ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) - 1)) /
                ((∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℂ))) *
                  ∏ i : Fin (d + 1), (((u₂.1 i : ℕ) + 1 : ℂ))) := by ring
          _ = ((x : ℂ) + (b : ℂ)) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                ((b : ℂ) ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
                    ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1)) *
                  (((x : ℂ) * (z : ℂ) + (b : ℂ)) ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) -
                    (b : ℂ) ^ ((u₂.1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1))) /
                ((∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℂ))) *
                  ∏ i : Fin (d + 1), (((u₂.1 i : ℕ) + 1 : ℂ))) := by rw [hpow_bc]
          _ = _ := by ring
      rw [← hlhs_eval, hfold_eq, hrhs_eval]
    -- Extend from y ≠ 0 to all y ∈ ℝ via polynomial identity
    let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
      Polynomial.C (x ^ k * (n.choose k : ℝ) *
        mhtss k (List.replicate (p - 1) 1 ++ [d + 1 + 1]) z) * Polynomial.X ^ (n - k)
    let PR : Polynomial ℝ := ∑ u : {u : Fin (p + (d + 1)) → Fin n // Antitone u},
      Polynomial.C (1 / ∏ i : Fin (p + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ))) *
        ((Polynomial.C x + Polynomial.X) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          Polynomial.X ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) *
          ((Polynomial.C (x * z) + Polynomial.X) ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1) -
            Polynomial.X ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)))
    have hevalL : ∀ b : ℝ, PL.eval b =
        ∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
          mhtss k (List.replicate (p - 1) 1 ++ [d + 1 + 1]) z := fun b ↦ by
      simp only [PL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hevalR : ∀ b : ℝ, PR.eval b =
        ∑ u : {u : Fin (p + (d + 1)) → Fin n // Antitone u},
          (x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
              ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) *
            ((x * z + b) ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1) -
              b ^ ((u.1 ⟨p + (d + 1) - 1, by omega⟩ : ℕ) + 1)) /
            ∏ i : Fin (p + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ)) := fun b ↦ by
      simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [← hevalL y, ← hevalR y]
    exact poly_eval_eq_of_eq_on_ne_zero (fun b hb ↦ by rw [hevalL, hevalR]; exact hne_y b hb) y

/-- Antitone multiple-sum evaluation of the Mneimneh-type binomial sum for
$\zeta_k^\star(\{1\}_{p-1}, m + 1; z)$: for $x + y \ne 0$, $z \in \mathbb{R}$,
$n, m \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 1; z)
  = (x + y)^n \sum_{n \ge n_1 \ge \cdots \ge n_{p+m} \ge 1}
      \frac{(x + y)^{-n_p} y^{n_p - n_{p+m}} \bigl((x z + y)^{n_{p+m}} - y^{n_{p+m}}\bigr)}
        {n_1 \cdots n_{p+m}}$. -/
theorem binomial_sum_mhtss_replicate_one_append_eq_antitone (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {x y : ℝ} (hxy : x + y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z) =
      (x + y) ^ n * ∑ u : {u : Fin (p + m) → Fin n // Antitone u},
        (x + y) ^ (-((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℤ)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ)) := by
  rw [binomial_sum_mhtss_replicate_one_append_eq_cleared n hp m x y z, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  have hle : (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 ≤ n := (u.1 ⟨p - 1, by omega⟩).2
  have hpow : (x + y) ^ n * (x + y) ^ (-((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℤ)) =
      (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) := by
    rw [← zpow_natCast (x + y) n, ← zpow_add₀ hxy,
      show (n : ℤ) + -((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℤ) =
        ((n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) : ℕ) : ℤ) by omega,
      zpow_natCast]
  calc (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ))
      = ((x + y) ^ n * (x + y) ^ (-((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℤ))) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ)) := by rw [hpow]
    _ = _ := by ring

/-- Double Bell–Stirling evaluation of the Mneimneh-type binomial sum for
$\zeta_k^\star(\{1\}_{p-1}, m + 1; z)$: for all $x, y, z \in \mathbb{R}$ with
$x + y \ne 0$ and $y \ne 0$, $n \in \mathbb{N}_0$, $1 \le p$, and $1 \le m$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 1; z)
  = (-1)^{m+p} (x + y)^n \sum_{j=1}^n \sum_{l=1}^j \left(\frac{y}{x+y}\right)^j
      \left(\left(1 + \frac{x z}{y}\right)^l - 1\right)
      \left\{\sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!} \frac{s(j, p - i)}{j!}\right\}
      \left\{\sum_{h=0}^{m-1} (-1)^h \frac{Y_h(j)}{h!} \frac{s(l, m - h)}{l!}\right\}$. -/
theorem binomial_sum_mhtss_replicate_one_append_eq (n : ℕ) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {x y : ℝ} (hxy : x + y ≠ 0) (hy : y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z) =
      (-1 : ℝ) ^ (m + p) * (x + y) ^ n *
        ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (y / (x + y)) ^ j * ((1 + x * z / y) ^ l - 1) *
            (∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ))) *
            (∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
              ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ))) := by
  rw [binomial_sum_mhtss_replicate_one_append_eq_cleared n hp m x y z,
    antitone_concat_sum p m n hp]
  have hsplit :
      (∑ u₁ : {u : Fin p → Fin n // Antitone u},
          ∑ u₂ : {u : Fin m → Fin ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) // Antitone u},
            (x + y) ^ (n - (((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
              ⟨p - 1, by omega⟩ : Fin n) : ℕ) + 1)) *
              y ^ ((((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                ⟨p - 1, by omega⟩ : Fin n) : ℕ) + 1) -
                (((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                ⟨p + m - 1, by omega⟩ : Fin n) : ℕ) + 1)) *
              ((x * z + y) ^ (((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                ⟨p + m - 1, by omega⟩ : Fin n) : ℕ) + 1) -
                y ^ (((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                ⟨p + m - 1, by omega⟩ : Fin n) : ℕ) + 1)) /
              ∏ i : Fin (p + m), ((((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
                  have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
                i : Fin n) : ℕ) + 1 : ℝ))) =
      (x + y) ^ n * ∑ u₁ : {u : Fin p → Fin n // Antitone u},
        ((y / (x + y)) ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ∑ u₂ : {u : Fin m → Fin ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) // Antitone u},
            ((1 + x * z / y) ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) /
              ∏ i : Fin m, (((u₂.1 i : ℕ) + 1 : ℝ))) /
          ∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun u₁ _ ↦ ?_
    rw [mul_sum, sum_div, mul_sum]
    refine sum_congr rfl fun u₂ _ ↦ ?_
    have hle1 : (u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 ≤ n := (u₁.1 ⟨p - 1, by omega⟩).2
    have hle2 : (u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1 ≤ (u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 :=
      (u₂.1 ⟨m - 1, by omega⟩).2
    have hprod : (∏ i : Fin (p + m),
          ((((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
              have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
            i : Fin n) : ℕ) + 1 : ℝ))) =
        (∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℝ))) *
          ∏ i : Fin m, (((u₂.1 i : ℕ) + 1 : ℝ)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
      · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
    have hidx1 : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
          have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
        ⟨p - 1, by omega⟩ : Fin n) : ℕ) = (u₁.1 ⟨p - 1, by omega⟩ : ℕ) := by
      have hc : (⟨p - 1, by omega⟩ : Fin (p + m)) = Fin.castAdd m ⟨p - 1, by omega⟩ := Fin.ext rfl
      rw [hc, Fin.append_left]
    have hidx2 : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
          have := (u₂.1 i).2; have := (u₁.1 ⟨p - 1, by omega⟩).2; omega⟩)
        ⟨p + m - 1, by omega⟩ : Fin n) : ℕ) = (u₂.1 ⟨m - 1, by omega⟩ : ℕ) := by
      have hc : (⟨p + m - 1, by omega⟩ : Fin (p + m)) = Fin.natAdd p ⟨m - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hc, Fin.append_right]
    rw [hprod, hidx1, hidx2]
    have hnum : (x + y) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) =
        (x + y) ^ n * (y / (x + y)) ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ((1 + x * z / y) ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) := by
      have h1 : (x + y) ^ n * (y / (x + y)) ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
          (x + y) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            y ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add,
          Nat.sub_add_cancel hle1]
      have h2 : x * z + y = y * (1 + x * z / y) := by field_simp [hy]; ring
      have hy_pow : y ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
          y ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) *
            y ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hle2]
      rw [h1, h2, mul_pow, hy_pow]
      ring
    rw [hnum]
    ring
  rw [hsplit, antitone_last_weighted_eq_bell_stirling n hp
    (w := fun j ↦ (y / (x + y)) ^ j *
      ∑ u₂ : {u : Fin m → Fin j // Antitone u},
        ((1 + x * z / y) ^ ((u₂.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) /
          ∏ i : Fin m, (((u₂.1 i : ℕ) + 1 : ℝ)))]
  simp_rw [antitone_last_weighted_eq_bell_stirling _ hm
    (w := fun l ↦ (1 + x * z / y) ^ l - 1)]
  have hsign : (-1 : ℝ) ^ (p - 1) * (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m + p) := by
    rw [← pow_add, show p - 1 + (m - 1) = (m + p) - 2 by omega]
    have h2 : m + p = (m + p - 2) + 2 := by omega
    conv_rhs => rw [h2, pow_add]
    simp
  rw [← mul_assoc, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum (s := Icc 1 j), mul_sum (s := Icc 1 j), sum_mul (s := Icc 1 j),
    mul_sum (s := Icc 1 j), mul_sum (s := Icc 1 j)]
  refine sum_congr rfl fun l _ ↦ ?_
  calc (x + y) ^ n * (-1 : ℝ) ^ (p - 1) *
          ((y / (x + y)) ^ j *
              ((-1 : ℝ) ^ (m - 1) *
                (((1 + x * z / y) ^ l - 1) *
                  ∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
                    ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)))) *
            ∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)))
      = ((-1 : ℝ) ^ (p - 1) * (-1 : ℝ) ^ (m - 1)) * (x + y) ^ n *
          ((y / (x + y)) ^ j * ((1 + x * z / y) ^ l - 1) *
            (∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ))) *
            (∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
              ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)))) := by ring
    _ = _ := by rw [hsign]

end Theorem12

section Theorem13

private lemma unsignedHarmonicStar_two_block_eq_sum_antitone (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    MultipleZeta.unsignedHarmonicStar k
        (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1) =
      ∑ u : {u : Fin p → Fin k // Antitone u},
        MultipleZeta.unsignedHarmonicStar ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)
            (List.replicate (r - 1) 1) /
          (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ^ (m + 1) *
            ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) := by
  have h1 : ∀ j : ℕ, MultipleZeta.unsignedHarmonicStar j (List.replicate (r - 1) 1) =
      ∑ v : {v : Fin (r - 1) → Fin j // Antitone v},
        1 / ∏ i : Fin (r - 1), (((v.1 i : ℕ) + 1 : ℝ)) := fun j ↦ by
    rw [MultipleZeta.unsignedHarmonicStar_def]
    have hlen : (List.replicate (r - 1) 1).length = r - 1 := List.length_replicate
    let e : {v : Fin (List.replicate (r - 1) 1).length → Fin j // Antitone v} ≃
        {v : Fin (r - 1) → Fin j // Antitone v} :=
      ⟨fun v ↦ ⟨fun i ↦ v.1 (i.cast hlen.symm), fun _ _ h ↦ v.2 h⟩,
       fun v ↦ ⟨fun i ↦ v.1 (i.cast hlen), fun _ _ h ↦ v.2 h⟩,
       fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← (finCongr hlen.symm).prod_comp, prod_div_distrib, prod_const_one]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    have hget : (List.replicate (r - 1) 1)[(finCongr hlen.symm i : Fin _)] = 1 :=
      List.getElem_replicate ..
    rw [hget, pow_one]
    simp only [e, Equiv.coe_fn_symm_mk, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [MultipleZeta.unsignedHarmonicStar_def]
  let L := List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1
  have hlen : L.length = p + (r - 1) := by dsimp only [L]; simp; omega
  let e : {w : Fin L.length → Fin k // Antitone w} ≃
      {w : Fin (p + (r - 1)) → Fin k // Antitone w} :=
    ⟨fun w ↦ ⟨fun i ↦ w.1 (i.cast hlen.symm), fun _ _ h ↦ w.2 h⟩,
     fun w ↦ ⟨fun i ↦ w.1 (i.cast hlen), fun _ _ h ↦ w.2 h⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
  rw [← e.symm.sum_comp, antitone_concat_sum p (r - 1) k hp]
  refine sum_congr rfl fun u₁ _ ↦ ?_
  rw [h1, sum_div]
  refine sum_congr rfl fun u₂ _ ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_add, prod_div_distrib, prod_const_one,
    prod_div_distrib, prod_const_one]
  have hleft : (∏ i : Fin p,
        ((((e.symm (appendAntitone hp u₁ u₂)).1
            (finCongr hlen.symm (Fin.castAdd (r - 1) i)) : ℕ) : ℝ) + 1) ^
          L[(finCongr hlen.symm (Fin.castAdd (r - 1) i) : Fin _)]) =
      (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ^ (m + 1)) *
        ∏ i : Fin p, (((u₁.1 i : ℕ) + 1 : ℝ)) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simp only [Nat.add_sub_cancel]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hinit : ∀ i : Fin q,
        L[(finCongr hlen.symm (Fin.castAdd (r - 1) i.castSucc) : Fin _)] = 1 := fun i ↦ by
      have hget : L[i.1]'(by dsimp only [L]; simp; omega) = 1 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
        simp
      simpa using hget
    have hmid : L[(finCongr hlen.symm (Fin.castAdd (r - 1) (Fin.last q)) : Fin _)] = m + 2 := by
      have hget : L[q]'(by dsimp only [L]; simp) = m + 2 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      simpa using hget
    have hpref : (∏ i : Fin q,
          ((((e.symm (appendAntitone hp u₁ u₂)).1
              (finCongr hlen.symm (Fin.castAdd (r - 1) i.castSucc)) : ℕ) : ℝ) + 1) ^
            L[(finCongr hlen.symm (Fin.castAdd (r - 1) i.castSucc) : Fin _)]) =
        ∏ i : Fin q, (((u₁.1 i.castSucc : ℕ) + 1 : ℝ)) :=
      prod_congr rfl fun i _ ↦ by
        rw [hinit i, pow_one]
        simp [e, appendAntitone, Fin.append_left]
    rw [hpref, hmid]
    have hlast_val : (e.symm (appendAntitone hp u₁ u₂)).1
        (finCongr hlen.symm (Fin.castAdd (r - 1) (Fin.last q))) = u₁.1 (Fin.last q) := by
      simp [e, appendAntitone, Fin.append_left]
    rw [hlast_val, pow_succ]
    have hl : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := rfl
    rw [hl]; ring
  have hright : (∏ i : Fin (r - 1),
        ((((e.symm (appendAntitone hp u₁ u₂)).1
            (finCongr hlen.symm (Fin.natAdd p i)) : ℕ) : ℝ) + 1) ^
          L[(finCongr hlen.symm (Fin.natAdd p i) : Fin _)]) =
      ∏ i : Fin (r - 1), (((u₂.1 i : ℕ) + 1 : ℝ)) := by
    refine prod_congr rfl fun i _ ↦ ?_
    have hget : L[p + i.1]'(by dsimp only [L]; simp; omega) = 1 := by
      dsimp only [L]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    have hget' : L[(finCongr hlen.symm (Fin.natAdd p i) : Fin _)] = 1 := by simpa using hget
    rw [hget', pow_one]
    simp [e, appendAntitone, Fin.append_right]
  dsimp only [appendAntitone] at hleft hright
  rw [hleft, hright]
  ring

private lemma integral_log_one_sub_pow_div_mul_mhtss (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ z in (0 : ℝ)..1,
        Real.log (1 - z) ^ (r - 1) * (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z)) =
      (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
        MultipleZeta.unsignedHarmonicStar k
          (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1) := by
  have hcongr : (∫ z in (0 : ℝ)..1,
        Real.log (1 - z) ^ (r - 1) * (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z)) =
      ∫ z in (0 : ℝ)..1, ∑ u : {u : Fin p → Fin k // Antitone u},
        (1 / (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ^ m *
            ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)))) *
          (z ^ (u.1 ⟨p - 1, by omega⟩ : ℕ) * Real.log (1 - z) ^ (r - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [mhtss_replicate_one_append_eq_sum_antitone k hp m z, sum_div, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [pow_succ]
    field_simp [hz.1.ne']
  rw [hcongr, intervalIntegral.integral_finsetSum fun u _ ↦
    (intervalIntegrable_pow_mul_log_one_sub (u.1 ⟨p - 1, by omega⟩ : ℕ) (r - 1)).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [unsignedHarmonicStar_two_block_eq_sum_antitone k hp m hr, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  have hlem := integral_pow_mul_log_one_sub_eq
    (n := (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) (Nat.succ_pos _) (r - 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hlem
  rw [hlem, pow_succ]
  have hpos1 : ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have hpos2 : (∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  field_simp [hpos1, hpos2]

/-- Cleared-denominator polynomial form of the Mneimneh-type binomial sum for
$\zeta_k^\star(\{1\}_{p-1}, m + 2, \{1\}_{r-1})$: for all $x, y \in \mathbb{R}$,
$n, m \in \mathbb{N}_0$, $1 \le p$, and $1 \le r$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 2, \{1\}_{r-1})
  = \sum_{n \ge n_1 \ge \cdots \ge n_{p+m+r} \ge 1}
      \frac{(x + y)^{n - n_p} y^{n_p - n_{p+m+1}}
        \bigl((x + y)^{n_{p+m+1}} - (x + y)^{n_{p+m+1} - n_{p+m+r}} y^{n_{p+m+r}}\bigr)}
        {n_1 \cdots n_{p+m+r}}$. -/
theorem binomial_sum_unsignedHarmonicStar_two_block_eq_cleared (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (m : ℕ) {r : ℕ} (hr : 1 ≤ r) (x y : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k
          (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1)) =
      ∑ u : {u : Fin (p + m + r) → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          ((x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
            (x + y) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
              ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
            y ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := by
  have hne_y : ∀ b : ℝ, b ≠ 0 →
      (∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k
            (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1)) =
        ∑ u : {u : Fin (p + m + r) → Fin n // Antitone u},
          (x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
            ((x + b) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
              (x + b) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
                ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
              b ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
            ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := fun b hb ↦ by
    have hfac_ne : (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    apply mul_left_cancel₀ hfac_ne
    -- Integrate eq (489) multiplied by log^(r-1)(1 - z) / z over (0, 1)
    have hpt : ∀ z : ℝ,
        ∑ k ∈ range (n + 1), (x ^ k * b ^ (n - k) * (n.choose k : ℝ)) *
          (Real.log (1 - z) ^ (r - 1) * (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z)) =
        ∑ u : {u : Fin (p + m) → Fin n // Antitone u},
          ((x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
              b ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
            ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ))) *
          (Real.log (1 - z) ^ (r - 1) *
            ((((x / b) * z + 1) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) - 1) / z)) := fun z ↦ by
      have hbase := binomial_sum_mhtss_replicate_one_append_eq_cleared n hp m x b z
      have hmul := congrArg (fun v ↦ Real.log (1 - z) ^ (r - 1) * (v / z)) hbase
      simp only [sum_div, mul_sum] at hmul
      have hL : (∑ k ∈ range (n + 1), (x ^ k * b ^ (n - k) * (n.choose k : ℝ)) *
            (Real.log (1 - z) ^ (r - 1) * (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z))) =
          ∑ k ∈ range (n + 1), Real.log (1 - z) ^ (r - 1) *
            (x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
              mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z) :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hL, hmul]
      refine sum_congr rfl fun u _ ↦ ?_
      have hle : (u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1 ≤ (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 := by
        have hmono : (u.1 ⟨p + m - 1, by omega⟩ : ℕ) ≤ (u.1 ⟨p - 1, by omega⟩ : ℕ) :=
          u.2 (Fin.mk_le_mk.mpr (by omega))
        omega
      have hlin : x * z + b = b * ((x / b) * z + 1) := by field_simp [hb]
      have hb_pow : b ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
          b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1)) *
            b ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hlin, mul_pow, hb_pow]
      ring
    have hint_L : ∀ k ∈ range (n + 1), IntervalIntegrable (fun z : ℝ ↦
        (x ^ k * b ^ (n - k) * (n.choose k : ℝ)) *
          (Real.log (1 - z) ^ (r - 1) * (mhtss k (List.replicate (p - 1) 1 ++ [m + 1]) z / z)))
        volume 0 1 := fun k _ ↦ by
      have hsum : IntervalIntegrable (fun z : ℝ ↦ ∑ u : {u : Fin p → Fin k // Antitone u},
            (x ^ k * b ^ (n - k) * (n.choose k : ℝ) /
              (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 : ℝ) ^ m *
                ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)))) *
              (z ^ (u.1 ⟨p - 1, by omega⟩ : ℕ) * Real.log (1 - z) ^ (r - 1))) volume 0 1 :=
        intervalIntegrable_finset_sum fun u _ ↦
          (intervalIntegrable_pow_mul_log_one_sub (u.1 ⟨p - 1, by omega⟩ : ℕ) (r - 1)).const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hsum ⊢
      refine hsum.congr_fun (fun z hz ↦ ?_) measurableSet_Ioo
      rw [mhtss_replicate_one_append_eq_sum_antitone k hp m z, sum_div, mul_sum, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [pow_succ]
      field_simp [hz.1.ne']
    have hint_R : ∀ u ∈ (univ : Finset {u : Fin (p + m) → Fin n // Antitone u}),
        IntervalIntegrable (fun z : ℝ ↦
          ((x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
              b ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
            ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ))) *
          (Real.log (1 - z) ^ (r - 1) *
            ((((x / b) * z + 1) ^ ((u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1) - 1) / z)))
        volume 0 1 := fun u _ ↦ by
      let j := (u.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1
      have hpoly : IntervalIntegrable (fun z : ℝ ↦
          ∑ k ∈ range j, ∑ t ∈ range (k + 1),
            (((x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
                b ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
              ∏ i : Fin (p + m), (((u.1 i : ℕ) + 1 : ℝ))) *
              ((x / b) * (k.choose t : ℝ) * (x / b) ^ t)) *
              (z ^ t * Real.log (1 - z) ^ (r - 1))) volume 0 1 :=
        intervalIntegrable_finset_sum fun k _ ↦
          intervalIntegrable_finset_sum fun t _ ↦
            (intervalIntegrable_pow_mul_log_one_sub t (r - 1)).const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hpoly ⊢
      refine hpoly.congr_fun (fun z hz ↦ ?_) measurableSet_Ioo
      rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ hz.1.ne', mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [add_pow (x / b * z) 1 k, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [one_pow, mul_one, mul_pow]
      ring
    have hint_eq := congrArg (fun F : ℝ → ℝ ↦ ∫ z in (0 : ℝ)..1, F z) (funext hpt)
    rw [intervalIntegral.integral_finsetSum hint_L,
      intervalIntegral.integral_finsetSum hint_R] at hint_eq
    simp_rw [intervalIntegral.integral_const_mul, integral_log_one_sub_pow_div_mul_mhtss _ hp m hr,
      integral_log_one_sub_pow_div_mul_one_add_mul_sub_one_eq _ hr (x / b)] at hint_eq
    have hlhs : (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
          ∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            MultipleZeta.unsignedHarmonicStar k
              (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1) =
        ∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
          ((-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
            MultipleZeta.unsignedHarmonicStar k
              (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hint_eq, antitone_concat_sum (p + m) r n (by omega), mul_sum]
    refine sum_congr rfl fun u₁ _ ↦ ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun u₂ _ ↦ ?_
    have hle_p_pm : (u₂.1 ⟨0, by omega⟩ : ℕ) + 1 ≤ (u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 := by
      have h1 : (u₂.1 ⟨0, by omega⟩ : ℕ) + 1 ≤ (u₁.1 ⟨p + m - 1, by omega⟩ : ℕ) + 1 :=
        (u₂.1 ⟨0, by omega⟩).2
      have h2 : (u₁.1 ⟨p + m - 1, by omega⟩ : ℕ) ≤ (u₁.1 ⟨p - 1, by omega⟩ : ℕ) :=
        u₁.2 (Fin.mk_le_mk.mpr (by omega))
      omega
    have hle_0_r : (u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1 ≤ (u₂.1 ⟨0, by omega⟩ : ℕ) + 1 := by
      have h : (u₂.1 ⟨r - 1, by omega⟩ : ℕ) ≤ (u₂.1 ⟨0, by omega⟩ : ℕ) :=
        u₂.2 (Fin.mk_le_mk.mpr (Nat.zero_le (r - 1)))
      omega
    have hprod : (∏ i : Fin (p + m + r),
          ((((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
              have := (u₂.1 i).2; have := (u₁.1 ⟨p + m - 1, by omega⟩).2; omega⟩)
            i : Fin n) : ℕ) + 1 : ℝ))) =
        (∏ i : Fin (p + m), (((u₁.1 i : ℕ) + 1 : ℝ))) *
          ∏ i : Fin r, (((u₂.1 i : ℕ) + 1 : ℝ)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
      · exact prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
    have hidx_p : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
          have := (u₂.1 i).2; have := (u₁.1 ⟨p + m - 1, by omega⟩).2; omega⟩)
        ⟨p - 1, by omega⟩ : Fin n) : ℕ) = (u₁.1 ⟨p - 1, by omega⟩ : ℕ) := by
      have hc : (⟨p - 1, by omega⟩ : Fin (p + m + r)) = Fin.castAdd r ⟨p - 1, by omega⟩ :=
        Fin.ext rfl
      rw [hc, Fin.append_left]
    have hidx_pm : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
          have := (u₂.1 i).2; have := (u₁.1 ⟨p + m - 1, by omega⟩).2; omega⟩)
        ⟨p + m, by omega⟩ : Fin n) : ℕ) = (u₂.1 ⟨0, by omega⟩ : ℕ) := by
      have hc : (⟨p + m, by omega⟩ : Fin (p + m + r)) = Fin.natAdd (p + m) ⟨0, by omega⟩ :=
        Fin.ext (by simp)
      rw [hc, Fin.append_right]
    have hidx_end : ((Fin.append u₁.1 (fun i ↦ ⟨(u₂.1 i : ℕ), by
          have := (u₂.1 i).2; have := (u₁.1 ⟨p + m - 1, by omega⟩).2; omega⟩)
        ⟨p + m + r - 1, by omega⟩ : Fin n) : ℕ) = (u₂.1 ⟨r - 1, by omega⟩ : ℕ) := by
      have hc : (⟨p + m + r - 1, by omega⟩ : Fin (p + m + r)) =
          Fin.natAdd (p + m) ⟨r - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hc, Fin.append_right]
    rw [hprod, hidx_p, hidx_pm, hidx_end]
    have hxb : x / b + 1 = (x + b) / b := by field_simp [hb]
    rw [hxb]
    have hp1 : b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ((x + b) / b) ^ ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) =
        b ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1)) *
          (x + b) ^ ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hb), mul_right_comm, ← pow_add,
        Nat.sub_add_cancel hle_p_pm]
    have hp2 : b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ((x + b) / b) ^ (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1)) =
        b ^ (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1)) *
          ((x + b) ^ (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1)) *
            b ^ ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1)) := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hb)]
      have hexp : (((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1)) +
            ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1) +
            (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1)) =
          (u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1 := by omega
      calc b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
              (x + b) ^ (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1))
          = b ^ ((((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1)) +
                ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1) +
                (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1))) *
              (x + b) ^ (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1)) := by
                rw [hexp]
        _ = _ := by rw [pow_add, pow_add]; ring
    calc ((x + b) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) /
          ∏ i : Fin (p + m), (((u₁.1 i : ℕ) + 1 : ℝ))) *
          ((-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
            ((((x + b) / b) ^ ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) -
              ((x + b) / b) ^
                (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1))) /
              ∏ i : Fin r, (((u₂.1 i : ℕ) + 1 : ℝ))))
        = (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
            ((x + b) ^ (n - ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
              (b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
                  ((x + b) / b) ^ ((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) -
                b ^ ((u₁.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
                  ((x + b) / b) ^
                    (((u₂.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u₂.1 ⟨r - 1, by omega⟩ : ℕ) + 1))) /
              ((∏ i : Fin (p + m), (((u₁.1 i : ℕ) + 1 : ℝ))) *
                ∏ i : Fin r, (((u₂.1 i : ℕ) + 1 : ℝ)))) := by ring
      _ = _ := by rw [hp1, hp2]; ring
  -- Extend from y ≠ 0 to all y ∈ ℝ via polynomial identity
  let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
    Polynomial.C (x ^ k * (n.choose k : ℝ) *
      MultipleZeta.unsignedHarmonicStar k
        (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1)) *
      Polynomial.X ^ (n - k)
  let PR : Polynomial ℝ := ∑ u : {u : Fin (p + m + r) → Fin n // Antitone u},
    Polynomial.C (1 / ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ))) *
      ((Polynomial.C x + Polynomial.X) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
        Polynomial.X ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
        ((Polynomial.C x + Polynomial.X) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
          (Polynomial.C x + Polynomial.X) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
            ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
          Polynomial.X ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)))
  have hevalL : ∀ b : ℝ, PL.eval b =
      ∑ k ∈ range (n + 1), x ^ k * b ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k
          (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1) := fun b ↦ by
    simp only [PL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hevalR : ∀ b : ℝ, PR.eval b =
      ∑ u : {u : Fin (p + m + r) → Fin n // Antitone u},
        (x + b) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          b ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          ((x + b) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
            (x + b) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
              ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
            b ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := fun b ↦ by
    simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [← hevalL y, ← hevalR y]
  exact poly_eval_eq_of_eq_on_ne_zero (fun b hb ↦ by rw [hevalL, hevalR]; exact hne_y b hb) y

/-- Mneimneh-type binomial sum evaluation for $\zeta_k^\star(\{1\}_{p-1}, m + 2, \{1\}_{r-1})$:
for all $x, y \in \mathbb{R}$ with $x + y \ne 0$ and $y \ne 0$, $n, m \in \mathbb{N}_0$,
$1 \le p$, and $1 \le r$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, m + 2, \{1\}_{r-1})
  = (x + y)^n \sum_{n \ge n_1 \ge \cdots \ge n_{p+m+r} \ge 1}
      \frac{\left(\frac{y}{x+y}\right)^{n_p} \left(\frac{x+y}{y}\right)^{n_{p+m+1}}
        \left(1 - \left(\frac{y}{x+y}\right)^{n_{p+m+r}}\right)}{n_1 \cdots n_{p+m+r}}$. -/
theorem binomial_sum_unsignedHarmonicStar_two_block_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hxy : x + y ≠ 0) (hy : y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k
          (List.replicate (p - 1) 1 ++ [m + 2] ++ List.replicate (r - 1) 1)) =
      (x + y) ^ n * ∑ u : {u : Fin (p + m + r) → Fin n // Antitone u},
        (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ((x + y) / y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) *
          (1 - (y / (x + y)) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := by
  rw [binomial_sum_unsignedHarmonicStar_two_block_eq_cleared n hp m hr x y, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  have hle_n : (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 ≤ n := (u.1 ⟨p - 1, by omega⟩).2
  have hle_p : (u.1 ⟨p + m, by omega⟩ : ℕ) + 1 ≤ (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 := by
    have h : (u.1 ⟨p + m, by omega⟩ : ℕ) ≤ (u.1 ⟨p - 1, by omega⟩ : ℕ) :=
      u.2 (Fin.mk_le_mk.mpr (by omega))
    omega
  have hle_end : (u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1 ≤ (u.1 ⟨p + m, by omega⟩ : ℕ) + 1 := by
    have h : (u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) ≤ (u.1 ⟨p + m, by omega⟩ : ℕ) :=
      u.2 (Fin.mk_le_mk.mpr (by omega))
    omega
  have h1 : (x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
        ((x + y) / y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) =
      (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
        y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
        (x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) := by
    rw [div_pow, div_pow]
    have hpow_xy : (x + y) ^ n = (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
        (x + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle_n]
    have hpow_y : y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
        y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          y ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle_p]
    rw [hpow_xy, hpow_y]
    field_simp [hxy, hy]
  have h2 : (x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) *
        (1 - (y / (x + y)) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) =
      (x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
        (x + y) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
          ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
          y ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1) := by
    rw [mul_sub, mul_one, div_pow]
    congr 1
    have hpow_m : (x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) =
        (x + y) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
          ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
        (x + y) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle_end]
    rw [hpow_m]
    field_simp [hxy]
  calc (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          ((x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
            (x + y) ^ (((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) -
              ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) *
            y ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ))
      = (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          ((x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1) *
            (1 - (y / (x + y)) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1))) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := by rw [← h2]
    _ = ((x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          (x + y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          (1 - (y / (x + y)) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := by ring
    _ = ((x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) *
          ((x + y) / y) ^ ((u.1 ⟨p + m, by omega⟩ : ℕ) + 1)) *
          (1 - (y / (x + y)) ^ ((u.1 ⟨p + m + r - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (p + m + r), (((u.1 i : ℕ) + 1 : ℝ)) := by rw [← h1]
    _ = _ := by ring

end Theorem13

end Papers.arxiv_2403_17952
