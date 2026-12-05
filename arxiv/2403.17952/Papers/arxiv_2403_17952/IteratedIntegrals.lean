module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_17952.Bell
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.LogIntegrals
public import Papers.arxiv_2403_17952.Stirling

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Integrals over the Simplex (Section 3.1, Proposition 3.4)

This module formalizes Proposition 3.4 and equation
`\label{equ-MInteMhs}` of Section 3.1 of Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of
Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- Exact evaluation of
  $\int_{z > t_1 > \cdots > t_m > 0} \frac{(a t_m + 1)^j - 1}{t_1 \cdots t_m}\,dt_m\cdots dt_1$
  via `MultipleZeta.iteratedIntegral` for all $a, z \in \mathbb{R}$, and via the Lebesgue set
  integral over the open simplex `simplexSet m z` for $0 < z$, both as an antitone multiple sum
  (equation `\label{equ-MInteMhs}`) and in Bell–Stirling form (Proposition 3.4).

## Main declarations

- `Papers.arxiv_2403_17952.polyKernel`
- `Papers.arxiv_2403_17952.iteratedIntegral_one_add_mul_sub_one_eq_antitone`
- `Papers.arxiv_2403_17952.iteratedIntegral_one_add_mul_sub_one_eq`
- `Papers.arxiv_2403_17952.simplexSet`
- `Papers.arxiv_2403_17952.setIntegral_simplex_one_add_mul_sub_one_eq_antitone`
- `Papers.arxiv_2403_17952.setIntegral_simplex_one_add_mul_sub_one_eq`

## Source correspondence

- Equation `\label{equ-MInteMhs}`: `iteratedIntegral_one_add_mul_sub_one_eq_antitone`,
  `setIntegral_simplex_one_add_mul_sub_one_eq_antitone`
- Proposition 3.4: `iteratedIntegral_one_add_mul_sub_one_eq`,
  `setIntegral_simplex_one_add_mul_sub_one_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Filter Finset MeasureTheory Set
open scoped Topology

section IteratedProp34

/-- Innermost complex $1$-form $t \mapsto \frac{(a t + 1)^j - 1}{t}$. -/
noncomputable def polyKernel (a : ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  (((a : ℂ) * t + 1) ^ j - 1) / t

/-- Definitional unfolding of `polyKernel`. -/
theorem polyKernel_def (a : ℝ) (j : ℕ) (t : ℂ) :
    polyKernel a j t = (((a : ℂ) * t + 1) ^ j - 1) / t := rfl

/-- Geometric-sum factorization $(a t + 1)^j - 1 = t \sum_{k=0}^{j-1} a (a t + 1)^k$. -/
theorem one_add_mul_pow_sub_one_eq_sum {K : Type*} [CommRing K] (a : K) (j : ℕ) (t : K) :
    (a * t + 1) ^ j - 1 = t * ∑ k ∈ range j, a * (a * t + 1) ^ k := by
  have hgeom := geom_sum_mul (a * t + 1) j
  have hsub : (a * t + 1) - 1 = a * t := by ring
  rw [hsub] at hgeom
  calc (a * t + 1) ^ j - 1 = (∑ k ∈ range j, (a * t + 1) ^ k) * (a * t) := hgeom.symm
    _ = t * ∑ k ∈ range j, a * (a * t + 1) ^ k := by rw [← mul_sum]; ring

private lemma polyKernel_eq_sum_of_ne_zero (a : ℝ) (j : ℕ) {t : ℂ} (ht : t ≠ 0) :
    polyKernel a j t = ∑ k ∈ range j, (a : ℂ) * ((a : ℂ) * t + 1) ^ k := by
  rw [polyKernel_def, one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ ht]

private lemma integral_zero_one_poly_term (a : ℝ) (z : ℂ) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z) =
      (((a : ℂ) * z + 1) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℂ) := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ((a : ℂ) * ((x : ℂ) * z) + 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        ((a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (a : ℂ) * ((x : ℂ) * z) + 1) ((a : ℂ) * z) u := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z
      have hmul := (hid.const_mul (a : ℂ)).add_const (1 : ℂ)
      exact hmul.congr_deriv (by simp [Complex.ofRealCLM_apply])
    refine ((hlin.pow (k + 1)).div_const ((k + 1 : ℕ) : ℂ)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    field_simp [hk1]
  have hcont : Continuous (fun u : ℝ ↦ (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, mul_zero, zero_add,
    one_pow, sub_div]

private lemma pathIntStep_polyKernel (a : ℝ) (j : ℕ) (z : ℂ) :
    MultipleZeta.pathIntStep 0 (polyKernel a j) (fun _ ↦ 1) z =
      ∑ l ∈ Icc 1 j, (((a : ℂ) * z + 1) ^ l - 1) / (l : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [MultipleZeta.pathIntStep_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1,
        1 * polyKernel a j (0 + (u : ℂ) * (z - 0)) * (z - 0)) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          ∑ k ∈ range j, (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have huz : (u : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hz
      simp only [zero_add, sub_zero, one_mul, polyKernel_eq_sum_of_ne_zero a j huz, sum_mul]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous fun u : ℝ ↦
          (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z).intervalIntegrable 0 1]
    simp_rw [integral_zero_one_poly_term]
    refine sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ mem_Icc.mpr ⟨Nat.succ_pos k, mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun l hl ↦ ⟨l - 1, mem_range.mpr (by have := mem_Icc.mp hl; omega),
        Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
      fun _ _ ↦ rfl

/-- Interval integrability of the pullback of $((a t + 1)^j - 1) / t\,dt$ along $[0, z]$. -/
theorem intervalIntegrable_polyKernel_mul (a : ℝ) (j : ℕ) (z : ℂ) :
    IntervalIntegrable (fun u : ℝ ↦
      (((a : ℂ) * (0 + (u : ℂ) * (z - 0)) + 1) ^ j - 1) *
        MultipleZeta.invForm (0 + (u : ℂ) * (z - 0)) * (z - 0)) volume 0 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hcont : IntervalIntegrable
        (fun u : ℝ ↦ ∑ k ∈ range j, (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ∑ k ∈ range j, (a : ℂ) * ((a : ℂ) * ((u : ℂ) * z) + 1) ^ k * z).intervalIntegrable 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hcont ⊢
    refine hcont.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have huz : (u : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hz
    simp only [zero_add, sub_zero, MultipleZeta.invForm_apply, one_div,
      one_add_mul_pow_sub_one_eq_sum]
    rw [mul_comm ((u : ℂ) * z), mul_assoc (∑ k ∈ range j, _), mul_inv_cancel₀ huz, mul_one, sum_mul]

private lemma pathIntStep_invForm_one_add_pow_sub_one (a : ℝ) (j : ℕ) (z : ℂ) :
    MultipleZeta.pathIntStep 0 MultipleZeta.invForm (fun t ↦ ((a : ℂ) * t + 1) ^ j - 1) z =
      ∑ l ∈ Icc 1 j, (((a : ℂ) * z + 1) ^ l - 1) / (l : ℂ) := by
  rw [← pathIntStep_polyKernel a j z, MultipleZeta.pathIntStep_def, MultipleZeta.pathIntStep_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    simp only [MultipleZeta.invForm_apply, polyKernel_def, one_mul, mul_one_div]

private lemma antitone_split_last_sum {α : Type*} [AddCommMonoid α] (m j : ℕ)
    (f : {u : Fin (m + 1) → Fin j // Antitone u} → α) :
    (∑ u : {u : Fin (m + 1) → Fin j // Antitone u}, f u) =
      ∑ l : Fin j,
        ∑ v : {v : Fin m → Fin (j - (l : ℕ)) // Antitone v},
          f ⟨Fin.snoc (fun i ↦ ⟨(v.1 i : ℕ) + (l : ℕ), by have := (v.1 i).2; omega⟩) l, by
            intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
              intro hab
            · exact le_rfl
            · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
            · simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact Fin.mk_le_mk.mpr (by omega)
            · simp only [Fin.snoc_castSucc, Fin.mk_le_mk]
              have hv := v.2 (Fin.castSucc_le_castSucc_iff.mp hab)
              omega⟩ := by
  let T := Σ l : Fin j, {v : Fin m → Fin (j - (l : ℕ)) // Antitone v}
  let e : {u : Fin (m + 1) → Fin j // Antitone u} ≃ T :=
    { toFun := fun u ↦
        ⟨u.1 (Fin.last m),
         ⟨fun i ↦ ⟨(u.1 i.castSucc : ℕ) - (u.1 (Fin.last m) : ℕ), by
            have h1 := (u.1 i.castSucc).2
            have h2 : (u.1 (Fin.last m) : ℕ) ≤ (u.1 i.castSucc : ℕ) :=
              u.2 (Fin.le_last i.castSucc)
            omega⟩,
          fun a b hab ↦ Fin.mk_le_mk.mpr
            (Nat.sub_le_sub_right (u.2 (Fin.castSucc_le_castSucc_iff.mpr hab)) _)⟩⟩
      invFun := fun p ↦
        ⟨Fin.snoc (fun i ↦ ⟨(p.2.1 i : ℕ) + (p.1 : ℕ), by have := (p.2.1 i).2; omega⟩) p.1,
         fun a b hab ↦ by
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
            intro hab
          · exact le_rfl
          · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact Fin.le_def.mpr (by dsimp; omega)
          · simp only [Fin.snoc_castSucc, Fin.mk_le_mk]
            have hv := p.2.2 (Fin.castSucc_le_castSucc_iff.mp hab)
            omega⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by
        simp only [Fin.snoc_castSucc]
        apply Fin.ext
        have hle : (u.1 (Fin.last m) : ℕ) ≤ (u.1 i'.castSucc : ℕ) :=
          u.2 (Fin.le_last i'.castSucc)
        dsimp
        omega) i)
      right_inv := fun ⟨l, v⟩ ↦ by
        have hq : ∀ (l' : Fin j) (hl : l' = l)
            (w : {w : Fin m → Fin (j - (l' : ℕ)) // Antitone w}),
            (∀ i, (w.1 i : ℕ) = (v.1 i : ℕ)) → (⟨l', w⟩ : T) = ⟨l, v⟩ := by
          rintro _ rfl w hw
          exact congrArg (Sigma.mk _) (Subtype.ext (funext fun i ↦ Fin.ext (hw i)))
        exact hq _ (by simp) _ fun i ↦ by simp }
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  rfl

private lemma antitone_snoc_succ_sum {α : Type*} [AddCommMonoid α] (k j : ℕ)
    (f : {u : Fin (k + 2) → Fin j // Antitone u} → α) :
    (∑ u : {u : Fin (k + 2) → Fin j // Antitone u}, f u) =
      ∑ u : {u : Fin (k + 1) → Fin j // Antitone u},
        ∑ l : Fin ((u.1 (Fin.last k) : ℕ) + 1),
          f ⟨Fin.snoc u.1 ⟨l.1, by have := (u.1 (Fin.last k)).2; have := l.2; omega⟩, by
            intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
              intro hab
            · exact le_rfl
            · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
            · simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have hu : (u.1 (Fin.last k) : ℕ) ≤ (u.1 a' : ℕ) := u.2 (Fin.le_last a')
              exact Fin.le_def.mpr (by dsimp; have := l.2; omega)
            · simp only [Fin.snoc_castSucc]
              exact u.2 (Fin.castSucc_le_castSucc_iff.mp hab)⟩ := by
  let T := Σ u : {u : Fin (k + 1) → Fin j // Antitone u}, Fin ((u.1 (Fin.last k) : ℕ) + 1)
  let e : {u : Fin (k + 2) → Fin j // Antitone u} ≃ T :=
    { toFun := fun u ↦
        ⟨⟨fun i ↦ u.1 i.castSucc, fun a b hab ↦ u.2 (Fin.castSucc_le_castSucc_iff.mpr hab)⟩,
         ⟨(u.1 (Fin.last (k + 1)) : ℕ), by
           have hle : (u.1 (Fin.last (k + 1)) : ℕ) ≤ (u.1 (Fin.last k).castSucc : ℕ) :=
             u.2 (Fin.le_last (Fin.last k).castSucc)
           exact Nat.lt_succ_of_le hle⟩⟩
      invFun := fun p ↦
        ⟨Fin.snoc p.1.1 ⟨p.2.1, by have := (p.1.1 (Fin.last k)).2; have := p.2.2; omega⟩, by
          intro a b hab
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
            intro hab
          · exact le_rfl
          · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hu : (p.1.1 (Fin.last k) : ℕ) ≤ (p.1.1 a' : ℕ) := p.1.2 (Fin.le_last a')
            exact Fin.le_def.mpr (by dsimp; have := p.2.2; omega)
          · simp only [Fin.snoc_castSucc]
            exact p.1.2 (Fin.castSucc_le_castSucc_iff.mp hab)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦
        Fin.lastCases (by simp) (fun i' ↦ by simp) i)
      right_inv := fun ⟨u, l⟩ ↦ by
        refine Sigma.ext (Subtype.ext (funext fun i ↦ by simp)) ?_
        exact (Fin.heq_ext_iff (by simp)).mpr (by simp) }
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  rfl

/-- Peel off the first coordinate of a sum over antitone tuples `Fin (k + 2) → Fin j`. -/
theorem antitone_cons_succ_sum {α : Type*} [AddCommMonoid α] (k j : ℕ)
    (f : {u : Fin (k + 2) → Fin j // Antitone u} → α) :
    (∑ u : {u : Fin (k + 2) → Fin j // Antitone u}, f u) =
      ∑ head : Fin j,
        ∑ v : {v : Fin (k + 1) → Fin ((head : ℕ) + 1) // Antitone v},
          f ⟨Fin.cons head (fun i ↦ ⟨(v.1 i : ℕ), by have := (v.1 i).2; have := head.2; omega⟩), by
            intro a b hab
            revert hab
            refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
              intro hab
            · exact le_rfl
            · simp only [Fin.cons_zero, Fin.cons_succ]
              exact Fin.le_def.mpr (by dsimp; exact Nat.lt_succ_iff.mp (v.1 b').2)
            · exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
            · simp only [Fin.cons_succ]
              exact Fin.mk_le_mk.mpr (v.2 (Fin.succ_le_succ_iff.mp hab))⟩ := by
  let T := Σ head : Fin j, {v : Fin (k + 1) → Fin ((head : ℕ) + 1) // Antitone v}
  let e : {u : Fin (k + 2) → Fin j // Antitone u} ≃ T :=
    { toFun := fun u ↦
        ⟨u.1 0,
         ⟨fun i ↦ ⟨(u.1 i.succ : ℕ), Nat.lt_succ_of_le (u.2 (Fin.zero_le i.succ))⟩,
          fun a b hab ↦ Fin.mk_le_mk.mpr (u.2 (Fin.succ_le_succ_iff.mpr hab))⟩⟩
      invFun := fun p ↦
        ⟨Fin.cons p.1 (fun i ↦ ⟨(p.2.1 i : ℕ), by have := (p.2.1 i).2; have := p.1.2; omega⟩), by
          intro a b hab
          revert hab
          refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
            intro hab
          · exact le_rfl
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact Fin.le_def.mpr (by dsimp; exact Nat.lt_succ_iff.mp (p.2.1 b').2)
          · exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
          · simp only [Fin.cons_succ]
            exact Fin.mk_le_mk.mpr (p.2.2 (Fin.succ_le_succ_iff.mp hab))⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦
        Fin.cases (by simp) (fun i' ↦ by simp) i)
      right_inv := fun ⟨head, v⟩ ↦ by
        refine Sigma.ext (by simp) (heq_of_eq (Subtype.ext (funext fun i ↦ Fin.ext (by simp)))) }
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  rfl

/-- Complex iterated integral evaluation of `polyKernel a j` followed by $k$ copies of `invForm`. -/
theorem iteratedIntegral_polyKernel_complex (a : ℝ) (z : ℂ) (j k : ℕ) :
    MultipleZeta.iteratedIntegral 0 z
        (polyKernel a j :: List.replicate k MultipleZeta.invForm) =
      ∑ u : {u : Fin (k + 1) → Fin j // Antitone u},
        (((a : ℂ) * z + 1) ^ ((u.1 (Fin.last k) : ℕ) + 1) - 1) /
          ∏ i : Fin (k + 1), (((u.1 i : ℕ) + 1 : ℂ)) := by
  induction k generalizing z with
  | zero =>
    rw [List.replicate_zero, MultipleZeta.iteratedIntegral_def, List.foldl_cons, List.foldl_nil,
      pathIntStep_polyKernel]
    symm
    refine sum_bij (fun u _ ↦ (u.1 0 : ℕ) + 1)
      (fun u _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, (u.1 0).2⟩)
      (fun u₁ _ u₂ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        have hi : i = 0 := Fin.eq_zero i; subst hi; exact Nat.succ.inj h)))
      (fun l hl ↦ ⟨⟨fun _ ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩, antitone_const⟩, mem_univ _,
        Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
      fun u _ ↦ by
        simp only [Fin.last_zero, Nat.cast_add, Nat.cast_one]
        change (((a : ℂ) * z + 1) ^ ((u.1 0 : ℕ) + 1) - 1) /
          ∏ i : Fin 1, (((u.1 i : ℕ) : ℂ) + 1) = _
        rw [Fin.prod_univ_one]
  | succ k ih =>
    have hrep : polyKernel a j :: List.replicate (k + 1) MultipleZeta.invForm =
        (polyKernel a j :: List.replicate k MultipleZeta.invForm) ++ [MultipleZeta.invForm] := by
      rw [List.replicate_succ', List.cons_append]
    rw [hrep, MultipleZeta.iteratedIntegral_concat]
    have hfun : (fun w : ℂ ↦ MultipleZeta.iteratedIntegral 0 w
          (polyKernel a j :: List.replicate k MultipleZeta.invForm)) =
        fun w : ℂ ↦ ∑ u : {u : Fin (k + 1) → Fin j // Antitone u},
          (1 / ∏ i : Fin (k + 1), (((u.1 i : ℕ) + 1 : ℂ))) *
            (((a : ℂ) * w + 1) ^ ((u.1 (Fin.last k) : ℕ) + 1) - 1) := by
      ext w
      rw [ih w]
      exact sum_congr rfl fun u _ ↦ by ring
    rw [hfun, MultipleZeta.pathIntStep_sum_left]
    · simp_rw [MultipleZeta.pathIntStep_const_mul_left, pathIntStep_invForm_one_add_pow_sub_one]
      rw [antitone_snoc_succ_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [mul_sum]
      refine sum_bij (fun l hl ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have h1 := (mem_Icc.mp hl₁).1; have h2 := (mem_Icc.mp hl₂).1
          have := congrArg Fin.val h; dsimp at this; omega)
        (fun l _ ↦ ⟨(l : ℕ) + 1, mem_Icc.mpr ⟨Nat.succ_pos _, l.2⟩,
          Fin.ext (Nat.add_sub_cancel _ 1)⟩)
        fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      have hprod : ∏ i : Fin (k + 2),
            (((Fin.snoc (α := fun _ ↦ Fin j) u.1 (⟨l - 1,
                by have := (u.1 (Fin.last k)).2; have := (mem_Icc.mp hl).2; omega⟩ : Fin j)
              i : ℕ) + 1 : ℂ)) =
          (∏ i : Fin (k + 1), (((u.1 i : ℕ) + 1 : ℂ))) * (l : ℂ) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        congr 1
        exact_mod_cast Nat.sub_add_cancel hl1
      rw [hprod]
      simp only [Fin.snoc_last, Nat.sub_add_cancel hl1]
      ring
    · intro u _
      have hint := (intervalIntegrable_polyKernel_mul a ((u.1 (Fin.last k) : ℕ) + 1) z).const_mul
        (1 / ∏ i : Fin (k + 1), (((u.1 i : ℕ) + 1 : ℂ)))
      exact hint.congr fun _ _ ↦ by ring

/-- Iterated-integral antitone sum evaluation: for all $a, z \in \mathbb{R}$,
$j \in \mathbb{N}_0$, and $m \ge 1$,
$\int_{z > t_1 > \cdots > t_m > 0} \frac{(a t_m + 1)^j - 1}{t_1 \cdots t_m}\,dt_m\cdots dt_1
  = \sum_{j \ge j_1 \ge \cdots \ge j_m \ge 1} \frac{(a z + 1)^{j_m} - 1}{j_1 \cdots j_m}$. -/
theorem iteratedIntegral_one_add_mul_sub_one_eq_antitone (a z : ℝ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MultipleZeta.iteratedIntegral 0 (z : ℂ)
        (polyKernel a j :: List.replicate (m - 1) MultipleZeta.invForm) =
      ((∑ u : {u : Fin m → Fin j // Antitone u},
          ((a * z + 1) ^ ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ))) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [iteratedIntegral_polyKernel_complex, Complex.ofReal_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_natCast,
    Fin.last]

private lemma antitone_one_add_pow_sub_one_eq_bell_stirling (a z : ℝ) (j : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (∑ u : {u : Fin m → Fin j // Antitone u},
        ((a * z + 1) ^ ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) /
          ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ))) =
      (-1 : ℝ) ^ (m - 1) * ∑ l ∈ Icc 1 j, ((a * z + 1) ^ l - 1) *
        ∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
          ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [antitone_split_last_sum d j, mul_sum]
  refine sum_bij (fun l _ ↦ (l : ℕ) + 1)
    (fun l _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, l.2⟩)
    (fun a _ b _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun l hl ↦ ⟨⟨l - 1, by have := mem_Icc.mp hl; omega⟩, mem_univ _,
      Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
    fun l _ ↦ ?_
  have hsub : j - (l : ℕ) = j - ((l : ℕ) + 1) + 1 := by have := l.2; omega
  let ev : {v : Fin d → Fin (j - (l : ℕ)) // Antitone v} ≃
      {v : Fin d → Fin (j - ((l : ℕ) + 1) + 1) // Antitone v} :=
    ⟨fun v ↦ ⟨fun i ↦ (v.1 i).cast hsub, fun _ _ h ↦ v.2 h⟩,
     fun v ↦ ⟨fun i ↦ (v.1 i).cast hsub.symm, fun _ _ h ↦ v.2 h⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl),
     fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)⟩
  rw [← ev.symm.sum_comp]
  have hfactor : (∑ v : {v : Fin d → Fin (j - ((l : ℕ) + 1) + 1) // Antitone v},
        ((a * z + 1) ^ ((l : ℕ) + 1) - 1) /
          ((∏ i : Fin d, (((v.1 i : ℕ) + ((l : ℕ) + 1) : ℝ))) * (((l : ℕ) + 1 : ℝ)))) =
      (((a * z + 1) ^ ((l : ℕ) + 1) - 1) / ((l : ℕ) + 1 : ℝ)) *
        ∑ v : {v : Fin d → Fin (j - ((l : ℕ) + 1) + 1) // Antitone v},
          ∏ i : Fin d, 1 / (((v.1 i : ℕ) + ((l : ℕ) + 1) : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [prod_div_distrib, prod_const_one, div_mul_div_comm, mul_one,
      mul_comm (((l : ℕ) + 1 : ℝ))]
  have hrew :
      (∑ v : {v : Fin d → Fin (j - ((l : ℕ) + 1) + 1) // Antitone v},
        ((a * z + 1) ^
            (((Fin.snoc (α := fun _ ↦ Fin j)
              (fun i ↦ ⟨((ev.symm v).1 i : ℕ) + (l : ℕ), by
                have := ((ev.symm v).1 i).2; omega⟩) l ⟨d, Nat.lt_succ_self d⟩ : Fin j) : ℕ) + 1)
          - 1) /
          ∏ i : Fin (d + 1),
            ((((Fin.snoc (α := fun _ ↦ Fin j)
              (fun i ↦ ⟨((ev.symm v).1 i : ℕ) + (l : ℕ), by
                have := ((ev.symm v).1 i).2; omega⟩) l i : Fin j) : ℕ) + 1 : ℝ))) =
      ∑ v : {v : Fin d → Fin (j - ((l : ℕ) + 1) + 1) // Antitone v},
        ((a * z + 1) ^ ((l : ℕ) + 1) - 1) /
          ((∏ i : Fin d, (((v.1 i : ℕ) + ((l : ℕ) + 1) : ℝ))) * (((l : ℕ) + 1 : ℝ))) := by
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
    rw [hlast, Fin.snoc_last]
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, ev, Equiv.coe_fn_symm_mk, Fin.val_cast]
    push_cast
    ring
  rw [hrew, hfactor]
  have hshift := shifted_replicate_one_harmonic_star_eq (j := j) (l := (l : ℕ) + 1)
    (Nat.succ_pos _) l.2 d
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hshift
  rw [hshift]
  have hl1 : ((l : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have hfac : (((l : ℕ) + 1).factorial : ℝ) = ((l : ℕ) + 1 : ℝ) * ((l : ℕ).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hmul_sum : (((a * z + 1) ^ ((l : ℕ) + 1) - 1) / ((l : ℕ) + 1 : ℝ)) *
        ((-1 : ℝ) ^ d * ∑ h ∈ range (d + 1),
          (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
            ((Nat.stirlingFirst ((l : ℕ) + 1) (d + 1 - h) : ℝ) / ((l : ℕ).factorial : ℝ))) =
      (-1 : ℝ) ^ d * (((a * z + 1) ^ ((l : ℕ) + 1) - 1) *
        ∑ h ∈ range (d + 1), (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
          ((Nat.stirlingFirst ((l : ℕ) + 1) (d + 1 - h) : ℝ) / (((l : ℕ) + 1).factorial : ℝ))) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hfac]
    field_simp [hl1]
  exact hmul_sum

/-- Iterated-integral evaluation in Bell–Stirling form: for $a, z \in \mathbb{R}$,
$j \in \mathbb{N}_0$, and $m \ge 1$,
$\int_{z > t_1 > \cdots > t_m > 0} \frac{(a t_m + 1)^j - 1}{t_1 \cdots t_m}\,dt_m\cdots dt_1
  = (-1)^{m-1} \sum_{l=1}^j ((a z + 1)^l - 1)
      \sum_{h=0}^{m-1} (-1)^h \frac{Y_h(j)}{h!} \frac{s(l, m - h)}{l!}$. -/
theorem iteratedIntegral_one_add_mul_sub_one_eq (a z : ℝ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MultipleZeta.iteratedIntegral 0 (z : ℂ)
        (polyKernel a j :: List.replicate (m - 1) MultipleZeta.invForm) =
      (((-1 : ℝ) ^ (m - 1) * ∑ l ∈ Icc 1 j, ((a * z + 1) ^ l - 1) *
          ∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
            ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)) : ℝ) : ℂ) := by
  rw [iteratedIntegral_one_add_mul_sub_one_eq_antitone a z j hm,
    antitone_one_add_pow_sub_one_eq_bell_stirling a z j hm]

/-- Open $m$-simplex $\{t \in \mathbb{R}^m : z > t_0 > \cdots > t_{m-1} > 0\}$. -/
def simplexSet (m : ℕ) (z : ℝ) : Set (Fin m → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ (∀ i, t i < z) ∧ StrictAnti t}

/-- Membership characterization for `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {m : ℕ} {z : ℝ} {t : Fin m → ℝ} :
    t ∈ simplexSet m z ↔ (∀ i, 0 < t i) ∧ (∀ i, t i < z) ∧ StrictAnti t := Iff.rfl

private lemma isOpen_simplexSet (m : ℕ) (z : ℝ) : IsOpen (simplexSet m z) := by
  have heq : simplexSet m z =
      (⋂ i : Fin m, {t : Fin m → ℝ | 0 < t i}) ∩
      (⋂ i : Fin m, {t : Fin m → ℝ | t i < z}) ∩
      (⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {t : Fin m → ℝ | t p.1.2 < t p.1.1}) := by
    ext t
    simp only [mem_simplexSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun i j hij ↦ h3 hij⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun i j hij ↦ h3 i j hij⟩⟩
  rw [heq]
  exact ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1))

private lemma measurableSet_simplexSet (m : ℕ) (z : ℝ) : MeasurableSet (simplexSet m z) :=
  (isOpen_simplexSet m z).measurableSet

private lemma simplexSet_succ_equiv_iff (m : ℕ) (z : ℝ) (p : ℝ × (Fin (m + 1) → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).symm p ∈ simplexSet (m + 2) z ↔
      p.1 ∈ Set.Ioo 0 z ∧ p.2 ∈ simplexSet (m + 1) p.1 := by
  have hcons : ∀ i : Fin (m + 2),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).symm p) i =
        Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 i := fun i ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp
  simp only [mem_simplexSet_iff, hcons, Set.mem_Ioo]
  constructor
  · rintro ⟨hpos, hlt, hanti⟩
    refine ⟨⟨hpos 0, hlt 0⟩, fun i ↦ hpos i.succ, fun i ↦ hanti (Fin.succ_pos i),
      fun a b hab ↦ hanti (Fin.succ_lt_succ_iff.mpr hab)⟩
  · rintro ⟨⟨hx0, hxz⟩, hpos, hlt, hanti⟩
    refine ⟨Fin.cases hx0 hpos, Fin.cases hxz fun i ↦ (hlt i).trans hxz, fun a b hab ↦ ?_⟩
    revert hab
    refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
    · exact (lt_irrefl _ hab).elim
    · simpa using hlt b'
    · exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    · simpa using hanti (Fin.succ_lt_succ_iff.mp hab)

private lemma lintegral_simplex_inv_prefix (d : ℕ) :
    ∀ {z : ℝ}, 0 < z →
      (∫⁻ t in simplexSet (d + 1) z,
        ENNReal.ofReal (1 / ∏ i : Fin d, t i.castSucc)) = ENNReal.ofReal z := by
  induction d with
  | zero =>
    intro z hz
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e.symm ⁻¹' simplexSet 1 z = Set.Ioo 0 z := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo, e, MeasurableEquiv.funUnique_symm_apply]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1 0, h2 0⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun _ ↦ h1, fun _ ↦ h2, fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩
    have h1 := hmp.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun t : Fin 1 → ℝ ↦ ENNReal.ofReal (1 / ∏ i : Fin 0, t i.castSucc)) (simplexSet 1 z)
    rw [hpre] at h1
    refine h1.symm.trans ?_
    simp [Real.volume_Ioo]
  | succ d ih =>
    intro z hz
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0
    have h1 := hmp.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun t : Fin (d + 2) → ℝ ↦ ENNReal.ofReal (1 / ∏ i : Fin (d + 1), t i.castSucc))
      (simplexSet (d + 2) z)
    refine h1.symm.trans ?_
    rw [← lintegral_indicator (e.symm.measurable (measurableSet_simplexSet (d + 2) z)),
      show (volume : Measure (ℝ × (Fin (d + 1) → ℝ))) = volume.prod volume from rfl,
      lintegral_prod]
    · have hinner : ∀ x : ℝ,
          (∫⁻ y : Fin (d + 1) → ℝ,
            (e.symm ⁻¹' simplexSet (d + 2) z).indicator
              (fun p ↦ ENNReal.ofReal (1 / ∏ i : Fin (d + 1), (e.symm p) i.castSucc)) (x, y)) =
          (Set.Ioo 0 z).indicator (fun _ ↦ 1) x := fun x ↦ by
        by_cases hx : x ∈ Set.Ioo 0 z
        · rw [indicator_of_mem hx]
          have hx0 : 0 < x := hx.1
          have hslice : ∀ y : Fin (d + 1) → ℝ,
              (e.symm ⁻¹' simplexSet (d + 2) z).indicator
                (fun p ↦ ENNReal.ofReal (1 / ∏ i : Fin (d + 1), (e.symm p) i.castSucc)) (x, y) =
              (simplexSet (d + 1) x).indicator
                (fun y ↦ ENNReal.ofReal (1 / x) *
                  ENNReal.ofReal (1 / ∏ i : Fin d, y i.castSucc)) y := fun y ↦ by
            by_cases hy : y ∈ simplexSet (d + 1) x
            · have hmem : (x, y) ∈ e.symm ⁻¹' simplexSet (d + 2) z :=
                (simplexSet_succ_equiv_iff d z (x, y)).mpr ⟨hx, hy⟩
              rw [indicator_of_mem hmem, indicator_of_mem hy]
              have hprod : ∏ i : Fin (d + 1), (e.symm (x, y)) i.castSucc =
                  x * ∏ i : Fin d, y i.castSucc := by
                rw [Fin.prod_univ_succ]
                simp only [e, Fin.castSucc_zero, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv_apply, Fin.insertNth_zero, Fin.cons_zero, Fin.castSucc_succ,
                  Fin.cons_succ, cast_eq]
              rw [hprod, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
            · have hnot : (x, y) ∉ e.symm ⁻¹' simplexSet (d + 2) z := fun hm ↦
                hy ((simplexSet_succ_equiv_iff d z (x, y)).mp hm).2
              rw [indicator_of_notMem hnot, indicator_of_notMem hy]
          simp_rw [hslice]
          rw [lintegral_indicator (measurableSet_simplexSet (d + 1) x),
            lintegral_const_mul _ (by fun_prop), ih hx0, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel hx0.ne', ENNReal.ofReal_one]
        · rw [indicator_of_notMem hx]
          have hzero : ∀ y : Fin (d + 1) → ℝ,
              (e.symm ⁻¹' simplexSet (d + 2) z).indicator
                (fun p ↦ ENNReal.ofReal (1 / ∏ i : Fin (d + 1), (e.symm p) i.castSucc)) (x, y) =
              0 := fun y ↦ by
            have hnot : (x, y) ∉ e.symm ⁻¹' simplexSet (d + 2) z := fun hm ↦
              hx ((simplexSet_succ_equiv_iff d z (x, y)).mp hm).1
            exact indicator_of_notMem hnot _
          simp_rw [hzero]
          simp
      have hinner' : (fun x : ℝ ↦ ∫⁻ y : Fin (d + 1) → ℝ,
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm ⁻¹'
                simplexSet (d + 2) z).indicator
              (fun p ↦ ENNReal.ofReal (1 / ∏ i : Fin (d + 1),
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm p i.castSucc))
              (x, y)) =
          (Set.Ioo 0 z).indicator (fun _ ↦ 1) := funext hinner
      rw [hinner', lintegral_indicator measurableSet_Ioo]
      simp [Real.volume_Ioo]
    · exact ((by fun_prop : Measurable fun p : ℝ × (Fin (d + 1) → ℝ) ↦
        ENNReal.ofReal (1 / ∏ i : Fin (d + 1), (e.symm p) i.castSucc)).indicator
        (e.symm.measurable (measurableSet_simplexSet (d + 2) z))).aemeasurable

/-- Real one-variable kernel integral $\int_0^z \frac{(a t + 1)^j - 1}{t}\,dt =
\sum_{l=1}^j \frac{(a z + 1)^l - 1}{l}$ for $0 \le z$. -/
theorem integral_real_polyKernel (a : ℝ) (j : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ t in (0 : ℝ)..z, ((a * t + 1) ^ j - 1) / t) =
      ∑ l ∈ Icc 1 j, ((a * z + 1) ^ l - 1) / (l : ℝ) := by
  have hcongr : (∫ t in (0 : ℝ)..z, ((a * t + 1) ^ j - 1) / t) =
      ∫ t in (0 : ℝ)..z, ∑ k ∈ range j, a * (a * t + 1) ^ k := by
    rw [intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hz,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ ht.1.ne']
  rw [hcongr, intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦ a * (a * t + 1) ^ k).intervalIntegrable 0 z]
  have hterm : ∀ k ∈ range j,
      (∫ t in (0 : ℝ)..z, a * (a * t + 1) ^ k) = ((a * z + 1) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) :=
    fun k _ ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) z,
          HasDerivAt (fun x : ℝ ↦ (a * x + 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
            (a * (a * t + 1) ^ k) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ a * x + 1) a t := by
          simpa using ((hasDerivAt_id t).const_mul a).add_const 1
        refine ((hlin.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; field_simp [hk1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ a * (a * t + 1) ^ k).intervalIntegrable 0 z)]
      simp [sub_div]
  rw [sum_congr rfl hterm]
  refine sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ mem_Icc.mpr ⟨Nat.succ_pos k, mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun l hl ↦ ⟨l - 1, mem_range.mpr (by have := mem_Icc.mp hl; omega),
      Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
    fun _ _ ↦ rfl

private lemma integrableOn_simplex_kernel (a : ℝ) (j d : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn
      (fun t : Fin (d + 1) → ℝ ↦
        ((a * t (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), t i)
      (simplexSet (d + 1) z) := by
  let M : ℝ := ∑ k ∈ range j, |a| * (|a| * z + 1) ^ k
  have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ by positivity
  refine ⟨(by fun_prop : Measurable fun t : Fin (d + 1) → ℝ ↦
      ((a * t (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), t i).aestronglyMeasurable, ?_⟩
  have hle : ∀ t ∈ simplexSet (d + 1) z,
      ‖((a * t (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), t i‖ₑ ≤
        ENNReal.ofReal M * ENNReal.ofReal (1 / ∏ i : Fin d, t i.castSucc) := fun t ht ↦ by
    have hprod : ∏ i : Fin (d + 1), t i = (∏ i : Fin d, t i.castSucc) * t (Fin.last d) :=
      Fin.prod_univ_castSucc t
    have hlast_pos : 0 < t (Fin.last d) := ht.1 (Fin.last d)
    have hlast_lt : t (Fin.last d) < z := ht.2.1 (Fin.last d)
    have hpref_pos : 0 < ∏ i : Fin d, t i.castSucc := prod_pos fun i _ ↦ ht.1 i.castSucc
    rw [hprod, one_add_mul_pow_sub_one_eq_sum, mul_comm (∏ i : Fin d, t i.castSucc),
      mul_div_mul_left _ _ hlast_pos.ne', Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_div, abs_of_pos hpref_pos, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hpref_pos.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (abs_nonneg a)
    calc |a * t (Fin.last d) + 1| ≤ |a * t (Fin.last d)| + |1| := abs_add_le _ _
      _ = |a| * t (Fin.last d) + 1 := by rw [abs_mul, abs_of_pos hlast_pos, abs_one]
      _ ≤ |a| * z + 1 := by nlinarith [abs_nonneg a]
  have hmeas_rhs : AEMeasurable
      (fun t : Fin (d + 1) → ℝ ↦
        ENNReal.ofReal M * ENNReal.ofReal (1 / ∏ i : Fin d, t i.castSucc))
      (volume.restrict (simplexSet (d + 1) z)) :=
    (by fun_prop : Measurable fun t : Fin (d + 1) → ℝ ↦
      ENNReal.ofReal M * ENNReal.ofReal (1 / ∏ i : Fin d, t i.castSucc)).aemeasurable
  calc ∫⁻ t in simplexSet (d + 1) z,
          ‖((a * t (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), t i‖ₑ
      ≤ ∫⁻ t in simplexSet (d + 1) z,
          ENNReal.ofReal M * ENNReal.ofReal (1 / ∏ i : Fin d, t i.castSucc) :=
        setLIntegral_mono_ae hmeas_rhs (Eventually.of_forall hle)
    _ = ENNReal.ofReal M * ENNReal.ofReal z := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_simplex_inv_prefix d hz]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma setIntegral_simplex_one_add_mul_sub_one_eq_antitone_aux (a : ℝ) (j d : ℕ) :
    ∀ {z : ℝ}, 0 < z →
      (∫ t in simplexSet (d + 1) z, ((a * t (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), t i) =
        ∑ u : {u : Fin (d + 1) → Fin j // Antitone u},
          ((a * z + 1) ^ ((u.1 (Fin.last d) : ℕ) + 1) - 1) /
            ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by
  induction d with
  | zero =>
    intro z hz
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e.symm ⁻¹' simplexSet 1 z = Set.Ioo 0 z := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo, e, MeasurableEquiv.funUnique_symm_apply]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h1, h2⟩ ↦
        ⟨fun _ ↦ h1, fun _ ↦ h2, fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩⟩
    have h1 := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun t : Fin 1 → ℝ ↦ ((a * t 0 + 1) ^ j - 1) / ∏ i : Fin 1, t i) (simplexSet 1 z)
    rw [hpre] at h1
    refine h1.symm.trans ?_
    simp only [MeasurableEquiv.funUnique_symm_apply, Fin.prod_univ_one]
    have hfun : (fun x : ℝ ↦ ((a * uniqueElim (α := fun _ : Fin 1 ↦ ℝ) x 0 + 1) ^ j - 1) /
          uniqueElim (α := fun _ : Fin 1 ↦ ℝ) x 0) =
        fun x : ℝ ↦ ((a * x + 1) ^ j - 1) / x := by
      ext x; simp [uniqueElim]
    rw [hfun, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
      integral_real_polyKernel a j hz.le]
    symm
    refine sum_bij (fun u _ ↦ (u.1 0 : ℕ) + 1)
      (fun u _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, (u.1 0).2⟩)
      (fun u₁ _ u₂ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        have hi : i = 0 := Fin.eq_zero i; subst hi; exact Nat.succ.inj h)))
      (fun l hl ↦ ⟨⟨fun _ ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩, antitone_const⟩, mem_univ _,
        Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
      fun u _ ↦ by
        change ((a * z + 1) ^ ((u.1 0 : ℕ) + 1) - 1) /
          ∏ i : Fin 1, (((u.1 i : ℕ) + 1 : ℝ)) = _
        rw [Fin.prod_univ_one]
        simp only [Nat.cast_add, Nat.cast_one]
  | succ d ih =>
    intro z hz
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0
    have h1 := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun t : Fin (d + 2) → ℝ ↦ ((a * t (Fin.last (d + 1)) + 1) ^ j - 1) / ∏ i : Fin (d + 2), t i)
      (simplexSet (d + 2) z)
    have hint_orig := integrableOn_simplex_kernel a j (d + 1) hz
    have hint_pull : Integrable
        ((e.symm ⁻¹' simplexSet (d + 2) z).indicator
          (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
            ((a * (e.symm p) (Fin.last (d + 1)) + 1) ^ j - 1) /
              ∏ i : Fin (d + 2), (e.symm p) i)) := by
      rw [integrable_indicator_iff (e.symm.measurable (measurableSet_simplexSet (d + 2) z))]
      exact (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hint_orig
    refine h1.symm.trans ?_
    rw [← integral_indicator (e.symm.measurable (measurableSet_simplexSet (d + 2) z)),
      show (volume : Measure (ℝ × (Fin (d + 1) → ℝ))) = volume.prod volume from rfl,
      integral_prod _ hint_pull]
    have hinner : ∀ x : ℝ,
        (∫ y : Fin (d + 1) → ℝ,
          (e.symm ⁻¹' simplexSet (d + 2) z).indicator
            (fun p ↦ ((a * (e.symm p) (Fin.last (d + 1)) + 1) ^ j - 1) /
              ∏ i : Fin (d + 2), (e.symm p) i) (x, y)) =
        (Set.Ioo 0 z).indicator (fun x ↦ (1 / x) *
          ∑ u : {u : Fin (d + 1) → Fin j // Antitone u},
            ((a * x + 1) ^ ((u.1 (Fin.last d) : ℕ) + 1) - 1) /
              ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) x := fun x ↦ by
      by_cases hx : x ∈ Set.Ioo 0 z
      · rw [indicator_of_mem hx]
        have hslice : ∀ y : Fin (d + 1) → ℝ,
            (e.symm ⁻¹' simplexSet (d + 2) z).indicator
              (fun p ↦ ((a * (e.symm p) (Fin.last (d + 1)) + 1) ^ j - 1) /
                ∏ i : Fin (d + 2), (e.symm p) i) (x, y) =
            (simplexSet (d + 1) x).indicator
              (fun y ↦ (1 / x) *
                (((a * y (Fin.last d) + 1) ^ j - 1) / ∏ i : Fin (d + 1), y i)) y :=
          fun y ↦ by
            by_cases hy : y ∈ simplexSet (d + 1) x
            · have hmem : (x, y) ∈ e.symm ⁻¹' simplexSet (d + 2) z :=
                (simplexSet_succ_equiv_iff d z (x, y)).mpr ⟨hx, hy⟩
              rw [indicator_of_mem hmem, indicator_of_mem hy]
              have hprod : ∏ i : Fin (d + 2), (e.symm (x, y)) i = x * ∏ i : Fin (d + 1), y i := by
                rw [Fin.prod_univ_succ]
                simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                  Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
              have hlast_eq : (e.symm (x, y)) (Fin.last (d + 1)) = y (Fin.last d) := by
                simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                  Fin.insertNth_zero]
                rfl
              rw [hprod, hlast_eq]; ring
            · have hnot : (x, y) ∉ e.symm ⁻¹' simplexSet (d + 2) z := fun hm ↦
                hy ((simplexSet_succ_equiv_iff d z (x, y)).mp hm).2
              rw [indicator_of_notMem hnot, indicator_of_notMem hy]
        simp_rw [hslice]
        rw [integral_indicator (measurableSet_simplexSet (d + 1) x), integral_const_mul, ih hx.1]
      · rw [indicator_of_notMem hx]
        have hzero : ∀ y : Fin (d + 1) → ℝ,
            (e.symm ⁻¹' simplexSet (d + 2) z).indicator
              (fun p ↦ ((a * (e.symm p) (Fin.last (d + 1)) + 1) ^ j - 1) /
                ∏ i : Fin (d + 2), (e.symm p) i) (x, y) = 0 := fun y ↦ by
          have hnot : (x, y) ∉ e.symm ⁻¹' simplexSet (d + 2) z := fun hm ↦
            hx ((simplexSet_succ_equiv_iff d z (x, y)).mp hm).1
          exact indicator_of_notMem hnot _
        simp_rw [hzero]
        simp
    have hinner' : (fun x : ℝ ↦ ∫ y : Fin (d + 1) → ℝ,
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm ⁻¹'
              simplexSet (d + 2) z).indicator
            (fun p ↦ ((a * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm p
                (Fin.last (d + 1)) + 1) ^ j - 1) /
              ∏ i : Fin (d + 2),
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm p i) (x, y)) =
        (Set.Ioo 0 z).indicator (fun x ↦ (1 / x) *
          ∑ u : {u : Fin (d + 1) → Fin j // Antitone u},
            ((a * x + 1) ^ ((u.1 (Fin.last d) : ℕ) + 1) - 1) /
              ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) := funext hinner
    rw [hinner', integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.le]
    have hsum_rew : (fun x : ℝ ↦ (1 / x) *
          ∑ u : {u : Fin (d + 1) → Fin j // Antitone u},
            ((a * x + 1) ^ ((u.1 (Fin.last d) : ℕ) + 1) - 1) /
              ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) =
        fun x : ℝ ↦ ∑ u : {u : Fin (d + 1) → Fin j // Antitone u},
          (1 / ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
            (((a * x + 1) ^ ((u.1 (Fin.last d) : ℕ) + 1) - 1) / x) := by
      ext x; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_rew, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_real_polyKernel a _ hz.le]
      rw [antitone_snoc_succ_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [mul_sum]
      refine sum_bij (fun l hl ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have h1 := (mem_Icc.mp hl₁).1; have h2 := (mem_Icc.mp hl₂).1
          have := congrArg Fin.val h; dsimp at this; omega)
        (fun l _ ↦ ⟨(l : ℕ) + 1, mem_Icc.mpr ⟨Nat.succ_pos _, l.2⟩,
          Fin.ext (Nat.add_sub_cancel _ 1)⟩)
        fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      have hprod : ∏ i : Fin (d + 2),
            (((Fin.snoc (α := fun _ ↦ Fin j) u.1 (⟨l - 1,
                by have := (u.1 (Fin.last d)).2; have := (mem_Icc.mp hl).2; omega⟩ : Fin j)
              i : ℕ) + 1 : ℝ)) =
          (∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) * (l : ℝ) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        congr 1
        exact_mod_cast Nat.sub_add_cancel hl1
      rw [hprod]
      simp only [Fin.snoc_last, Nat.sub_add_cancel hl1]
      ring
    · intro u _
      have hcont : IntervalIntegrable
          (fun x : ℝ ↦ (1 / ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
            ∑ k ∈ range ((u.1 (Fin.last d) : ℕ) + 1), a * (a * x + 1) ^ k)
          volume 0 z :=
        (by fun_prop : Continuous fun x : ℝ ↦
          (1 / ∏ i : Fin (d + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
            ∑ k ∈ range ((u.1 (Fin.last d) : ℕ) + 1),
              a * (a * x + 1) ^ k).intervalIntegrable 0 z
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz.le] at hcont ⊢
      refine hcont.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ hx.1.ne']

/-- Lebesgue simplex-integral evaluation as an antitone sum: for $a \in \mathbb{R}$,
$0 < z$, $j \in \mathbb{N}_0$, and $m \ge 1$,
$\int_{z > t_1 > \cdots > t_m > 0} \frac{(a t_m + 1)^j - 1}{t_1 \cdots t_m}\,dt_m\cdots dt_1
  = \sum_{j \ge j_1 \ge \cdots \ge j_m \ge 1} \frac{(a z + 1)^{j_m} - 1}{j_1 \cdots j_m}$. -/
theorem setIntegral_simplex_one_add_mul_sub_one_eq_antitone (a : ℝ) {z : ℝ} (hz : 0 < z) (j : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in simplexSet m z, ((a * t ⟨m - 1, by omega⟩ + 1) ^ j - 1) / ∏ i : Fin m, t i) =
      ∑ u : {u : Fin m → Fin j // Antitone u},
        ((a * z + 1) ^ ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1) - 1) /
          ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact setIntegral_simplex_one_add_mul_sub_one_eq_antitone_aux a j d hz

/-- Lebesgue simplex-integral evaluation in Bell–Stirling form: for $a \in \mathbb{R}$,
$0 < z$, $j \in \mathbb{N}_0$, and $m \ge 1$,
$\int_{z > t_1 > \cdots > t_m > 0} \frac{(a t_m + 1)^j - 1}{t_1 \cdots t_m}\,dt_m\cdots dt_1
  = (-1)^{m-1} \sum_{l=1}^j ((a z + 1)^l - 1)
      \sum_{h=0}^{m-1} (-1)^h \frac{Y_h(j)}{h!} \frac{s(l, m - h)}{l!}$. -/
theorem setIntegral_simplex_one_add_mul_sub_one_eq (a : ℝ) {z : ℝ} (hz : 0 < z) (j : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (∫ t in simplexSet m z, ((a * t ⟨m - 1, by omega⟩ + 1) ^ j - 1) / ∏ i : Fin m, t i) =
      (-1 : ℝ) ^ (m - 1) * ∑ l ∈ Icc 1 j, ((a * z + 1) ^ l - 1) *
        ∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
          ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)) := by
  rw [setIntegral_simplex_one_add_mul_sub_one_eq_antitone a hz j hm,
    antitone_one_add_pow_sub_one_eq_bell_stirling a z j hm]

end IteratedProp34

end Papers.arxiv_2403_17952
