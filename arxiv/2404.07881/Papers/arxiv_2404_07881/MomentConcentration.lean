module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.ClassificationBase

/-!
# Multilinear Hölder and Even Moment Bounds for Diagram Expressions

Proves elementary multilinear Cauchy-Schwarz / Hölder inequalities for $2^m$-th moments and
uniform even-moment bounds for `VectorDiagramEqInf`, `ScalarDiagramEqInf`,
`IsOrderAtMostOneVectorExpr`, and `IsOrderAtMostOneScalarExpr`. Used by `Classification.lean`
and `GFOMStateEvolution.lean`.
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Polynomial

/-! ### Section 1: Elementary Multilinear Cauchy-Schwarz / Hölder for $2^m$-th Moments -/

theorem abs_list_sum_pow_le (L : List ℝ) (p : ℕ) (hp : 1 ≤ p) :
    |L.sum| ^ p ≤ (L.length : ℝ) ^ p * (L.map (fun x ↦ |x| ^ p)).sum := by
  induction L with
  | nil => simp [zero_pow (by omega : p ≠ 0)]
  | cons x xs _ =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
    let M : ℝ := (x :: xs).foldr (fun a b ↦ max |a| b) 0
    have hle_M : ∀ y ∈ (x :: xs), |y| ≤ M := by
      dsimp only [M]
      have : ∀ (l : List ℝ) (y : ℝ), y ∈ l → |y| ≤ l.foldr (fun a b ↦ max |a| b) 0 := by
        intro l; induction l with
        | nil => intro y hy; cases hy
        | cons a tl ih =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | htl
          · exact le_max_left _ _
          · exact le_trans (ih y htl) (le_max_right _ _)
      exact this (x :: xs)
    have hM_mem : ∃ y ∈ (x :: xs), |y| = M := by
      dsimp only [M]
      have : ∀ (l : List ℝ), l ≠ [] → ∃ y ∈ l, |y| = l.foldr (fun a b ↦ max |a| b) 0 := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a tl ih =>
          intro _
          cases tl with
          | nil =>
            refine ⟨a, List.mem_cons_self, ?_⟩
            simp
          | cons b tl' =>
            obtain ⟨y, hy, hyEq⟩ := ih (List.cons_ne_nil b tl')
            rcases le_total |a| ((b :: tl').foldr (fun a b ↦ max |a| b) 0) with hle | hge
            · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
              change |y| = max |a| ((b :: tl').foldr (fun a b ↦ max |a| b) 0)
              rw [max_eq_right hle, hyEq]
            · refine ⟨a, List.mem_cons_self, ?_⟩
              change |a| = max |a| ((b :: tl').foldr (fun a b ↦ max |a| b) 0)
              rw [max_eq_left hge]
      exact this (x :: xs) hne
    have hsum_le : |(x :: xs).sum| ≤ ((x :: xs).length : ℝ) * M := by
      have : ∀ l : List ℝ, (∀ y ∈ l, |y| ≤ M) → |l.sum| ≤ (l.length : ℝ) * M := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hl
          calc |a + tl.sum| ≤ |a| + |tl.sum| := abs_add_le _ _
            _ ≤ M + (tl.length : ℝ) * M := add_le_add (hl a List.mem_cons_self)
                (ih fun y hy ↦ hl y (List.mem_cons_of_mem a hy))
            _ = ((a :: tl).length : ℝ) * M := by simp; ring
      exact this (x :: xs) hle_M
    have hpow_le : |(x :: xs).sum| ^ p ≤ ((x :: xs).length : ℝ) ^ p * M ^ p := by
      calc |(x :: xs).sum| ^ p ≤ (((x :: xs).length : ℝ) * M) ^ p :=
            pow_le_pow_left₀ (abs_nonneg _) hsum_le p
        _ = ((x :: xs).length : ℝ) ^ p * M ^ p := mul_pow _ _ p
    have hM_le_sum : M ^ p ≤ ((x :: xs).map (fun y ↦ |y| ^ p)).sum := by
      obtain ⟨y, hy, hyEq⟩ := hM_mem
      rw [← hyEq]
      have hnn : ∀ z ∈ (x :: xs).map (fun a ↦ |a| ^ p), (0 : ℝ) ≤ z := by
        intro z hz; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; positivity
      exact List.single_le_sum hnn (|y| ^ p) (List.mem_map_of_mem hy)
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hM_le_sum (by positivity))

theorem cauchy_schwarz_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hF : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hG : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hsq : (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
    have hquad : ∀ t : ℝ,
        0 ≤ t ^ 2 * (∫ ω, f ω ^ 2 ∂P) + 2 * t * (∫ ω, f ω * g ω ∂P) + (∫ ω, g ω ^ 2 ∂P) := by
      intro t
      have h0 : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hexp : (fun ω ↦ (t * f ω + g ω) ^ 2) =
          fun ω ↦ (t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) + g ω ^ 2 := by
        funext ω; ring
      have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) P :=
        (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
      rw [hexp, integral_add h12 hg2,
        integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at h0
      linarith
    by_cases hF0 : ∫ ω, f ω ^ 2 ∂P = 0
    · by_contra hlt
      push Not at hlt
      rw [hF0, zero_mul] at hlt
      have hne : ∫ ω, f ω * g ω ∂P ≠ 0 := fun h ↦ by simp [h] at hlt
      have hq := hquad (-(∫ ω, g ω ^ 2 ∂P + 1) / (2 * ∫ ω, f ω * g ω ∂P))
      rw [hF0, mul_zero, zero_add] at hq
      have hcancel : 2 * (-(∫ ω, g ω ^ 2 ∂P + 1) / (2 * ∫ ω, f ω * g ω ∂P)) *
          (∫ ω, f ω * g ω ∂P) = -(∫ ω, g ω ^ 2 ∂P + 1) := by field_simp
      linarith
    · have hq := hquad (-(∫ ω, f ω * g ω ∂P) / (∫ ω, f ω ^ 2 ∂P))
      have hq' : 0 ≤ (∫ ω, f ω ^ 2 ∂P) *
          ((-(∫ ω, f ω * g ω ∂P) / (∫ ω, f ω ^ 2 ∂P)) ^ 2 * (∫ ω, f ω ^ 2 ∂P) +
            2 * (-(∫ ω, f ω * g ω ∂P) / (∫ ω, f ω ^ 2 ∂P)) * (∫ ω, f ω * g ω ∂P) +
            (∫ ω, g ω ^ 2 ∂P)) := mul_nonneg hF hq
      have hsimp : (∫ ω, f ω ^ 2 ∂P) *
          ((-(∫ ω, f ω * g ω ∂P) / (∫ ω, f ω ^ 2 ∂P)) ^ 2 * (∫ ω, f ω ^ 2 ∂P) +
            2 * (-(∫ ω, f ω * g ω ∂P) / (∫ ω, f ω ^ 2 ∂P)) * (∫ ω, f ω * g ω ∂P) +
            (∫ ω, g ω ^ 2 ∂P)) =
          (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) - (∫ ω, f ω * g ω ∂P) ^ 2 := by
        field_simp; ring
      linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hF] at h1
  exact h1

theorem integral_pow_two_le_pow_two_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ) (k : ℕ)
    (hint : ∀ j ≤ k + 1, Integrable (fun ω ↦ f ω ^ (2 ^ j)) P) :
    (∫ ω, f ω ^ 2 ∂P) ≤ (∫ ω, f ω ^ (2 ^ (k + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ k : ℕ)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h4 : Integrable (fun ω ↦ (f ω ^ 2) ^ 2) P := by
      have heq : (fun ω ↦ (f ω ^ 2) ^ 2) = fun ω ↦ f ω ^ (2 ^ 2) := by funext ω; ring
      rw [heq]; exact hint 2 (by omega)
    have hcs := cauchy_schwarz_integral (P := P) (f := fun ω ↦ f ω ^ 2) (g := fun _ ↦ (1 : ℝ))
      h4
      (by simp)
      (by simpa using hint 1 (by omega))
    have hcs' : ∫ ω, f ω ^ 2 ∂P ≤ Real.sqrt (∫ ω, (f ω ^ 2) ^ 2 ∂P) := by
      have hnn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : ∫ ω, (1 : ℝ) ^ 2 ∂P = 1 := by simp
      simpa [abs_of_nonneg hnn, h1] using hcs
    have hih := ih (fun ω ↦ f ω ^ 2) (fun j hj ↦ by
      have : (fun ω ↦ (f ω ^ 2) ^ (2 ^ j)) = fun ω ↦ f ω ^ (2 ^ (j + 1)) := by
        funext ω; rw [← pow_mul, ← pow_succ']
      rw [this]; exact hint (j + 1) (by omega))
    have hpow_eq : (fun ω ↦ (f ω ^ 2) ^ (2 ^ (k + 1))) = fun ω ↦ f ω ^ (2 ^ (k + 2)) := by
      funext ω; rw [← pow_mul, ← pow_succ']
    rw [hpow_eq] at hih
    have hnn_int : 0 ≤ ∫ ω, f ω ^ (2 ^ (k + 2)) ∂P := by
      refine integral_nonneg fun ω ↦ ?_
      exact (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (f ω)
    calc ∫ ω, f ω ^ 2 ∂P
        ≤ Real.sqrt (∫ ω, (f ω ^ 2) ^ 2 ∂P) := hcs'
      _ ≤ Real.sqrt ((∫ ω, f ω ^ (2 ^ (k + 2)) ∂P) ^ ((1 : ℝ) / (2 ^ k : ℕ))) :=
          Real.sqrt_le_sqrt hih
      _ = (∫ ω, f ω ^ (2 ^ (k + 2)) ∂P) ^ ((1 : ℝ) / (2 ^ (k + 1) : ℕ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn_int]
          congr 1; push_cast [pow_succ]; ring

theorem multilinear_holder_pow_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ (m : ℕ) (fs : Fin m → Ω → ℝ),
      (∀ (j : Fin m) (k : ℕ), k ≤ m → Integrable (fun ω ↦ fs j ω ^ (2 ^ k)) P) →
      (∀ (l : ℕ) (g : Fin l → Ω → ℝ) (k : ℕ),
        (∀ a : Fin l, ∃ j : Fin m, g a = fs j) → l ≤ m → k ≤ m →
        Integrable (fun ω ↦ (∏ a : Fin l, g a ω) ^ (2 ^ k)) P) →
      |∫ ω, (∏ j : Fin m, fs j ω) ∂P| ≤
        ∏ j : Fin m, (∫ ω, fs j ω ^ (2 ^ m) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ)) := by
  intro m
  induction m with
  | zero => intro fs _ _; simp
  | succ m ih =>
    intro fs hsingle hprod
    have hcs := cauchy_schwarz_integral (P := P) (f := fs 0)
      (g := fun ω ↦ ∏ j : Fin m, fs j.succ ω)
      (hsingle 0 1 (by omega))
      (hprod m (fun j ↦ fs j.succ) 1 (fun j ↦ ⟨j.succ, rfl⟩) (by omega) (by omega))
      (by
        have h0 := hprod (m + 1) fs 0 (fun j ↦ ⟨j, rfl⟩) le_rfl (Nat.zero_le _)
        simpa [Fin.prod_univ_succ, pow_zero] using h0)
    have hf_step : Real.sqrt (∫ ω, fs 0 ω ^ 2 ∂P) ≤
        (∫ ω, fs 0 ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℕ)) := by
      have h1 := integral_pow_two_le_pow_two_pow (fs 0) m (fun j hj ↦ hsingle 0 j (by omega))
      have hnn : 0 ≤ ∫ ω, fs 0 ω ^ (2 ^ (m + 1)) ∂P :=
        integral_nonneg fun ω ↦ (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs 0 ω)
      calc Real.sqrt (∫ ω, fs 0 ω ^ 2 ∂P)
          ≤ Real.sqrt ((∫ ω, fs 0 ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ))) :=
            Real.sqrt_le_sqrt h1
        _ = (∫ ω, fs 0 ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℕ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
            congr 1; push_cast [pow_succ]; ring
    let fs2 : Fin m → Ω → ℝ := fun j ω ↦ fs j.succ ω ^ 2
    have htl_ih : |∫ ω, (∏ j : Fin m, fs2 j ω) ∂P| ≤
        ∏ j : Fin m, (∫ ω, fs2 j ω ^ (2 ^ m) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ)) := by
      refine ih fs2 (fun j k hk ↦ ?_) (fun l g k hg hl hk ↦ ?_)
      · have heq : (fun ω ↦ fs2 j ω ^ (2 ^ k)) = fun ω ↦ fs j.succ ω ^ (2 ^ (k + 1)) := by
          funext ω; dsimp only [fs2]; rw [← pow_mul, pow_succ']
        rw [heq]; exact hsingle j.succ (k + 1) (by omega)
      · choose idx hidx using hg
        have heq : (fun ω ↦ (∏ a : Fin l, g a ω) ^ (2 ^ k)) =
            fun ω ↦ (∏ a : Fin l, fs (idx a).succ ω) ^ (2 ^ (k + 1)) := by
          funext ω
          have h1 : ∏ a : Fin l, g a ω = (∏ a : Fin l, fs (idx a).succ ω) ^ 2 := by
            rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun a _ ↦ congrFun (hidx a) ω
          rw [h1, ← pow_mul, pow_succ']
        rw [heq]
        exact hprod l (fun a ↦ fs (idx a).succ) (k + 1) (fun a ↦ ⟨(idx a).succ, rfl⟩)
          (by omega) (by omega)
    have htl_eq : (fun ω ↦ (∏ j : Fin m, fs j.succ ω) ^ 2) = fun ω ↦ ∏ j : Fin m, fs2 j ω := by
      funext ω; rw [Finset.prod_pow]
    have htl_nn : 0 ≤ ∫ ω, (∏ j : Fin m, fs j.succ ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have htl_le : ∫ ω, (∏ j : Fin m, fs j.succ ω) ^ 2 ∂P ≤
        ∏ j : Fin m, (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ)) := by
      rw [← abs_of_nonneg htl_nn, htl_eq]
      refine htl_ih.trans_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
      congr 1; apply integral_congr_ae; filter_upwards with ω
      dsimp only [fs2]; rw [← pow_mul, pow_succ']
    have hprod_rpow : ∀ (s : Finset (Fin m)) (h : Fin m → ℝ) (r : ℝ),
        (∀ j ∈ s, 0 ≤ h j) → (∏ j ∈ s, h j) ^ r = ∏ j ∈ s, (h j) ^ r := by
      intro s h r hnn
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hnn a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun j hj ↦ hnn j (Finset.mem_insert_of_mem hj)),
          ihs (fun j hj ↦ hnn j (Finset.mem_insert_of_mem hj))]
    have htl_sqrt : Real.sqrt (∫ ω, (∏ j : Fin m, fs j.succ ω) ^ 2 ∂P) ≤
        ∏ j : Fin m, (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℕ)) := by
      have hterm_nn : ∀ j : Fin m,
          0 ≤ (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ)) := fun j ↦
        Real.rpow_nonneg (integral_nonneg fun ω ↦
          (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs j.succ ω)) _
      calc Real.sqrt (∫ ω, (∏ j : Fin m, fs j.succ ω) ^ 2 ∂P)
          ≤ Real.sqrt (∏ j : Fin m,
              (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ))) :=
            Real.sqrt_le_sqrt htl_le
        _ = (∏ j : Fin m,
              (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ))) ^ (1 / 2 : ℝ) :=
            Real.sqrt_eq_rpow _
        _ = ∏ j : Fin m,
              ((∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ m : ℕ))) ^ (1 / 2 : ℝ) :=
            hprod_rpow Finset.univ _ (1 / 2 : ℝ) (fun j _ ↦ hterm_nn j)
        _ = ∏ j : Fin m,
              (∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℕ)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hnn : 0 ≤ ∫ ω, fs j.succ ω ^ (2 ^ (m + 1)) ∂P :=
              integral_nonneg fun ω ↦
                (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs j.succ ω)
            rw [← Real.rpow_mul hnn]; congr 1; push_cast [pow_succ]; ring
    have hprod_split : (fun ω ↦ ∏ j : Fin (m + 1), fs j ω) =
        fun ω ↦ fs 0 ω * ∏ j : Fin m, fs j.succ ω := by
      funext ω; exact Fin.prod_univ_succ (fun j ↦ fs j ω)
    rw [hprod_split, Fin.prod_univ_succ]
    exact hcs.trans (mul_le_mul hf_step htl_sqrt (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun ω ↦
        (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs 0 ω)) _))

/-! ### Section 2: Integrability and Even Moment Bounds for Diagram Expressions -/

theorem wigner_integrable_prod_mixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n k l : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A)
    (α : Fin k → VectorDiagram) (i : Fin k → Fin n) (β : Fin l → ScalarDiagram) :
    Integrable (fun ω ↦ (∏ j : Fin k, (α j).evalVector (A ω) (i j)) *
      (∏ r : Fin l, (β r).evalScalar (A ω))) P := by
  classical
  have : IsProbabilityMeasure P := hA.1
  let Fv (j : Fin k) := { φ : Fin ((α j).numNonRoot + 1) ↪ Fin n // φ 0 = i j }
  let Fs (r : Fin l) := Fin (β r).numVerts ↪ Fin n
  have hexp : (fun ω ↦ (∏ j : Fin k, (α j).evalVector (A ω) (i j)) *
      (∏ r : Fin l, (β r).evalScalar (A ω))) =
      fun ω ↦ ∑ Φ : (∀ j : Fin k, Fv j) × (∀ r : Fin l, Fs r),
        (((∑ j : Fin k, (α j).edges1.map (Sym2.map (Φ.1 j).1)) +
          (∑ r : Fin l, (β r).edges1.map (Sym2.map (Φ.2 r)))).map
            (fun e ↦ sym2Entry (A ω) e)).prod *
        (((∑ j : Fin k, (α j).edges2.map (Sym2.map (Φ.1 j).1)) +
          (∑ r : Fin l, (β r).edges2.map (Sym2.map (Φ.2 r)))).map
            (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
    funext ω
    simp only [VectorDiagram.evalVector_eq, ScalarDiagram.evalScalar_eq]
    have hsub : ∀ j : Fin k,
        (∑ φ ∈ Finset.univ.filter (fun φ : Fin ((α j).numNonRoot + 1) ↪ Fin n ↦ φ 0 = i j),
          ((α j).edges1.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e))).prod *
          ((α j).edges2.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e) ^ 2 - (n : ℝ)⁻¹)).prod) =
        ∑ φ : Fv j,
          ((α j).edges1.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ.1 e))).prod *
          ((α j).edges2.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ.1 e) ^ 2 - (n : ℝ)⁻¹)).prod := by
      intro j
      exact Finset.sum_subtype
        (Finset.univ.filter (fun φ : Fin ((α j).numNonRoot + 1) ↪ Fin n ↦ φ 0 = i j))
        (fun _ ↦ by simp)
        (fun φ ↦ ((α j).edges1.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e))).prod *
          ((α j).edges2.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e) ^ 2 - (n : ℝ)⁻¹)).prod)
    simp_rw [hsub]
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    have hm_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → Multiset (Sym2 (Fin n)))
        (g : Sym2 (Fin n) → ℝ),
        ((∑ x ∈ s, f x).map g).prod = ∏ x ∈ s, ((f x).map g).prod := by
      intro ι s f g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hx, ih]
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add,
      hm_prod, hm_prod, hm_prod, hm_prod]
    simp only [Multiset.map_map, Function.comp_def, Finset.prod_mul_distrib]
    ring
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun Φ _ ↦ ?_
  exact wigner_integrable_multiset_prod hn hA _ _

theorem wigner_integrable_prod_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n m : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A)
    (L : Fin m → List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram))) :
    Integrable (fun ω ↦ ∏ j : Fin m,
      ((L j).map (fun t ↦ t.1 * match t.2 with
        | Sum.inl (α, i) => α.evalVector (A ω) i
        | Sum.inr β => β.evalScalar (A ω))).sum) P := by
  classical
  have : IsProbabilityMeasure P := hA.1
  let Ix := ∀ j : Fin m, Fin (L j).length
  have hexp : (fun ω ↦ ∏ j : Fin m,
      ((L j).map (fun t ↦ t.1 * match t.2 with
        | Sum.inl (α, i) => α.evalVector (A ω) i
        | Sum.inr β => β.evalScalar (A ω))).sum) =
      fun ω ↦ ∑ p : Ix,
        (∏ j : Fin m, ((L j).get (p j)).1) *
        ∏ j : Fin m, match ((L j).get (p j)).2 with
          | Sum.inl (α, i) => α.evalVector (A ω) i
          | Sum.inr β => β.evalScalar (A ω) := by
    funext ω
    have hsum_get : ∀ j : Fin m,
        ((L j).map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (α, i) => α.evalVector (A ω) i
          | Sum.inr β => β.evalScalar (A ω))).sum =
        ∑ idx : Fin (L j).length,
          ((L j).get idx).1 * match ((L j).get idx).2 with
            | Sum.inl (α, i) => α.evalVector (A ω) i
            | Sum.inr β => β.evalScalar (A ω) := fun j ↦ by
      conv_lhs => rw [← List.ofFn_get (L j), List.map_ofFn]
      rw [List.sum_ofFn]
      rfl
    simp_rw [hsum_get]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
  refine Integrable.const_mul ?_ _
  let Sv : Finset (Fin m) := Finset.univ.filter (fun j ↦ ((L j).get (p j)).2.isLeft)
  let Ss : Finset (Fin m) := Finset.univ.filter (fun j ↦ !((L j).get (p j)).2.isLeft)
  let ev : Fin Sv.card ≃ Sv := (Fintype.equivFinOfCardEq (Fintype.card_coe Sv)).symm
  let es : Fin Ss.card ≃ Ss := (Fintype.equivFinOfCardEq (Fintype.card_coe Ss)).symm
  let αf : Fin Sv.card → VectorDiagram := fun a ↦
    match ((L (ev a).1).get (p (ev a).1)).2 with
    | Sum.inl (α, _) => α
    | Sum.inr _ => VectorDiagram.singleton
  let i_f : Fin Sv.card → Fin n := fun a ↦
    match ((L (ev a).1).get (p (ev a).1)).2 with
    | Sum.inl (_, i) => i
    | Sum.inr _ => ⟨0, hn⟩
  let βf : Fin Ss.card → ScalarDiagram := fun a ↦
    match ((L (es a).1).get (p (es a).1)).2 with
    | Sum.inr β => β
    | Sum.inl _ => ScalarDiagram.empty
  have heq_p : (fun ω ↦ ∏ j : Fin m, match ((L j).get (p j)).2 with
        | Sum.inl (α, i) => α.evalVector (A ω) i
        | Sum.inr β => β.evalScalar (A ω)) =
      fun ω ↦ (∏ a : Fin Sv.card, (αf a).evalVector (A ω) (i_f a)) *
        (∏ a : Fin Ss.card, (βf a).evalScalar (A ω)) := by
    funext ω
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin m ↦ ((L j).get (p j)).2.isLeft)]
    congr 1
    · rw [← Finset.prod_coe_sort Sv]
      refine Fintype.prod_equiv ev.symm _ _ fun j ↦ ?_
      have hj : ((L j.1).get (p j.1)).2.isLeft = true := (Finset.mem_filter.mp j.2).2
      cases h : ((L j.1).get (p j.1)).2 with
      | inl pi => dsimp only [αf, i_f]; rw [ev.apply_symm_apply, h]
      | inr β => rw [h] at hj; simp at hj
    · have hSs : (Finset.univ.filter fun j : Fin m ↦ ¬(((L j).get (p j)).2.isLeft = true)) =
          Ss := by ext j; simp [Ss]
      rw [hSs, ← Finset.prod_coe_sort Ss]
      refine Fintype.prod_equiv es.symm _ _ fun j ↦ ?_
      have hj : ((L j.1).get (p j.1)).2.isLeft = false := by
        simpa [Ss] using (Finset.mem_filter.mp j.2).2
      cases h : ((L j.1).get (p j.1)).2 with
      | inl pi => rw [h] at hj; simp at hj
      | inr β => dsimp only [βf]; rw [es.apply_symm_apply, h]
  rw [heq_p]
  exact wigner_integrable_prod_mixed hn hA αf i_f βf

theorem list_integral_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : List (Ω → ℝ)) (B : List ℝ) (hlen : L.length = B.length)
    (hint : ∀ f ∈ L, Integrable f P)
    (hle : ∀ k : Fin L.length, ∫ ω, L.get k ω ∂P ≤ B.get (Fin.cast hlen k)) :
    ∫ ω, (L.map (fun f ↦ f ω)).sum ∂P ≤ B.sum := by
  induction L generalizing B with
  | nil =>
    cases B with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons f tl ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : tl.length = bs.length := by simpa using hlen
      have htl_int : Integrable (fun ω ↦ (tl.map (fun g ↦ g ω)).sum) P := by
        have htl : ∀ g ∈ tl, Integrable g P := fun g hg ↦ hint g (List.mem_cons_of_mem f hg)
        clear ih hle hlen hlen' bs b hint
        induction tl with
        | nil => simp
        | cons g gs ihg =>
          simp only [List.map_cons, List.sum_cons]
          exact (htl g List.mem_cons_self).add
            (ihg fun u hu ↦ htl u (List.mem_cons_of_mem g hu))
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add (hint f List.mem_cons_self) htl_int]
      refine add_le_add (hle ⟨0, by simp⟩) (ih bs hlen'
        (fun g hg ↦ hint g (List.mem_cons_of_mem f hg)) (fun k ↦ hle k.succ))

private lemma even_moment_scaled_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c Ca B e Δ : ℝ} {n r m : ℕ} (hn : 1 ≤ n) (hCa_nn : 0 ≤ Ca) (hB_nn : 0 ≤ B)
    (hc : |c| ≤ Ca * (n : ℝ) ^ (-(m : ℝ) / 2)) (hexp : e ≤ (m : ℝ) + Δ)
    {f : Ω → ℝ}
    (hmom : |∫ ω, f ω ^ (2 * r) ∂P| ≤ B * (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * e)) :
    ∫ ω, (c * f ω) ^ (2 * r) ∂P ≤ Ca ^ (2 * r) * B * (n : ℝ) ^ ((r : ℝ) * Δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnn_int : 0 ≤ ∫ ω, f ω ^ (2 * r) ∂P :=
    integral_nonneg fun ω ↦ (Even.mul_right even_two r).pow_nonneg _
  rw [abs_of_nonneg hnn_int] at hmom
  have ha_pow : c ^ (2 * r) ≤ Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) := by
    calc c ^ (2 * r) = |c| ^ (2 * r) := by
          rw [← abs_pow, abs_of_nonneg ((Even.mul_right even_two r).pow_nonneg _)]
      _ ≤ (Ca * (n : ℝ) ^ (-(m : ℝ) / 2)) ^ (2 * r) := pow_le_pow_left₀ (abs_nonneg _) hc _
      _ = Ca ^ (2 * r) * ((n : ℝ) ^ (-(m : ℝ) / 2)) ^ (2 * r) := mul_pow _ _ _
      _ = Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1; push_cast; ring
  have hpow_le : (n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) *
      (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * e) ≤ (n : ℝ) ^ ((r : ℝ) * Δ) := by
    rw [← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    have hsimp : ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
    rw [hsimp]; nlinarith
  have hfun : (fun ω ↦ (c * f ω) ^ (2 * r)) = fun ω ↦ c ^ (2 * r) * f ω ^ (2 * r) := by
    funext ω; exact mul_pow _ _ _
  rw [hfun, integral_const_mul]
  calc c ^ (2 * r) * ∫ ω, f ω ^ (2 * r) ∂P
      ≤ (Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ))) *
        (B * (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * e)) :=
        mul_le_mul ha_pow hmom hnn_int (by positivity)
    _ = Ca ^ (2 * r) * B * ((n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) *
        (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * e)) := by ring
    _ ≤ Ca ^ (2 * r) * B * (n : ℝ) ^ ((r : ℝ) * Δ) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

private lemma list_map_sum_even_pow_le {α : Type*} (L : List α) (f : α → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (L.map f).sum ^ (2 * r) ≤ (L.length : ℝ) ^ (2 * r) * (L.map (fun t ↦ f t ^ (2 * r))).sum := by
  have hev := Even.mul_right even_two r
  have h1 := abs_list_sum_pow_le (L.map f) (2 * r) (by omega)
  rw [List.length_map, ← abs_pow, abs_of_nonneg (hev.pow_nonneg _)] at h1
  refine h1.trans_eq ?_
  congr 1; rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  simp only [Function.comp_apply, ← abs_pow]
  exact abs_of_nonneg (hev.pow_nonneg _)

private lemma integral_list_map_even_pow_le {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : List α) (f : α → Ω → ℝ) (g : Ω → ℝ) (b : Fin L.length → ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hg : ∀ ω, g ω = (L.map fun t ↦ f t ω).sum)
    (hint_lhs : Integrable (fun ω ↦ g ω ^ (2 * r)) P)
    (hint_term : ∀ t, Integrable (fun ω ↦ f t ω ^ (2 * r)) P)
    (hb : ∀ k : Fin L.length, ∫ ω, f (L.get k) ω ^ (2 * r) ∂P ≤ b k) :
    ∫ ω, g ω ^ (2 * r) ∂P ≤ (L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, b k := by
  have hpt : ∀ ω, g ω ^ (2 * r) ≤
      (L.length : ℝ) ^ (2 * r) * (L.map fun t ↦ f t ω ^ (2 * r)).sum := fun ω ↦ by
    rw [hg ω]; exact list_map_sum_even_pow_le L (fun t ↦ f t ω) hr
  have hint_rhs : Integrable (fun ω ↦ (L.length : ℝ) ^ (2 * r) *
      (L.map fun t ↦ f t ω ^ (2 * r)).sum) P := by
    refine Integrable.const_mul ?_ _
    clear hpt hint_lhs hg hb b
    induction L with
    | nil => simp
    | cons t tl ih => simp only [List.map_cons, List.sum_cons]; exact (hint_term t).add ih
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul] at hmono
  have hlist_le : ∫ ω, (L.map fun t ↦ f t ω ^ (2 * r)).sum ∂P ≤ ∑ k : Fin L.length, b k := by
    let fsL : List (Ω → ℝ) := L.map (fun t ω ↦ f t ω ^ (2 * r))
    let bsL : List ℝ := List.ofFn b
    have hlen : fsL.length = bsL.length := by simp [fsL, bsL]
    rw [← List.sum_ofFn]
    have hmap_eq : (fun ω ↦ (L.map fun t ↦ f t ω ^ (2 * r)).sum) =
        fun ω ↦ (fsL.map (fun h ↦ h ω)).sum := by
      funext ω; dsimp only [fsL]; rw [List.map_map]; rfl
    rw [hmap_eq]
    refine list_integral_sum_le fsL bsL hlen ?_ ?_
    · intro h hh; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hh; exact hint_term t
    · intro k
      have hlm : fsL.length = L.length := List.length_map _
      have hk_get : fsL.get k = fun ω ↦ f (L.get (Fin.cast hlm k)) ω ^ (2 * r) := by simp [fsL]
      have hb_get : bsL.get (Fin.cast hlen k) = b (Fin.cast hlm k) := by
        dsimp only [bsL]; rw [List.get_eq_getElem, List.getElem_ofFn]; rfl
      rw [hk_get, hb_get]; exact hb (Fin.cast hlm k)
  exact hmono.trans (mul_le_mul_of_nonneg_left hlist_le (by positivity))

/-- Uniform $2r$-th moment bound for a combinatorially negligible vector diagram difference:
if `x ≃_∞ y`, then `∫ (x - y)^{2r} ≤ C * n^{-r}` uniformly in `n ≥ 1` and `i : Fin n`. -/
theorem vectorDiagramEqInf_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n,
      ∫ ω, (x n (A n ω) i - y n (A n ω) i) ^ (2 * r) ∂P ≤ C * (n : ℝ) ^ (-(r : ℝ)) := by
  classical
  obtain ⟨L, hL_neg, heq⟩ := hxy
  have hterm : ∀ t : (ℕ → ℝ) × VectorDiagram, t ∈ L →
      ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n,
        ∫ ω, (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r) ∂P ≤ Ct * (n : ℝ) ^ (-(r : ℝ)) := by
    intro t ht
    obtain ⟨m, ⟨Ca, hCa_nn, hCa⟩, hexp⟩ := hL_neg t ht
    let B : ℝ := wignerMomentBound μ μ₀ ((2 * r) * t.2.edgeWeight) *
      (2 : ℝ) ^ ((2 * r) * t.2.edgeWeight) *
      (((2 * r) * (t.2.numNonRoot + 1) : ℕ) : ℝ) ^ ((2 * r) * (t.2.numNonRoot + 1))
    have hB_nn : 0 ≤ B := by
      have := wignerMomentBound_nonneg μ μ₀ ((2 * r) * t.2.edgeWeight); positivity
    refine ⟨Ca ^ (2 * r) * B, by positivity, fun n hn i ↦ ?_⟩
    have hexp' : ((t.2.numNonRoot : ℝ) - (t.2.edgeWeight : ℝ) + (t.2.isolatedSet.card : ℝ)) ≤
        (m : ℝ) + (-1 : ℝ) := by
      have : (t.2.combExponent : ℝ) ≤ ((m : ℤ) - 1 : ℤ) := by exact_mod_cast hexp
      simpa [VectorDiagram.combExponent_eq, sub_eq_add_neg] using this
    simpa only [mul_neg, mul_one] using
      even_moment_scaled_le hn hCa_nn hB_nn (hCa n hn) hexp'
        (vectorDiagram_moment_bound hn (hA n) t.2 (2 * r) i)
  choose Ct hCt_nn hCt using fun k : Fin L.length ↦ hterm (L.get k) (List.get_mem L k)
  let Ctot : ℝ := (L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, Ct k
  refine ⟨Ctot, mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hCt_nn k), fun n hn i ↦ ?_⟩
  have hint_lhs : Integrable (fun ω ↦ (x n (A n ω) i - y n (A n ω) i) ^ (2 * r)) P := by
    have hfun : (fun ω ↦ (x n (A n ω) i - y n (A n ω) i) ^ (2 * r)) =
        fun ω ↦ ∏ _j : Fin (2 * r),
          ((L.map (fun t ↦ (t.1 n, (Sum.inl (t.2,
            i) : (VectorDiagram × Fin n) ⊕ ScalarDiagram)))).map
            (fun t ↦ t.1 * match t.2 with
              | Sum.inl (α, j) => α.evalVector (A n ω) j
              | Sum.inr β => β.evalScalar (A n ω))).sum := by
      funext ω
      rw [Finset.prod_const, Finset.card_fin, heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω) i,
        List.map_map]
      rfl
    rw [hfun]; exact wigner_integrable_prod_linearComb hn (hA n) _
  have hint_term : ∀ t : (ℕ → ℝ) × VectorDiagram,
      Integrable (fun ω ↦ (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r)) P := by
    intro t
    have hfun : (fun ω ↦ (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r)) =
        fun ω ↦ (t.1 n) ^ (2 * r) * ((∏ _j : Fin (2 * r), t.2.evalVector (A n ω) i) *
          (∏ r0 : Fin 0, (Fin.elim0 r0 : ScalarDiagram).evalScalar (A n ω))) := by
      funext ω; simp [mul_pow]
    rw [hfun]; exact (wigner_integrable_prod_mixed hn (hA n) _ _ _).const_mul _
  have hle := integral_list_map_even_pow_le L (fun t ω ↦ t.1 n * t.2.evalVector (A n ω) i)
    (fun ω ↦ x n (A n ω) i - y n (A n ω) i) (fun k ↦ Ct k * (n : ℝ) ^ (-(r : ℝ))) hr
    (fun ω ↦ heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω) i) hint_lhs hint_term (fun k ↦ hCt k n hn i)
  refine hle.trans_eq ?_
  rw [← Finset.sum_mul]; dsimp only [Ctot]; ring

/-- Uniform $O(1)$ bound on $2r$-th moments of any order-at-most-1 vector diagram expression. -/
theorem isOrderAtMostOneVectorExpr_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : IsOrderAtMostOneVectorExpr x) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n,
      ∫ ω, (x n (A n ω) i) ^ (2 * r) ∂P ≤ C := by
  classical
  obtain ⟨L, hL_ord, heq⟩ := hx
  have hterm : ∀ t : (ℕ → ℝ) × VectorDiagram, t ∈ L →
      ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n,
        ∫ ω, (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r) ∂P ≤ Ct := by
    intro t ht
    obtain ⟨m, ⟨Ca, hCa_nn, hCa⟩, hexp⟩ := hL_ord t ht
    let B : ℝ := wignerMomentBound μ μ₀ ((2 * r) * t.2.edgeWeight) *
      (2 : ℝ) ^ ((2 * r) * t.2.edgeWeight) *
      (((2 * r) * (t.2.numNonRoot + 1) : ℕ) : ℝ) ^ ((2 * r) * (t.2.numNonRoot + 1))
    have hB_nn : 0 ≤ B := by
      have := wignerMomentBound_nonneg μ μ₀ ((2 * r) * t.2.edgeWeight); positivity
    refine ⟨Ca ^ (2 * r) * B, by positivity, fun n hn i ↦ ?_⟩
    have hexp' : ((t.2.numNonRoot : ℝ) - (t.2.edgeWeight : ℝ) + (t.2.isolatedSet.card : ℝ)) ≤
        (m : ℝ) + (0 : ℝ) := by
      have : (t.2.combExponent : ℝ) ≤ (m : ℤ) := by exact_mod_cast hexp
      simpa [VectorDiagram.combExponent_eq] using this
    simpa only [mul_zero, Real.rpow_zero, mul_one] using
      even_moment_scaled_le hn hCa_nn hB_nn (hCa n hn) hexp'
        (vectorDiagram_moment_bound hn (hA n) t.2 (2 * r) i)
  choose Ct hCt_nn hCt using fun k : Fin L.length ↦ hterm (L.get k) (List.get_mem L k)
  refine ⟨(L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, Ct k,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hCt_nn k), fun n hn i ↦ ?_⟩
  have hint_lhs : Integrable (fun ω ↦ (x n (A n ω) i) ^ (2 * r)) P := by
    have hfun : (fun ω ↦ (x n (A n ω) i) ^ (2 * r)) =
        fun ω ↦ ∏ _j : Fin (2 * r),
          ((L.map (fun t ↦ (t.1 n, (Sum.inl (t.2,
            i) : (VectorDiagram × Fin n) ⊕ ScalarDiagram)))).map
            (fun t ↦ t.1 * match t.2 with
              | Sum.inl (α, j) => α.evalVector (A n ω) j
              | Sum.inr β => β.evalScalar (A n ω))).sum := by
      funext ω
      rw [Finset.prod_const, Finset.card_fin, heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω) i,
        List.map_map]
      rfl
    rw [hfun]; exact wigner_integrable_prod_linearComb hn (hA n) _
  have hint_term : ∀ t : (ℕ → ℝ) × VectorDiagram,
      Integrable (fun ω ↦ (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r)) P := by
    intro t
    have hfun : (fun ω ↦ (t.1 n * t.2.evalVector (A n ω) i) ^ (2 * r)) =
        fun ω ↦ (t.1 n) ^ (2 * r) * ((∏ _j : Fin (2 * r), t.2.evalVector (A n ω) i) *
          (∏ r0 : Fin 0, (Fin.elim0 r0 : ScalarDiagram).evalScalar (A n ω))) := by
      funext ω; simp [mul_pow]
    rw [hfun]; exact (wigner_integrable_prod_mixed hn (hA n) _ _ _).const_mul _
  exact integral_list_map_even_pow_le L (fun t ω ↦ t.1 n * t.2.evalVector (A n ω) i)
    (fun ω ↦ x n (A n ω) i) Ct hr (fun ω ↦ heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω) i)
    hint_lhs hint_term (fun k ↦ hCt k n hn i)

/-- Uniform $2r$-th moment bound for a combinatorially negligible scalar diagram difference:
if `x ≃_∞ y`, then `∫ (x - y)^{2r} ≤ C * n^{-r}` uniformly in `n ≥ 1`. -/
theorem scalarDiagramEqInf_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hxy : ScalarDiagramEqInf x y) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∫ ω, (x n (A n ω) - y n (A n ω)) ^ (2 * r) ∂P ≤ C * (n : ℝ) ^ (-(r : ℝ)) := by
  classical
  obtain ⟨L, hL_neg, heq⟩ := hxy
  have hterm : ∀ t : (ℕ → ℝ) × ScalarDiagram, t ∈ L →
      ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (n : ℕ), 1 ≤ n →
        ∫ ω, (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r) ∂P ≤ Ct * (n : ℝ) ^ (-(r : ℝ)) := by
    intro t ht
    obtain ⟨m, ⟨Ca, hCa_nn, hCa⟩, hexp⟩ := hL_neg t ht
    let B : ℝ := wignerMomentBound μ μ₀ ((2 * r) * t.2.edgeWeight) *
      (2 : ℝ) ^ ((2 * r) * t.2.edgeWeight) *
      (((2 * r) * t.2.numVerts : ℕ) : ℝ) ^ ((2 * r) * t.2.numVerts)
    have hB_nn : 0 ≤ B := by
      have := wignerMomentBound_nonneg μ μ₀ ((2 * r) * t.2.edgeWeight); positivity
    refine ⟨Ca ^ (2 * r) * B, by positivity, fun n hn ↦ ?_⟩
    have hexp' : ((t.2.numVerts : ℝ) - (t.2.edgeWeight : ℝ) + (t.2.isolatedSet.card : ℝ)) ≤
        (m : ℝ) + (-1 : ℝ) := by
      have : (t.2.combExponent : ℝ) ≤ ((m : ℤ) - 1 : ℤ) := by exact_mod_cast hexp
      simpa [ScalarDiagram.combExponent_eq, sub_eq_add_neg] using this
    simpa only [mul_neg, mul_one] using
      even_moment_scaled_le hn hCa_nn hB_nn (hCa n hn) hexp'
        (scalarDiagram_moment_bound hn (hA n) t.2 (2 * r))
  choose Ct hCt_nn hCt using fun k : Fin L.length ↦ hterm (L.get k) (List.get_mem L k)
  let Ctot : ℝ := (L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, Ct k
  refine ⟨Ctot, mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hCt_nn k), fun n hn ↦ ?_⟩
  have hint_lhs : Integrable (fun ω ↦ (x n (A n ω) - y n (A n ω)) ^ (2 * r)) P := by
    have hfun : (fun ω ↦ (x n (A n ω) - y n (A n ω)) ^ (2 * r)) =
        fun ω ↦ ∏ _j : Fin (2 * r),
          ((L.map (fun t ↦ (t.1 n, (Sum.inr t.2 : (VectorDiagram × Fin n) ⊕ ScalarDiagram)))).map
            (fun t ↦ t.1 * match t.2 with
              | Sum.inl (α, j) => α.evalVector (A n ω) j
              | Sum.inr β => β.evalScalar (A n ω))).sum := by
      funext ω
      rw [Finset.prod_const, Finset.card_fin, heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω), List.map_map]
      rfl
    rw [hfun]; exact wigner_integrable_prod_linearComb hn (hA n) _
  have hint_term : ∀ t : (ℕ → ℝ) × ScalarDiagram,
      Integrable (fun ω ↦ (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r)) P := by
    intro t
    have hfun : (fun ω ↦ (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r)) =
        fun ω ↦ (t.1 n) ^ (2 * r) *
          ((∏ r0 : Fin 0, (Fin.elim0 r0 : VectorDiagram).evalVector (A n ω) (Fin.elim0 r0)) *
            (∏ _j : Fin (2 * r), t.2.evalScalar (A n ω))) := by
      funext ω; simp [mul_pow]
    rw [hfun]; exact (wigner_integrable_prod_mixed hn (hA n) _ _ _).const_mul _
  have hle := integral_list_map_even_pow_le L (fun t ω ↦ t.1 n * t.2.evalScalar (A n ω))
    (fun ω ↦ x n (A n ω) - y n (A n ω)) (fun k ↦ Ct k * (n : ℝ) ^ (-(r : ℝ))) hr
    (fun ω ↦ heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω)) hint_lhs hint_term (fun k ↦ hCt k n hn)
  refine hle.trans_eq ?_
  rw [← Finset.sum_mul]; dsimp only [Ctot]; ring

/-- Uniform $O(1)$ bound on $2r$-th moments of any order-at-most-1 scalar diagram expression. -/
theorem isOrderAtMostOneScalarExpr_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hx : IsOrderAtMostOneScalarExpr x) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∫ ω, (x n (A n ω)) ^ (2 * r) ∂P ≤ C := by
  classical
  obtain ⟨L, hL_ord, heq⟩ := hx
  have hterm : ∀ t : (ℕ → ℝ) × ScalarDiagram, t ∈ L →
      ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (n : ℕ), 1 ≤ n →
        ∫ ω, (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r) ∂P ≤ Ct := by
    intro t ht
    obtain ⟨m, ⟨Ca, hCa_nn, hCa⟩, hexp⟩ := hL_ord t ht
    let B : ℝ := wignerMomentBound μ μ₀ ((2 * r) * t.2.edgeWeight) *
      (2 : ℝ) ^ ((2 * r) * t.2.edgeWeight) *
      (((2 * r) * t.2.numVerts : ℕ) : ℝ) ^ ((2 * r) * t.2.numVerts)
    have hB_nn : 0 ≤ B := by
      have := wignerMomentBound_nonneg μ μ₀ ((2 * r) * t.2.edgeWeight); positivity
    refine ⟨Ca ^ (2 * r) * B, by positivity, fun n hn ↦ ?_⟩
    have hexp' : ((t.2.numVerts : ℝ) - (t.2.edgeWeight : ℝ) + (t.2.isolatedSet.card : ℝ)) ≤
        (m : ℝ) + (0 : ℝ) := by
      have : (t.2.combExponent : ℝ) ≤ (m : ℤ) := by exact_mod_cast hexp
      simpa [ScalarDiagram.combExponent_eq] using this
    simpa only [mul_zero, Real.rpow_zero, mul_one] using
      even_moment_scaled_le hn hCa_nn hB_nn (hCa n hn) hexp'
        (scalarDiagram_moment_bound hn (hA n) t.2 (2 * r))
  choose Ct hCt_nn hCt using fun k : Fin L.length ↦ hterm (L.get k) (List.get_mem L k)
  refine ⟨(L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, Ct k,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hCt_nn k), fun n hn ↦ ?_⟩
  have hint_lhs : Integrable (fun ω ↦ (x n (A n ω)) ^ (2 * r)) P := by
    have hfun : (fun ω ↦ (x n (A n ω)) ^ (2 * r)) =
        fun ω ↦ ∏ _j : Fin (2 * r),
          ((L.map (fun t ↦ (t.1 n, (Sum.inr t.2 : (VectorDiagram × Fin n) ⊕ ScalarDiagram)))).map
            (fun t ↦ t.1 * match t.2 with
              | Sum.inl (α, j) => α.evalVector (A n ω) j
              | Sum.inr β => β.evalScalar (A n ω))).sum := by
      funext ω
      rw [Finset.prod_const, Finset.card_fin, heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω), List.map_map]
      rfl
    rw [hfun]; exact wigner_integrable_prod_linearComb hn (hA n) _
  have hint_term : ∀ t : (ℕ → ℝ) × ScalarDiagram,
      Integrable (fun ω ↦ (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r)) P := by
    intro t
    have hfun : (fun ω ↦ (t.1 n * t.2.evalScalar (A n ω)) ^ (2 * r)) =
        fun ω ↦ (t.1 n) ^ (2 * r) *
          ((∏ r0 : Fin 0, (Fin.elim0 r0 : VectorDiagram).evalVector (A n ω) (Fin.elim0 r0)) *
            (∏ _j : Fin (2 * r), t.2.evalScalar (A n ω))) := by
      funext ω; simp [mul_pow]
    rw [hfun]; exact (wigner_integrable_prod_mixed hn (hA n) _ _ _).const_mul _
  exact integral_list_map_even_pow_le L (fun t ω ↦ t.1 n * t.2.evalScalar (A n ω))
    (fun ω ↦ x n (A n ω)) Ct hr (fun ω ↦ heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω))
    hint_lhs hint_term (fun k ↦ hCt k n hn)


end Papers.arxiv_2404_07881
