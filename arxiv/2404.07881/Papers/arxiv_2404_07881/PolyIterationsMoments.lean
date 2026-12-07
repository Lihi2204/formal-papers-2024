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

public import Papers.arxiv_2404_07881.PolyIterationsCount

import Mathlib.Probability.Independence.Integration

/-!
# Walk Moment Bounds and Recurrence for $\mathrm{poly}(n)$ Iterations

Formalizes the Rademacher Wigner moment identities, traversal magnitude bound
(`walk_magnitude_bound`, Lemma `lem:walk-magnitude`), exact walk decompositions for
non-backtracking walk iteration (`walk_decomposition_nbWalk_raw`, `walk_decomposition_nbWalk`,
Claim `claim:walk-decomposition`), moment bounds (`nbWalkIter_sub_path_moment_bound`,
`nbWalkIter_fourth_moment_bound`), the exact algebraic recurrence (`nbWalkIter_recurrence`),
and the compiling counterexample (`debiasedPowerIter_walk_decomposition_counterexample`) at
$n = 3, t = 3, q = 2$.
-/

public section

noncomputable section

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Rademacher Wigner Matrix Moment Identities -/

private abbrev UpperPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Off-diagonal entries of a Rademacher Wigner matrix satisfy $A_{uv}^2 = (n-1)^{-1}$ a.e. -/
theorem rademacher_entry_ae_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    ∀ᵐ ω ∂P, A ω u v ^ 2 = ((n - 1 : ℕ) : ℝ)⁻¹ := by
  have hlt_case : ∀ {a b : Fin n}, a < b → ∀ᵐ ω ∂P, A ω a b ^ 2 = ((n - 1 : ℕ) : ℝ)⁻¹ := by
    intro a b hab
    have hlaw := hA.2.2.2.2.2 a b hab
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hlaw
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    filter_upwards [hae] with ω hω
    have hsq1 : (Real.sqrt ((n - 1 : ℕ) : ℝ) * A ω a b) ^ 2 = 1 := by
      rcases hω with h | h <;> rw [h] <;> norm_num
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpos)] at hsq1
    exact eq_inv_of_mul_eq_one_right (by linarith)
  rcases lt_or_gt_of_ne huv with h | h
  · exact hlt_case h
  · filter_upwards [hlt_case h] with ω hω
    rw [hA.2.1 ω u v]; exact hω

/-- Simultaneously for all off-diagonal pairs $(u, v)$, $A_{uv}^2 = (n-1)^{-1}$ a.e. -/
theorem rademacher_matrix_ae_sq_offdiag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, ∀ u v : Fin n, u ≠ v → A ω u v ^ 2 = ((n - 1 : ℕ) : ℝ)⁻¹ := by
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro v
  by_cases huv : u = v
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd huv h
  · filter_upwards [rademacher_entry_ae_sq hA hn huv] with ω hω _
    exact hω

/-- Entrywise bound $|A_{uv}| \le (n-1)^{-1/2}$ a.e. for all $u, v \in \mathrm{Fin}\,n$. -/
theorem rademacher_entry_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (u v : Fin n) :
    ∀ᵐ ω ∂P, |A ω u v| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ := by
  by_cases huv : u = v
  · subst huv
    exact Filter.Eventually.of_forall fun ω ↦ by rw [hA.2.2.1 ω u, abs_zero]; positivity
  · filter_upwards [rademacher_entry_ae_sq hA hn huv] with ω hω
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hsq : |A ω u v| ^ 2 = ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
      rw [sq_abs, hω, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
    have h1 : |A ω u v| = (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ := by
      nlinarith [abs_nonneg (A ω u v), inv_nonneg.mpr (Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ))]
    exact le_of_eq h1

/-- Exact $k$-th moment of an upper-triangular entry $A_{uv}$ ($u < v$). -/
theorem rademacher_entry_integral_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) {u v : Fin n} (huv : u < v) (k : ℕ) :
    ∫ ω, A ω u v ^ k ∂P =
      if Even k then ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ k else 0 := by
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  let s : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have heq : (fun ω ↦ A ω u v ^ k) = fun ω ↦ (s⁻¹) ^ k * (s * A ω u v) ^ k := by
    funext ω; rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [heq, integral_const_mul]
  have hf_meas : Measurable (fun ω ↦ Real.sqrt ((n - 1 : ℕ) : ℝ) * A ω u v) :=
    measurable_const.mul (hA.2.2.2.1 u v)
  have hmap : ∫ ω, (s * A ω u v) ^ k ∂P =
      ∫ x : ℝ, x ^ k ∂TauCeti.Probability.rademacherMeasure := by
    dsimp only [s]
    rw [← hA.2.2.2.2.2 u v huv]
    exact (integral_map hf_meas.aemeasurable
      (measurable_id.pow_const k).aestronglyMeasurable).symm
  rw [hmap, TauCeti.Probability.integral_pow_rademacherMeasure k]
  split_ifs <;> ring

/-- Any finite product of powers of Rademacher Wigner entries is integrable. -/
theorem rademacher_prod_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n)
    {ι : Type*} (s : Finset ι) (u v : ι → Fin n) :
    Integrable (fun ω ↦ ∏ k ∈ s, A ω (u k) (v k)) P := by
  have : IsProbabilityMeasure P := hA.1
  have hmeas : Measurable (fun ω ↦ ∏ k ∈ s, A ω (u k) (v k)) :=
    Finset.measurable_prod s fun k _ ↦ hA.2.2.2.1 (u k) (v k)
  have hbound : ∀ᵐ ω ∂P, ‖∏ k ∈ s, A ω (u k) (v k)‖ ≤
      ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ s.card := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ s, |A ω (u k) (v k)| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
      (ae_ball_iff s.countable_toSet).mpr fun k _ ↦ rademacher_entry_ae_abs_le hA hn (u k) (v k)
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ k ∈ s, |A ω (u k) (v k)|
        ≤ ∏ _k ∈ s, (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
          Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg (A ω (u k) (v k))) (fun k hk ↦ hω k hk)
      _ = ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ s.card := by rw [Finset.prod_const]
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ hbound

/-- Product of independent upper-triangular entry powers factors under expectation. -/
theorem rademacher_integral_prod_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (m : { p : Fin n × Fin n // p.1 < p.2 } → ℕ) :
    ∫ ω, (∏ p : { p : Fin n × Fin n // p.1 < p.2 }, A ω p.1.1 p.1.2 ^ m p) ∂P =
      ∏ p : { p : Fin n × Fin n // p.1 < p.2 }, ∫ ω, A ω p.1.1 p.1.2 ^ m p ∂P :=
  ProbabilityTheory.iIndepFun.integral_fun_prod_comp hA.2.2.2.2.1
    (fun p ↦ (hA.2.2.2.1 p.1.1 p.1.2).aemeasurable)
    (fun p ↦ (measurable_id.pow_const (m p)).aestronglyMeasurable)

/-- Canonical ordering of a pair of distinct vertices into `UpperPair n`. -/
private def mkUpperPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) : UpperPair n :=
  if h : u < v then ⟨(u, v), h⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv)⟩

private theorem mkUpperPair_eq_iff {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    mkUpperPair h₁ = mkUpperPair h₂ ↔ s(u₁, v₁) = s(u₂, v₂) := by
  dsimp only [mkUpperPair]
  split_ifs with ha hb hb <;>
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
  · constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans ha hb) (lt_irrefl _)
  · constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd ha hb
      · exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd hb ha
      · exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · have h1 : v₁ < u₁ := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm h₁)
        have h2 : u₁ < v₁ := lt_of_le_of_ne (not_lt.mp hb) h₁
        exact absurd (lt_trans h1 h2) (lt_irrefl _)

private theorem sym_entry_mkUpperPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, A i j = A j i) {u v : Fin n} (huv : u ≠ v) :
    A u v = A (mkUpperPair huv).1.1 (mkUpperPair huv).1.2 := by
  dsimp only [mkUpperPair]
  split_ifs
  · rfl
  · exact hsym u v

/-- Grouping a loop-free traversal product by upper-triangular pairs gives exact multiplicities
matching `γ.edgeMultiset.count`. -/
private theorem traversal_prod_eq_upper_prod {q t n : ℕ}
    (γ : CanonicalTraversal q t) (hlf : γ.IsLoopFree)
    (φ : Fin γ.V ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, A i j = A j i) :
    (∏ r : Fin q, ∏ s : Fin t, A (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))) =
      ∏ p : UpperPair n,
        A p.1.1 p.1.2 ^
          ((Finset.univ : Finset (Fin q × Fin t)).filter fun x ↦
            s(φ (γ.walk x.1 x.2.castSucc), φ (γ.walk x.1 x.2.succ)) = s(p.1.1, p.1.2)).card := by
  rw [← Fintype.prod_prod_type']
  let key : Fin q × Fin t → UpperPair n := fun x ↦
    mkUpperPair (fun h ↦ hlf x.1 x.2 (φ.injective h))
  have hval : ∀ x : Fin q × Fin t,
      A (φ (γ.walk x.1 x.2.castSucc)) (φ (γ.walk x.1 x.2.succ)) =
        A (key x).1.1 (key x).1.2 := fun x ↦
    sym_entry_mkUpperPair A hsym _
  simp_rw [hval]
  rw [← Finset.prod_fiberwise_of_maps_to (g := key) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hfilt : (Finset.univ.filter fun x : Fin q × Fin t ↦ key x = p) =
      Finset.univ.filter fun x : Fin q × Fin t ↦
        s(φ (γ.walk x.1 x.2.castSucc), φ (γ.walk x.1 x.2.succ)) = s(p.1.1, p.1.2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
    have hp : p = mkUpperPair (ne_of_lt p.2) := by
      ext <;> simp [mkUpperPair, p.2]
    conv_lhs => rw [hp]
    exact mkUpperPair_eq_iff _ _
  calc ∏ x ∈ Finset.univ.filter (fun x : Fin q × Fin t ↦ key x = p), A (key x).1.1 (key x).1.2
      = ∏ _x ∈ Finset.univ.filter (fun x : Fin q × Fin t ↦ key x = p), A p.1.1 p.1.2 :=
        Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = A p.1.1 p.1.2 ^ (Finset.univ.filter (fun x : Fin q × Fin t ↦ key x = p)).card :=
        Finset.prod_const _
    _ = _ := by rw [hfilt]

/-- Exact expectation of a single injective labeling of a canonical traversal under
`IsRademacherWignerMatrix`. -/
theorem rademacher_traversal_term_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n)
    (γ : CanonicalTraversal q t) (φ : Fin γ.V ↪ Fin n) :
    ∫ ω, (∏ r : Fin q, ∏ s : Fin t, A ω (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))) ∂P =
      if γ.IsEven ∧ γ.IsLoopFree then
        ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (q * t)
      else 0 := by
  by_cases hlf : γ.IsLoopFree
  · let m : UpperPair n → ℕ := fun p ↦
      ((Finset.univ : Finset (Fin q × Fin t)).filter fun x ↦
        s(φ (γ.walk x.1 x.2.castSucc), φ (γ.walk x.1 x.2.succ)) = s(p.1.1, p.1.2)).card
    have hprod_eq : ∀ ω,
        (∏ r : Fin q, ∏ s : Fin t, A ω (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))) =
          ∏ p : UpperPair n, A ω p.1.1 p.1.2 ^ m p := fun ω ↦
      traversal_prod_eq_upper_prod γ hlf φ (A ω) (hA.2.1 ω)
    simp_rw [hprod_eq]
    rw [rademacher_integral_prod_upper hA m]
    have hsum_m : ∑ p : UpperPair n, m p = q * t := by
      let key : Fin q × Fin t → UpperPair n := fun x ↦
        mkUpperPair (fun h ↦ hlf x.1 x.2 (φ.injective h))
      have hcard : ∀ p : UpperPair n, m p =
          (Finset.univ.filter fun x : Fin q × Fin t ↦ key x = p).card := fun p ↦ by
        dsimp only [m]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
        have hp : p = mkUpperPair (ne_of_lt p.2) := Subtype.ext (by simp [mkUpperPair, p.2])
        conv_rhs => rw [hp]
        exact (mkUpperPair_eq_iff _ _).symm
      simp_rw [hcard]
      rw [← Finset.card_eq_sum_card_fiberwise (f := key) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    have hm_count : ∀ p : UpperPair n,
        (∃ a b : Fin γ.V, φ a = p.1.1 ∧ φ b = p.1.2 ∧ m p = γ.edgeMultiset.count s(a, b)) ∨
        m p = 0 := by
      intro p
      by_cases h0 : m p = 0
      · exact Or.inr h0
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hseq := (Finset.mem_filter.mp hx).2
        have hmem : ∀ y : Fin q × Fin t,
            s(φ (γ.walk y.1 y.2.castSucc), φ (γ.walk y.1 y.2.succ)) = s(p.1.1, p.1.2) ↔
            s(γ.walk y.1 y.2.castSucc, γ.walk y.1 y.2.succ) =
              s(γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ) := fun y ↦ by
          rw [← hseq]
          constructor
          · intro h
            simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
            · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩
          · intro h
            simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg φ h1, congrArg φ h2⟩
            · exact Or.inr ⟨congrArg φ h1, congrArg φ h2⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at hseq
        rcases hseq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine Or.inl ⟨γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ, ha, hb, ?_⟩
          dsimp only [m, CanonicalTraversal.edgeMultiset_eq]
          rw [Multiset.count_map]
          have hcard_eq : (Finset.univ.filter fun y : Fin q × Fin t ↦
              s(φ (γ.walk y.1 y.2.castSucc), φ (γ.walk y.1 y.2.succ)) = s(p.1.1, p.1.2)) =
              Finset.univ.filter fun y : Fin q × Fin t ↦
                s(γ.walk y.1 y.2.castSucc, γ.walk y.1 y.2.succ) =
                  s(γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem y]
          rw [hcard_eq, Finset.card_def, Finset.filter_val]
          congr 1; exact Multiset.filter_congr fun y _ ↦ by simp [eq_comm]
        · refine Or.inl ⟨γ.walk x.1 x.2.succ, γ.walk x.1 x.2.castSucc, hb, ha, ?_⟩
          dsimp only [m, CanonicalTraversal.edgeMultiset_eq]
          rw [Multiset.count_map]
          have hcard_eq : (Finset.univ.filter fun y : Fin q × Fin t ↦
              s(φ (γ.walk y.1 y.2.castSucc), φ (γ.walk y.1 y.2.succ)) = s(p.1.1, p.1.2)) =
              Finset.univ.filter fun y : Fin q × Fin t ↦
                s(γ.walk y.1 y.2.castSucc, γ.walk y.1 y.2.succ) =
                  s(γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem y]
          rw [hcard_eq, Finset.card_def, Finset.filter_val, Sym2.eq_swap]
          congr 1; exact Multiset.filter_congr fun y _ ↦ by simp [eq_comm]
    by_cases heven : γ.IsEven
    · rw [ite_eq_left ⟨heven, hlf⟩]
      have hall_even : ∀ p : UpperPair n, Even (m p) := fun p ↦ by
        rcases hm_count p with ⟨a, b, _, _, hmp⟩ | h0
        · rw [hmp]; exact heven s(a, b)
        · rw [h0]; exact Even.zero
      calc ∏ p : UpperPair n, ∫ ω, A ω p.1.1 p.1.2 ^ m p ∂P
          = ∏ p : UpperPair n, ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ m p :=
            Finset.prod_congr rfl fun p _ ↦ by
              rw [rademacher_entry_integral_pow hA hn p.2 (m p), ite_eq_left (hall_even p)]
        _ = ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ ∑ p : UpperPair n, m p := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (q * t) := by rw [hsum_m]
    · rw [ite_eq_right (fun h ↦ heven h.1)]
      simp only [CanonicalTraversal.isEven_eq] at heven
      push Not at heven
      obtain ⟨e, he_odd⟩ := heven
      induction e using Sym2.ind with
      | _ a b =>
        have hpos_cnt : 0 < γ.edgeMultiset.count s(a, b) := by
          obtain ⟨k, hk⟩ := he_odd; omega
        have hne : a ≠ b := by
          have hmem := Multiset.count_pos.mp hpos_cnt
          dsimp only [CanonicalTraversal.edgeMultiset_eq] at hmem
          obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
          intro hab; subst hab
          simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hlf x.1 x.2 (h1.trans h2.symm)
          · exact hlf x.1 x.2 (h1.trans h2.symm)
        let p : UpperPair n := mkUpperPair (fun h ↦ hne (φ.injective h))
        have hp_odd : ¬ Even (m p) := by
          have hm_eq : m p = γ.edgeMultiset.count s(a, b) := by
            have hsp : s(p.1.1, p.1.2) = s(φ a, φ b) := by
              dsimp only [p, mkUpperPair]; split_ifs <;> simp [Sym2.eq_swap]
            dsimp only [m, CanonicalTraversal.edgeMultiset_eq]
            rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
            congr 1
            refine Multiset.filter_congr fun y _ ↦ ?_
            simp only [hsp, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl ⟨(φ.injective h1).symm, (φ.injective h2).symm⟩
              · exact Or.inr ⟨(φ.injective h2).symm, (φ.injective h1).symm⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl ⟨congrArg φ h1.symm, congrArg φ h2.symm⟩
              · exact Or.inr ⟨congrArg φ h2.symm, congrArg φ h1.symm⟩
          rw [hm_eq]; exact Nat.not_even_iff_odd.mpr he_odd
        exact Finset.prod_eq_zero (Finset.mem_univ p) (by
          rw [rademacher_entry_integral_pow hA hn p.2 (m p), ite_eq_right hp_odd])
  · rw [ite_eq_right (fun h ↦ hlf h.2)]
    simp only [CanonicalTraversal.isLoopFree_eq, isLoopFreeWalk_eq] at hlf
    push Not at hlf
    obtain ⟨r, s, hrs⟩ := hlf
    have hzero : ∀ ω, (∏ r' : Fin q, ∏ s' : Fin t,
        A ω (φ (γ.walk r' s'.castSucc)) (φ (γ.walk r' s'.succ))) = 0 := fun ω ↦
      Finset.prod_eq_zero (Finset.mem_univ r)
        (Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hrs, hA.2.2.1]))
    simp [hzero]

/-- Integrability of `γ.eval (A ω) i` for any canonical traversal `γ`. -/
theorem rademacher_traversal_eval_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n)
    (γ : CanonicalTraversal q t) (i : Fin n) :
    Integrable (fun ω ↦ γ.eval (A ω) i) P := by
  simp only [CanonicalTraversal.eval_eq]
  refine integrable_finsetSum _ fun φ _ ↦ ?_
  have heq : (fun ω ↦ ∏ r : Fin q, ∏ s : Fin t,
      A ω (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))) =
      fun ω ↦ ∏ x : Fin q × Fin t, A ω (φ (γ.walk x.1 x.2.castSucc)) (φ (γ.walk x.1 x.2.succ)) :=
    funext fun ω ↦ (Fintype.prod_prod_type' _).symm
  rw [heq]
  exact rademacher_prod_integrable hA hn Finset.univ _ _

/-- Exact expectation of `γ.eval (A ω) i` under `IsRademacherWignerMatrix`. -/
theorem rademacher_traversal_eval_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n)
    (γ : CanonicalTraversal q t) (i : Fin n) :
    ∫ ω, γ.eval (A ω) i ∂P =
      if γ.IsEven ∧ γ.IsLoopFree then
        ((Finset.univ.filter (fun φ : Fin γ.V ↪ Fin n ↦ φ 0 = i)).card : ℝ) *
          ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (q * t)
      else 0 := by
  simp only [CanonicalTraversal.eval_eq]
  rw [integral_finsetSum _ fun φ _ ↦ by
    have heq : (fun ω ↦ ∏ r : Fin q, ∏ s : Fin t,
        A ω (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))) =
        fun ω ↦ ∏ x : Fin q × Fin t,
          A ω (φ (γ.walk x.1 x.2.castSucc)) (φ (γ.walk x.1 x.2.succ)) :=
      funext fun ω ↦ (Fintype.prod_prod_type' _).symm
    rw [heq]; exact rademacher_prod_integrable hA hn Finset.univ _ _]
  simp_rw [rademacher_traversal_term_integral hA hn γ]
  split_ifs
  · simp [Finset.sum_const, nsmul_eq_mul]
  · simp

/-! ### Section 2: Walk Magnitude Bound, Walk Decomposition, and Moment Bounds -/

/-- The number of embeddings `φ : Fin (m + 1) ↪ Fin n` fixing `φ 0 = i` is at most `(n - 1) ^ m`. -/
private theorem card_embeddings_fix_zero_le (m n : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun φ : Fin (m + 1) ↪ Fin n ↦ φ 0 = i)).card ≤ (n - 1) ^ m := by
  let f : { φ : Fin (m + 1) ↪ Fin n // φ 0 = i } → (Fin m → { x : Fin n // x ≠ i }) :=
    fun ⟨φ, hφ0⟩ k ↦ ⟨φ k.succ, fun h ↦ Fin.succ_ne_zero k (φ.injective (h.trans hφ0.symm))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨φ₁, h1⟩ ⟨φ₂, h2⟩ heq
    refine Subtype.ext (Function.Embedding.ext fun k ↦ ?_)
    refine Fin.cases (h1.trans h2.symm) (fun k' ↦ ?_) k
    exact congrArg Subtype.val (congrFun heq k')
  calc (Finset.univ.filter (fun φ : Fin (m + 1) ↪ Fin n ↦ φ 0 = i)).card
      = Fintype.card { φ : Fin (m + 1) ↪ Fin n // φ 0 = i } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨φ, h⟩ ↦ ⟨φ, (Finset.mem_filter.mp h).2⟩
            invFun := fun ⟨φ, h⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
    _ ≤ Fintype.card (Fin m → { x : Fin n // x ≠ i }) := Fintype.card_le_of_injective f hf_inj
    _ = (n - 1) ^ m := by
        rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin, Fintype.card_fin]

/-- **Lemma `lem:walk-magnitude`** (`poly-iterations.tex`): for any $n \ge 2$,
and any $\gamma \in \overline{\mathcal{W}}_t^q$ with $qt - 2(V(\gamma) - 1) = 2r$,
$$0 \le \mathbb{E}[Z_{\gamma, i}] \le (n - 1)^{-r} \le 2^r n^{-r}.$$ -/
theorem walk_magnitude_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t r : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (i : Fin n)
    {γ : CanonicalTraversal q t} (hγ : γ ∈ calWBar q t)
    (hr : q * t - 2 * (γ.V - 1) = 2 * r) :
    0 ≤ ∫ ω, γ.eval (A ω) i ∂P ∧
    ∫ ω, γ.eval (A ω) i ∂P ≤ (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
  obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
  have hex := traversal_excess_ge_bar hγ
  have hqt_even : Even (q * t) := by
    have hsum : ∑ e ∈ γ.edgeMultiset.toFinset, γ.edgeMultiset.count e = q * t := by
      rw [Multiset.toFinset_sum_count_eq]
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      simp [Finset.card_univ]
    rw [← hsum]
    exact Finset.even_sum _ fun e _ ↦ heven e
  obtain ⟨hqt_half, hqt_eq⟩ := hqt_even
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
  rw [rademacher_traversal_eval_integral hA hn γ i, ite_eq_left ⟨heven, hlf⟩]
  refine ⟨by positivity, ?_⟩
  have hcard : ((Finset.univ.filter (fun φ : Fin γ.V ↪ Fin n ↦ φ 0 = i)).card : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) ^ (γ.V - 1) := by
    have := card_embeddings_fix_zero_le γ.numNonRoot.1 n i
    have hV : γ.V - 1 = γ.numNonRoot.1 := by simp [CanonicalTraversal.V_eq]
    rw [hV]
    exact_mod_cast this
  have hpow_eq : ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (q * t) =
      (((n - 1 : ℕ) : ℝ)⁻¹) ^ hqt_half := by
    rw [hqt_eq, ← two_mul, pow_mul, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  have hhalf_eq : hqt_half = (γ.V - 1) + r := by omega
  rw [hpow_eq, hhalf_eq, pow_add]
  calc ((Finset.univ.filter (fun φ : Fin γ.V ↪ Fin n ↦ φ 0 = i)).card : ℝ) *
        ((((n - 1 : ℕ) : ℝ)⁻¹) ^ (γ.V - 1) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r)
      ≤ ((n - 1 : ℕ) : ℝ) ^ (γ.V - 1) *
        ((((n - 1 : ℕ) : ℝ)⁻¹) ^ (γ.V - 1) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹) ^ (γ.V - 1) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
        rw [← mul_assoc, ← mul_pow]
    _ = (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by rw [mul_inv_cancel₀ hne, one_pow, one_mul]

/-- Exact walk-tuple expansion of `(nbWalkIter t A i) ^ q` in terms of canonical traversals. -/
theorem nbWalkIter_pow_eq_sum_traversals {q t n : ℕ} (hq : 1 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ u : Fin n, A u u = 0) (i : Fin n) :
    (nbWalkIter t A i) ^ q =
      ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval A i := by
  rw [nbWalkIter_eq_sum_walks A hdiag t i]
  let S : Finset (Fin (t + 1) → Fin n) :=
    Finset.univ.filter fun w ↦ w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w
  rw [← Finset.sum_filter, Finset.sum_pow']
  let Dom := { w : Fin q → Fin (t + 1) → Fin n //
    ∀ r : Fin q, w r 0 = i ∧ IsNBWalk (w r) ∧ IsLoopFreeWalk (w r) }
  let Cod := Σ γ : { γ : CanonicalTraversal q t // γ.IsNonBacktracking ∧ γ.IsLoopFree },
    { φ : Fin γ.1.V ↪ Fin n // φ 0 = i }
  let e : Dom ≃ Cod :=
    { toFun := fun ⟨w, hw⟩ ↦
        let res := walkTupleEquiv hq i ⟨w, fun r ↦ (hw r).1⟩
        have hp := walkTupleEquiv_props hq i ⟨w, fun r ↦ (hw r).1⟩
        ⟨⟨res.1, hp.1.mpr (fun r ↦ (hw r).2.1), hp.2.1.mpr (fun r ↦ (hw r).2.2)⟩, res.2⟩
      invFun := fun ⟨⟨γ, hnb, hlf⟩, φ⟩ ↦
        let w := (walkTupleEquiv hq i).symm ⟨γ, φ⟩
        have hp := walkTupleEquiv_props hq i w
        have hγ_eq : (walkTupleEquiv hq i w).1 = γ :=
          congrArg Sigma.fst ((walkTupleEquiv hq i).apply_symm_apply ⟨γ, φ⟩)
        ⟨w.1, fun r ↦ ⟨w.2 r, hp.1.mp (hγ_eq.symm ▸ hnb) r, hp.2.1.mp (hγ_eq.symm ▸ hlf) r⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Sigma.eta]
        exact congrArg Subtype.val
          ((walkTupleEquiv hq i).symm_apply_apply ⟨w, fun r ↦ (hw r).1⟩)
      right_inv := fun ⟨⟨γ, hnb, hlf⟩, φ⟩ ↦ by
        dsimp only
        have hinv := (walkTupleEquiv hq i).apply_symm_apply ⟨γ, φ⟩
        exact Sigma.ext (Subtype.ext (congrArg Sigma.fst hinv)) (Sigma.ext_iff.mp hinv).2 }
  have hlhs : (∑ w ∈ Fintype.piFinset (fun _ : Fin q ↦ S),
      ∏ r : Fin q, ∏ s : Fin t, A (w r s.castSucc) (w r s.succ)) =
      ∑ x : Dom, ∏ r : Fin q, ∏ s : Fin t, A (x.1 r s.castSucc) (x.1 r s.succ) := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, fun r ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw r)).2⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, Fintype.mem_piFinset.mpr fun r ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw r⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ (fun _ ↦ rfl)
  have hrhs : (∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
        γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval A i) =
      ∑ y : Cod, ∏ r : Fin q, ∏ s : Fin t,
        A (y.2.1 (y.1.1.walk r s.castSucc)) (y.2.1 (y.1.1.walk r s.succ)) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, (Finset.mem_filter.mp hγ).2⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun ⟨γ, hγ⟩ ↦ ?_
    dsimp only [CanonicalTraversal.eval_eq]
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ (fun _ ↦ rfl)
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv e _ _ fun ⟨w, hw⟩ ↦ ?_
  have hback : ∀ r s, w r s = (e ⟨w, hw⟩).2.1 ((e ⟨w, hw⟩).1.1.walk r s) := fun r s ↦ by
    have h1 := congrFun (congrFun (congrArg Subtype.val
      ((walkTupleEquiv hq i).symm_apply_apply ⟨w, fun r ↦ (hw r).1⟩)) r) s
    rw [walkTupleEquiv_symm_apply] at h1
    exact h1.symm
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  dsimp only; rw [hback r s.castSucc, hback r s.succ]

/-- Exact walk-tuple expansion of `(nbWalkIter t A i - pathDiagramEval t A i) ^ q`. -/
theorem nbWalkIter_sub_path_pow_eq_sum_traversals {q t n : ℕ} (hq : 1 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ u : Fin n, A u u = 0) (i : Fin n) :
    (nbWalkIter t A i - pathDiagramEval t A i) ^ q =
      ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward), γ.eval A i := by
  rw [nbWalkIter_sub_pathDiagramEval_eq_sum_walks A hdiag t i]
  let S : Finset (Fin (t + 1) → Fin n) :=
    Finset.univ.filter fun w ↦ w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w ∧ ¬ Function.Injective w
  rw [← Finset.sum_filter, Finset.sum_pow']
  let Dom := { w : Fin q → Fin (t + 1) → Fin n //
    ∀ r : Fin q, w r 0 = i ∧ IsNBWalk (w r) ∧ IsLoopFreeWalk (w r) ∧ ¬ Function.Injective (w r) }
  let Cod := Σ γ : { γ : CanonicalTraversal q t //
      γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward },
    { φ : Fin γ.1.V ↪ Fin n // φ 0 = i }
  let e : Dom ≃ Cod :=
    { toFun := fun ⟨w, hw⟩ ↦
        let res := walkTupleEquiv hq i ⟨w, fun r ↦ (hw r).1⟩
        have hp := walkTupleEquiv_props hq i ⟨w, fun r ↦ (hw r).1⟩
        ⟨⟨res.1, hp.1.mpr (fun r ↦ (hw r).2.1), hp.2.1.mpr (fun r ↦ (hw r).2.2.1),
          hp.2.2.mpr (fun r ↦ (hw r).2.2.2)⟩, res.2⟩
      invFun := fun ⟨⟨γ, hnb, hlf, hnff⟩, φ⟩ ↦
        let w := (walkTupleEquiv hq i).symm ⟨γ, φ⟩
        have hp := walkTupleEquiv_props hq i w
        have hγ_eq : (walkTupleEquiv hq i w).1 = γ :=
          congrArg Sigma.fst ((walkTupleEquiv hq i).apply_symm_apply ⟨γ, φ⟩)
        ⟨w.1, fun r ↦ ⟨w.2 r, hp.1.mp (hγ_eq.symm ▸ hnb) r, hp.2.1.mp (hγ_eq.symm ▸ hlf) r,
          hp.2.2.mp (hγ_eq.symm ▸ hnff) r⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Sigma.eta]
        exact congrArg Subtype.val
          ((walkTupleEquiv hq i).symm_apply_apply ⟨w, fun r ↦ (hw r).1⟩)
      right_inv := fun ⟨⟨γ, hnb, hlf, hnff⟩, φ⟩ ↦ by
        dsimp only
        have hinv := (walkTupleEquiv hq i).apply_symm_apply ⟨γ, φ⟩
        exact Sigma.ext (Subtype.ext (congrArg Sigma.fst hinv)) (Sigma.ext_iff.mp hinv).2 }
  have hlhs : (∑ w ∈ Fintype.piFinset (fun _ : Fin q ↦ S),
      ∏ r : Fin q, ∏ s : Fin t, A (w r s.castSucc) (w r s.succ)) =
      ∑ x : Dom, ∏ r : Fin q, ∏ s : Fin t, A (x.1 r s.castSucc) (x.1 r s.succ) := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, fun r ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw r)).2⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, Fintype.mem_piFinset.mpr fun r ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw r⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ (fun _ ↦ rfl)
  have hrhs : (∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
        γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward), γ.eval A i) =
      ∑ y : Cod, ∏ r : Fin q, ∏ s : Fin t,
        A (y.2.1 (y.1.1.walk r s.castSucc)) (y.2.1 (y.1.1.walk r s.succ)) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, (Finset.mem_filter.mp hγ).2⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun ⟨γ, hγ⟩ ↦ ?_
    dsimp only [CanonicalTraversal.eval_eq]
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ (fun _ ↦ rfl)
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv e _ _ fun ⟨w, hw⟩ ↦ ?_
  have hback : ∀ r s, w r s = (e ⟨w, hw⟩).2.1 ((e ⟨w, hw⟩).1.1.walk r s) := fun r s ↦ by
    have h1 := congrFun (congrFun (congrArg Subtype.val
      ((walkTupleEquiv hq i).symm_apply_apply ⟨w, fun r ↦ (hw r).1⟩)) r) s
    rw [walkTupleEquiv_symm_apply] at h1
    exact h1.symm
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  dsimp only; rw [hback r s.castSucc, hback r s.succ]

/-- Exact moment decomposition for the non-backtracking walk iteration over
$\overline{\mathcal{W}}_t^q$. -/
theorem walk_decomposition_nbWalk_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (hq : 1 ≤ q) (i : Fin n) :
    ∫ ω, (nbWalkIter t (A ω) i) ^ q ∂P =
      ∑ γ ∈ calWBar q t, ∫ ω, γ.eval (A ω) i ∂P := by
  have hpt : ∀ ω, (nbWalkIter t (A ω) i) ^ q =
      ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A ω) i :=
    fun ω ↦ nbWalkIter_pow_eq_sum_traversals hq (A ω) (hA.2.2.1 ω) i
  simp_rw [hpt]
  rw [integral_finsetSum _ fun γ _ ↦ rademacher_traversal_eval_integrable hA hn γ i]
  symm
  refine Finset.sum_subset (fun γ hγ ↦ ?_) (fun γ hγ hnot ↦ ?_)
  · obtain ⟨_, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb, hlf⟩
  · obtain ⟨hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
    have hnot_even : ¬ γ.IsEven := fun he ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hnb, hlf⟩)
    rw [rademacher_traversal_eval_integral hA hn γ i, ite_eq_right (fun h ↦ hnot_even h.1)]

/-- **Claim `claim:walk-decomposition`** (`poly-iterations.tex`, for the non-backtracking walk
iteration `nbWalkIter`): under `IsRademacherWignerMatrix`,
$$\mathbb{E}\big[(y_{t,i} - Z_{t\text{-path}, i})^q\big] =
  \sum_{\gamma \in \mathcal{W}_t^q} \mathbb{E}[Z_{\gamma, i}].$$ -/
theorem walk_decomposition_nbWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (hq : 1 ≤ q) (i : Fin n) :
    ∫ ω, (nbWalkIter t (A ω) i - pathDiagramEval t (A ω) i) ^ q ∂P =
      ∑ γ ∈ calW q t, ∫ ω, γ.eval (A ω) i ∂P := by
  have hpt : ∀ ω, (nbWalkIter t (A ω) i - pathDiagramEval t (A ω) i) ^ q =
      ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal q t ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward), γ.eval (A ω) i :=
    fun ω ↦ nbWalkIter_sub_path_pow_eq_sum_traversals hq (A ω) (hA.2.2.1 ω) i
  simp_rw [hpt]
  rw [integral_finsetSum _ fun γ _ ↦ rademacher_traversal_eval_integrable hA hn γ i]
  symm
  refine Finset.sum_subset (fun γ hγ ↦ ?_) (fun γ hγ hnot ↦ ?_)
  · obtain ⟨_, hnb, hlf, hnff⟩ := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb, hlf, hnff⟩
  · obtain ⟨hnb, hlf, hnff⟩ := (Finset.mem_filter.mp hγ).2
    have hnot_even : ¬ γ.IsEven := fun he ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hnb, hlf, hnff⟩)
    rw [rademacher_traversal_eval_integral hA hn γ i, ite_eq_right (fun h ↦ hnot_even h.1)]

/-- Geometric tail bound: if $0 \le \rho \le 1/2$, then
$\sum_{r \in [a, b]} \rho^r \le 2 \rho^a$. -/
theorem sum_Icc_pow_le_two_mul {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (a b : ℕ) :
    ∑ r ∈ Finset.Icc a b, ρ ^ r ≤ 2 * ρ ^ a := by
  by_cases hab : a ≤ b
  · have hshift : ∑ r ∈ Finset.Icc a b, ρ ^ r =
        ρ ^ a * ∑ k ∈ Finset.range (b - a + 1), ρ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - a) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hr; omega
      · intro r₁ hr₁ r₂ hr₂ h; have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
      · intro k hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
          by omega⟩
      · intro r hr; rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp hr; omega
    rw [hshift]
    have hgeom : ∑ k ∈ Finset.range (b - a + 1), ρ ^ k ≤ 2 := by
      have h1m : 1 - ρ ≠ 0 := by linarith
      have h1m' : ρ - 1 ≠ 0 := by linarith
      have hsum := geom_sum_eq (by linarith : ρ ≠ 1) (b - a + 1)
      rw [hsum]
      have hnum : ρ ^ (b - a + 1) - 1 ≥ -1 := by linarith [pow_nonneg h0 (b - a + 1)]
      have hden : ρ - 1 ≤ -(1 / 2 : ℝ) := by linarith
      have hneg : -(ρ - 1) ≥ 1 / 2 := by linarith
      have hdiv : (ρ ^ (b - a + 1) - 1) / (ρ - 1) = (1 - ρ ^ (b - a + 1)) / (1 - ρ) := by
        field_simp [h1m, h1m']; ring
      rw [hdiv]
      rw [div_le_iff₀ (by linarith : 0 < 1 - ρ)]
      linarith [pow_nonneg h0 (b - a + 1)]
    nlinarith [pow_nonneg h0 a]
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

/-- Even-moment bound for `nbWalkIter t A i - pathDiagramEval t A i` (`q = 2 * k`, $k \ge 1$). -/
theorem nbWalkIter_sub_path_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) (i : Fin n)
    (hsmall : (48 * Real.exp 1 * ((2 * k * t : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2) :
    ∫ ω, (nbWalkIter t (A ω) i - pathDiagramEval t (A ω) i) ^ (2 * k) ∂P ≤
      2 * (48 * Real.exp 1 * ((2 * k * t : ℕ) : ℝ)) ^ (10 * k) *
        (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by
  let q := 2 * k
  have hq : 1 ≤ q := by omega
  have hqt : q * t = 2 * (k * t) := by dsimp only [q]; ring
  rw [walk_decomposition_nbWalk hA hn hq i]
  let excess : CanonicalTraversal q t → ℕ := fun γ ↦ (q * t - 2 * (γ.V - 1)) / 2
  have hmaps : ∀ γ ∈ calW q t, excess γ ∈ Finset.Icc k (k * t) := fun γ hγ ↦ by
    have hex := traversal_excess_ge hγ
    refine Finset.mem_Icc.mpr ⟨by dsimp only [excess]; omega, by dsimp only [excess]; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let B : ℝ := 48 * Real.exp 1 * ((q * t : ℕ) : ℝ)
  let ρ : ℝ := B ^ 6 * ((n - 1 : ℕ) : ℝ)⁻¹
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hρ_le : ρ ≤ 1 / 2 := by
    dsimp only [ρ, B, q]
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  calc ∑ r ∈ Finset.Icc k (k * t),
        ∑ γ ∈ (calW q t).filter (fun γ ↦ excess γ = r), ∫ ω, γ.eval (A ω) i ∂P
      ≤ ∑ r ∈ Finset.Icc k (k * t), B ^ (6 * r + 2 * q) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hsub : (calW q t).filter (fun γ ↦ excess γ = r) ⊆
            (calW q t).filter (fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r) := by
          intro γ hγ
          obtain ⟨hW, her⟩ := Finset.mem_filter.mp hγ
          have hex := traversal_excess_ge hW
          refine Finset.mem_filter.mpr ⟨hW, ?_⟩
          dsimp only [excess] at her ⊢; omega
        calc ∑ γ ∈ (calW q t).filter (fun γ ↦ excess γ = r), ∫ ω, γ.eval (A ω) i ∂P
            ≤ ∑ _γ ∈ (calW q t).filter (fun γ ↦ excess γ = r), (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              have hγ' := Finset.mem_filter.mp (hsub hγ)
              obtain ⟨he, hnb, hlf, _⟩ := (Finset.mem_filter.mp hγ'.1).2
              exact (walk_magnitude_bound hA hn i
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hnb, hlf⟩) hγ'.2).2
          _ = (((calW q t).filter (fun γ ↦ excess γ = r)).card : ℝ) *
                (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((calW q t).filter (fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r)).card : ℝ) *
                (((n - 1 : ℕ) : ℝ)⁻¹) ^ r :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                (by positivity)
          _ ≤ B ^ (6 * r + 2 * q) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r :=
              mul_le_mul_of_nonneg_right (walk_number_bound hq ht r) (by positivity)
    _ = B ^ (2 * q) * ∑ r ∈ Finset.Icc k (k * t), ρ ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hstep : B ^ (6 * r + 2 * q) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r =
            B ^ (2 * q) * (B ^ 6 * ((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
          rw [mul_pow (B ^ 6), ← pow_mul, add_comm (6 * r) (2 * q), pow_add, mul_assoc]
        exact hstep
    _ ≤ B ^ (2 * q) * (2 * ρ ^ k) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul (by positivity) hρ_le k (k * t))
          (by positivity)
    _ = 2 * B ^ (10 * k) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by
        have hstep : B ^ (2 * q) * (2 * (B ^ 6 * ((n - 1 : ℕ) : ℝ)⁻¹) ^ k) =
            2 * B ^ (10 * k) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by
          rw [mul_pow (B ^ 6), ← pow_mul]
          have h10 : 2 * q + 6 * k = 10 * k := by dsimp only [q]; omega
          calc B ^ (2 * q) * (2 * (B ^ (6 * k) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k))
              = 2 * (B ^ (2 * q) * B ^ (6 * k)) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by ring
            _ = 2 * B ^ (10 * k) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by rw [← pow_add, h10]
        exact hstep

/-- Fourth-moment bound for `nbWalkIter t A i` using `walk_number_bound_bar`. -/
theorem nbWalkIter_fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 2 ≤ n) (i : Fin n)
    (hsmall : (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2) :
    ∫ ω, (nbWalkIter t (A ω) i) ^ 4 ∂P ≤
      2 * (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 8 := by
  have : IsProbabilityMeasure P := hA.1
  cases t with
  | zero =>
    simp only [nbWalkIter_zero, one_pow, integral_const, probReal_univ, one_smul]
    have hB : (1 : ℝ) ≤ 48 * Real.exp 1 * ((4 * (0 + 1) : ℕ) : ℝ) := by
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      push_cast; nlinarith
    have hpow : (1 : ℝ) ≤ (48 * Real.exp 1 * ((4 * (0 + 1) : ℕ) : ℝ)) ^ 8 := one_le_pow₀ hB
    linarith
  | succ t' =>
    let t := t' + 1
    have ht : 1 ≤ t := by omega
    rw [walk_decomposition_nbWalk_raw hA hn (by omega : 1 ≤ 4) i]
    let excess : CanonicalTraversal 4 t → ℕ := fun γ ↦ (4 * t - 2 * (γ.V - 1)) / 2
    have hmaps : ∀ γ ∈ calWBar 4 t, excess γ ∈ Finset.Icc 0 (2 * t) := fun γ _ ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only [excess]; omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    let B : ℝ := 48 * Real.exp 1 * ((4 * t : ℕ) : ℝ)
    let B' : ℝ := 48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)
    have hBB' : B ≤ B' := by
      dsimp only [B, B']
      have : ((4 * t : ℕ) : ℝ) ≤ ((4 * (t + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 4 * t ≤ 4 * (t + 1))
      exact mul_le_mul_of_nonneg_left this (by positivity)
    let ρ : ℝ := B ^ 6 * ((n - 1 : ℕ) : ℝ)⁻¹
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hρ_le : ρ ≤ 1 / 2 := by
      dsimp only [ρ]
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      calc B ^ 6 ≤ B' ^ 6 := pow_le_pow_left₀ (by positivity) hBB' 6
        _ ≤ ((n - 1 : ℕ) : ℝ) / 2 := hsmall
        _ = 1 / 2 * ((n - 1 : ℕ) : ℝ) := by ring
    calc ∑ r ∈ Finset.Icc 0 (2 * t),
          ∑ γ ∈ (calWBar 4 t).filter (fun γ ↦ excess γ = r), ∫ ω, γ.eval (A ω) i ∂P
        ≤ ∑ r ∈ Finset.Icc 0 (2 * t), B ^ (6 * r + 8) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hsub : (calWBar 4 t).filter (fun γ ↦ excess γ = r) ⊆
              (calWBar 4 t).filter (fun γ ↦ 4 * t - 2 * (γ.V - 1) = 2 * r) := by
            intro γ hγ
            obtain ⟨hW, her⟩ := Finset.mem_filter.mp hγ
            have hex := traversal_excess_ge_bar hW
            exact Finset.mem_filter.mpr ⟨hW, by dsimp only [excess] at her ⊢; omega⟩
          calc ∑ γ ∈ (calWBar 4 t).filter (fun γ ↦ excess γ = r), ∫ ω, γ.eval (A ω) i ∂P
              ≤ ∑ _γ ∈ (calWBar 4 t).filter (fun γ ↦ excess γ = r), (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
                refine Finset.sum_le_sum fun γ hγ ↦ ?_
                have hγ' := Finset.mem_filter.mp (hsub hγ)
                exact (walk_magnitude_bound hA hn i hγ'.1 hγ'.2).2
            _ = (((calWBar 4 t).filter (fun γ ↦ excess γ = r)).card : ℝ) *
                  (((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((calWBar 4 t).filter (fun γ ↦ 4 * t - 2 * (γ.V - 1) = 2 * r)).card : ℝ) *
                  (((n - 1 : ℕ) : ℝ)⁻¹) ^ r :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                  (by positivity)
            _ ≤ B ^ (6 * r + 8) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r :=
                mul_le_mul_of_nonneg_right (walk_number_bound_bar (by omega) ht r) (by positivity)
      _ = B ^ 8 * ∑ r ∈ Finset.Icc 0 (2 * t), ρ ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hstep : B ^ (6 * r + 8) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ r =
              B ^ 8 * (B ^ 6 * ((n - 1 : ℕ) : ℝ)⁻¹) ^ r := by
            rw [mul_pow (B ^ 6), ← pow_mul, add_comm (6 * r) 8, pow_add, mul_assoc]
          exact hstep
      _ ≤ B ^ 8 * (2 * ρ ^ 0) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul (by positivity) hρ_le 0 (2 * t))
            (by positivity)
      _ = 2 * B ^ 8 := by ring
      _ ≤ 2 * B' ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBB' 8) (by norm_num)

/-! ### Section 3: Algebraic Recurrence for `nbWalkIter` and Counterexample -/

/-- One-step message identity:
`nbMsg (t + 1) A u v = nbWalkIter (t + 1) A v - A v u * nbMsg t A v u`. -/
theorem nbMsg_succ_eq_nbWalkIter_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (u v : Fin n) :
    nbMsg (t + 1) A u v = nbWalkIter (t + 1) A v - A v u * nbMsg t A v u := by
  rw [nbMsg_succ, nbWalkIter_succ, Finset.sum_erase_eq_sub (Finset.mem_univ u)]

/-- Exact linear recurrence for `nbWalkIter` on any symmetric matrix with zero diagonal and
constant off-diagonal squares $A_{ij}^2 = \beta = (n - 1)^{-1}$ ($n \ge 2$). -/
theorem nbWalkIter_recurrence {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hsq : ∀ i j, i ≠ j → A i j ^ 2 = ((n - 1 : ℕ) : ℝ)⁻¹) :
    (∀ i, nbWalkIter 0 A i = 1) ∧
    (∀ i, nbWalkIter 1 A i = (A *ᵥ (1 : Fin n → ℝ)) i) ∧
    (∀ i, nbWalkIter 2 A i = (A *ᵥ nbWalkIter 1 A) i - nbWalkIter 0 A i) ∧
    (∀ (m : ℕ) (i : Fin n),
      nbWalkIter (m + 3) A i =
        (A *ᵥ nbWalkIter (m + 2) A) i -
          (1 - ((n - 1 : ℕ) : ℝ)⁻¹) * nbWalkIter (m + 1) A i) := by
  let β : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (by omega : n - 1 ≠ 0)
  have hstep : ∀ (t : ℕ) (i : Fin n),
      nbWalkIter (t + 2) A i =
        (A *ᵥ nbWalkIter (t + 1) A) i - β * ∑ k ∈ Finset.univ.erase i, nbMsg t A k i := by
    intro t i
    rw [nbWalkIter_succ]
    simp_rw [nbMsg_succ_eq_nbWalkIter_sub, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_mul, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [hsym k i, ← mul_assoc, ← sq, hsq i k hki.symm]
  have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = ((n - 1 : ℕ) : ℝ) := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  refine ⟨fun _ ↦ rfl, fun i ↦ by simp [nbWalkIter_succ, nbMsg_zero, Matrix.mulVec, dotProduct],
    fun i ↦ ?_, fun m i ↦ ?_⟩
  · rw [hstep 0 i]
    simp only [nbMsg_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard i]
    have h1 : β * ((n - 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hne
    rw [h1, nbWalkIter_zero]
  · rw [hstep (m + 1) i]
    have hsum : ∑ k ∈ Finset.univ.erase i, nbMsg (m + 1) A k i =
        (((n - 1 : ℕ) : ℝ) - 1) * nbWalkIter (m + 1) A i := by
      simp_rw [nbMsg_succ_eq_nbWalkIter_sub, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hcard i]
      have hsub : ∑ k ∈ Finset.univ.erase i, A i k * nbMsg m A i k = nbWalkIter (m + 1) A i := by
        rw [nbWalkIter_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          hdiag i, zero_mul, zero_add]
      rw [hsub]; ring
    rw [hsum, ← mul_assoc]
    congr 2
    dsimp only [β]
    rw [mul_sub, inv_mul_cancel₀ hne, mul_one]

/-- **Counterexample to Claim `claim:walk-decomposition` for `debiasedPowerIter`** ($n = 3, t = 3,
q = 2$): for any $3 \times 3$ Rademacher symmetric matrix $A$, `pathDiagramEval 3 A 0 = 0`,
$$\mathbb{E}\big[(x_{3,0} - Z_{3\text{-path},0})^2\big] = \frac{3}{4} \neq \frac{1}{2}
  = \sum_{\gamma \in \mathcal{W}_3^2} \mathbb{E}[Z_{\gamma, 0}].$$ -/
theorem debiasedPowerIter_walk_decomposition_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsRademacherWignerMatrix P 3 A) :
    ∫ ω, (debiasedPowerIter 3 (A ω) 0 - pathDiagramEval 3 (A ω) 0) ^ 2 ∂P = 3 / 4 ∧
    (∑ γ ∈ calW 2 3, ∫ ω, γ.eval (A ω) 0 ∂P) = 1 / 2 ∧
    ∫ ω, (debiasedPowerIter 3 (A ω) 0 - pathDiagramEval 3 (A ω) 0) ^ 2 ∂P ≠
      ∑ γ ∈ calW 2 3, ∫ ω, γ.eval (A ω) 0 ∂P := by
  have : IsProbabilityMeasure P := hA.1
  have hpath0 : ∀ ω, pathDiagramEval 3 (A ω) 0 = 0 := fun ω ↦ by
    simp only [pathDiagramEval_eq]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    exact absurd (Fintype.card_le_of_injective φ φ.injective) (by simp)
  have hβ : (((3 - 1 : ℕ) : ℝ)⁻¹) = 1 / 2 := by norm_num
  have hae_sq := rademacher_matrix_ae_sq_offdiag hA (by omega : 2 ≤ 3)
  have hpt : ∀ᵐ ω ∂P,
      nbWalkIter 3 (A ω) 0 = 2 * A ω 0 1 * A ω 0 2 * A ω 1 2 ∧
      debiasedPowerIter 3 (A ω) 0 =
        2 * A ω 0 1 * A ω 0 2 * A ω 1 2 - (1 / 2) * A ω 0 1 - (1 / 2) * A ω 0 2 := by
    filter_upwards [hae_sq] with ω hsq
    have hs01 : A ω 0 1 ^ 2 = 1 / 2 := by rw [hsq 0 1 (by decide), hβ]
    have hs02 : A ω 0 2 ^ 2 = 1 / 2 := by rw [hsq 0 2 (by decide), hβ]
    have hs12 : A ω 1 2 ^ 2 = 1 / 2 := by rw [hsq 1 2 (by decide), hβ]
    have h10 : A ω 1 0 = A ω 0 1 := hA.2.1 ω 1 0
    have h20 : A ω 2 0 = A ω 0 2 := hA.2.1 ω 2 0
    have h21 : A ω 2 1 = A ω 1 2 := hA.2.1 ω 2 1
    have hd0 : A ω 0 0 = 0 := hA.2.2.1 ω 0
    have hd1 : A ω 1 1 = 0 := hA.2.2.1 ω 1
    have hd2 : A ω 2 2 = 0 := hA.2.2.1 ω 2
    have hrec := nbWalkIter_recurrence (by omega : 2 ≤ 3) (A ω) (hA.2.1 ω) (hA.2.2.1 ω) hsq
    have hx1 : ∀ i : Fin 3, debiasedPowerIter 1 (A ω) i = ∑ j : Fin 3, A ω i j := fun _ ↦ rfl
    have hy1 : ∀ i : Fin 3, nbWalkIter 1 (A ω) i = ∑ j : Fin 3, A ω i j := fun i ↦ by
      simp [nbWalkIter_succ, nbMsg_zero]
    have hx2 : ∀ i : Fin 3, debiasedPowerIter 2 (A ω) i = nbWalkIter 2 (A ω) i := fun i ↦ by
      rw [hrec.2.2.1 i, debiasedPowerIter_add_two, debiasedPowerIter_zero, hrec.1 i]
      simp [Matrix.mulVec, dotProduct, hx1, hy1]
    have hsum3 : ∀ f : Fin 3 → ℝ, ∑ j : Fin 3, f j = f 0 + f 1 + f 2 := fun f ↦ by
      rw [Fin.sum_univ_three]
    have hy2_1 : nbWalkIter 2 (A ω) 1 = A ω 0 2 * (A ω 0 1 + A ω 1 2) := by
      rw [hrec.2.2.1 1, hrec.1 1]
      simp only [Matrix.mulVec, dotProduct, hy1, hsum3, hd0, hd1, hd2, h10, h20, h21]
      linear_combination hs01 + hs12
    have hy2_2 : nbWalkIter 2 (A ω) 2 = A ω 0 1 * (A ω 0 2 + A ω 1 2) := by
      rw [hrec.2.2.1 2, hrec.1 2]
      simp only [Matrix.mulVec, dotProduct, hy1, hsum3, hd0, hd1, hd2, h10, h20, h21]
      linear_combination hs02 + hs12
    have hy3 : nbWalkIter 3 (A ω) 0 = 2 * A ω 0 1 * A ω 0 2 * A ω 1 2 := by
      rw [hrec.2.2.2 0 0, hβ]
      simp only [Matrix.mulVec, dotProduct, hsum3, hd0, hy2_1, hy2_2, hy1]
      linear_combination A ω 0 2 * hs01 + A ω 0 1 * hs02
    have hx3 : debiasedPowerIter 3 (A ω) 0 =
        2 * A ω 0 1 * A ω 0 2 * A ω 1 2 - (1 / 2) * A ω 0 1 - (1 / 2) * A ω 0 2 := by
      rw [debiasedPowerIter_add_two]
      simp only [hsum3, hd0, hx2, hy2_1, hy2_2, hx1]
      linear_combination A ω 0 2 * hs01 + A ω 0 1 * hs02
    exact ⟨hy3, hx3⟩
  have hnb_int : (∑ γ ∈ calW 2 3, ∫ ω, γ.eval (A ω) 0 ∂P) = 1 / 2 := by
    rw [← walk_decomposition_nbWalk hA (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) 0]
    have hae_val : ∀ᵐ ω ∂P, (nbWalkIter 3 (A ω) 0 - pathDiagramEval 3 (A ω) 0) ^ 2 = 1 / 2 := by
      filter_upwards [hpt, hae_sq] with ω ⟨hy3, _⟩ hsq
      rw [hpath0 ω, sub_zero, hy3]
      have hs01 : A ω 0 1 ^ 2 = 1 / 2 := by rw [hsq 0 1 (by decide), hβ]
      have hs02 : A ω 0 2 ^ 2 = 1 / 2 := by rw [hsq 0 2 (by decide), hβ]
      have hs12 : A ω 1 2 ^ 2 = 1 / 2 := by rw [hsq 1 2 (by decide), hβ]
      have hsq_prod : (2 * A ω 0 1 * A ω 0 2 * A ω 1 2) ^ 2 =
          4 * A ω 0 1 ^ 2 * A ω 0 2 ^ 2 * A ω 1 2 ^ 2 := by ring
      rw [hsq_prod, hs01, hs02, hs12]; norm_num
    rw [integral_congr_ae hae_val, integral_const, probReal_univ, one_smul]
  have hpair_zero : ∀ {u₁ v₁ u₂ v₂ : Fin 3}, u₁ < v₁ → u₂ < v₂ → (u₁, v₁) ≠ (u₂, v₂) →
      ∫ ω, A ω u₁ v₁ * A ω u₂ v₂ ∂P = 0 := by
    intro u₁ v₁ u₂ v₂ h1 h2 hne
    let p₁ : UpperPair 3 := ⟨(u₁, v₁), h1⟩
    let p₂ : UpperPair 3 := ⟨(u₂, v₂), h2⟩
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (congrArg Subtype.val h)
    let m : UpperPair 3 → ℕ := fun p ↦ if p = p₁ ∨ p = p₂ then 1 else 0
    have hprod : ∀ ω, A ω u₁ v₁ * A ω u₂ v₂ = ∏ p : UpperPair 3, A ω p.1.1 p.1.2 ^ m p := by
      intro ω
      rw [← Finset.prod_subset (s₁ := {p₁, p₂}) (Finset.subset_univ _)]
      · rw [Finset.prod_pair hp_ne]; simp [m, p₁, p₂]
      · intro p _ hp
        have hnot : ¬ (p = p₁ ∨ p = p₂) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hp
        simp [m, hnot]
    simp_rw [hprod]
    rw [rademacher_integral_prod_upper hA m]
    exact Finset.prod_eq_zero (Finset.mem_univ p₁) (by
      have hm1 : m p₁ = 1 := by simp [m]
      rw [hm1, rademacher_entry_integral_pow hA (by omega : 2 ≤ 3) p₁.2 1]
      simp)
  have hdp_int : ∫ ω, (debiasedPowerIter 3 (A ω) 0 - pathDiagramEval 3 (A ω) 0) ^ 2 ∂P = 3 / 4 := by
    have hae_val : ∀ᵐ ω ∂P,
        (debiasedPowerIter 3 (A ω) 0 - pathDiagramEval 3 (A ω) 0) ^ 2 =
          3 / 4 - A ω 0 2 * A ω 1 2 - A ω 0 1 * A ω 1 2 + (1 / 2) * (A ω 0 1 * A ω 0 2) := by
      filter_upwards [hpt, hae_sq] with ω ⟨_, hx3⟩ hsq
      rw [hpath0 ω, sub_zero, hx3]
      have hs01 : A ω 0 1 ^ 2 = 1 / 2 := by rw [hsq 0 1 (by decide), hβ]
      have hs02 : A ω 0 2 ^ 2 = 1 / 2 := by rw [hsq 0 2 (by decide), hβ]
      have hs12 : A ω 1 2 ^ 2 = 1 / 2 := by rw [hsq 1 2 (by decide), hβ]
      linear_combination
        (4 * A ω 0 2 ^ 2 * A ω 1 2 ^ 2 + 1 / 4 - 2 * A ω 0 2 * A ω 1 2) * hs01 +
        (2 * A ω 1 2 ^ 2 + 1 / 4 - 2 * A ω 0 1 * A ω 1 2) * hs02 +
        hs12
    rw [integral_congr_ae hae_val]
    have hint_pair : ∀ (u₁ v₁ u₂ v₂ : Fin 3),
        Integrable (fun ω ↦ A ω u₁ v₁ * A ω u₂ v₂) P := fun u₁ v₁ u₂ v₂ ↦ by
      have h := rademacher_prod_integrable hA (by omega : 2 ≤ 3)
        (Finset.univ : Finset (Fin 2)) (fun k ↦ if k = 0 then u₁ else u₂)
        (fun k ↦ if k = 0 then v₁ else v₂)
      simpa [Fin.prod_univ_two] using h
    have hi1 : Integrable (fun _ : Ω ↦ (3 / 4 : ℝ)) P := integrable_const (3 / 4 : ℝ)
    have hi2 : Integrable (fun ω ↦ (3 / 4 : ℝ) - A ω 0 2 * A ω 1 2) P :=
      hi1.sub (hint_pair 0 2 1 2)
    have hi3 : Integrable (fun ω ↦ (3 / 4 : ℝ) - A ω 0 2 * A ω 1 2 - A ω 0 1 * A ω 1 2) P :=
      hi2.sub (hint_pair 0 1 1 2)
    have hi4 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (A ω 0 1 * A ω 0 2)) P :=
      (hint_pair 0 1 0 2).const_mul (1 / 2 : ℝ)
    rw [integral_add hi3 hi4, integral_sub hi2 (hint_pair 0 1 1 2),
      integral_sub hi1 (hint_pair 0 2 1 2),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      hpair_zero (by decide) (by decide) (by decide),
      hpair_zero (by decide) (by decide) (by decide),
      hpair_zero (by decide) (by decide) (by decide)]
    norm_num
  exact ⟨hdp_int, hnb_int, by rw [hdp_int, hnb_int]; norm_num⟩


end Papers.arxiv_2404_07881

end
