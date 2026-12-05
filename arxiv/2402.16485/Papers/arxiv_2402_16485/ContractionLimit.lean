module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2402_16485.TensorBernstein

import Mathlib.Analysis.Convex.Mul

/-!
# Agratini–Rus Contraction Proof, Jachymski's Theorem, Theorem A, and Sikkema's Theorem

Formalization of Section 2 (together with bivariate Theorem A and Sikkema's univariate theorem from
Section 1) of Ana-Maria Acu and Heiner Gonska,
*Overiteration of $d$-variate tensor product Bernstein operators: a quantitative result*
(`arXiv:2402.16485v1`):

1. **Vertex fibers (`vertexFiber`)**: closedness, nonemptiness, forward invariance under
   `mvBernsteinOp l` when `∀ δ, 1 ≤ l δ`, non-surjectivity onto `vertexFiber α` for `1 ≤ d`,
   covering of `C([0, 1]^d, ℝ)`, and disjointness.
2. **Corner-weight lower bound & contraction**: exact minimum `(∏ δ, 2 ^ (l δ - 1))⁻¹` at
   `(1/2, …, 1/2)` (`prod_pow_add_one_sub_pow_ge`), the contraction norm estimate on
   `vertexFiber α`, and `ContractingWith` (`contractingWith_mvBernsteinOp_vertexFiber`).
3. **Overiteration limit theorems**: fixed-point identity `mvBernsteinOp_mvLimitOp`, Jachymski's
   $d$-variate overiteration theorem (`tendsto_iterate_mvBernsteinOp_mvLimitOp`),
   bivariate Theorem A (`bivHomeomorphFin2`, `bivLinearIsometryEquiv`, `bivBernsteinOp`,
   `bivLimitOp`, `bivLimitOp_apply_bilinear`, `bivLimitOp_apply_matrix`,
   `tendsto_iterate_bivBernsteinOp_bivLimitOp`), and Sikkema's 1966 univariate overiteration theorem
   for arbitrary functions `unitInterval → ℝ` (`tendstoUniformly_iterate_bernsteinRawOp`).

## Main declarations

- Vertex fibers & non-surjectivity: `Papers.arxiv_2402_16485.vertexFiber`,
  `Papers.arxiv_2402_16485.isClosed_vertexFiber`, `Papers.arxiv_2402_16485.nonempty_vertexFiber`,
  `Papers.arxiv_2402_16485.mvBernsteinOp_eval_cubeVertex`,
  `Papers.arxiv_2402_16485.mapsTo_mvBernsteinOp_vertexFiber`,
  `Papers.arxiv_2402_16485.not_surjOn_mvBernsteinOp_vertexFiber`,
  `Papers.arxiv_2402_16485.iUnion_vertexFiber_eq_univ`,
  `Papers.arxiv_2402_16485.disjoint_vertexFiber`.
- Contraction & $d$-variate limit: `Papers.arxiv_2402_16485.prod_pow_add_one_sub_pow_ge`,
  `Papers.arxiv_2402_16485.prod_pow_add_one_sub_pow_half`,
  `Papers.arxiv_2402_16485.norm_mvBernsteinOp_sub_le_of_mem_vertexFiber`,
  `Papers.arxiv_2402_16485.contractingWith_mvBernsteinOp_vertexFiber`,
  `Papers.arxiv_2402_16485.mvBernsteinOp_mvLimitOp`,
  `Papers.arxiv_2402_16485.mvLimitOp_mem_vertexFiber`,
  `Papers.arxiv_2402_16485.tendsto_iterate_mvBernsteinOp_mvLimitOp`.
- Bivariate Theorem A & Sikkema: `Papers.arxiv_2402_16485.bivHomeomorphFin2`,
  `Papers.arxiv_2402_16485.bivLinearIsometryEquiv`, `Papers.arxiv_2402_16485.bivBernsteinOp`,
  `Papers.arxiv_2402_16485.bivLinearIsometryEquiv_bivBernsteinOp`,
  `Papers.arxiv_2402_16485.bivLimitOp`,
  `Papers.arxiv_2402_16485.bivLimitOp_eq_bivBernsteinOp_one_one`,
  `Papers.arxiv_2402_16485.bivLimitOp_apply_bilinear`,
  `Papers.arxiv_2402_16485.bivLimitOp_apply_matrix`,
  `Papers.arxiv_2402_16485.tendsto_iterate_bivBernsteinOp_bivLimitOp`,
  `Papers.arxiv_2402_16485.tendstoUniformly_iterate_bernsteinRawOp`.

## Source correspondence

From `Acu_Gonska.tex` (`arXiv:2402.16485v1`):
- Section 1 (Sikkema's 1966 theorem): `tendstoUniformly_iterate_bernsteinRawOp`.
- Section 1 (Theorem A): `bivBernsteinOp`, `bivLimitOp`, `bivLimitOp_apply_bilinear`,
  `bivLimitOp_apply_matrix`, `bivLimitOp_eq_bivBernsteinOp_one_one`,
  `tendsto_iterate_bivBernsteinOp_bivLimitOp`.
- Section 2 (vertex fibers (a)–(c), contraction bound, Theorem 2.1): `vertexFiber`,
  `isClosed_vertexFiber`, `mapsTo_mvBernsteinOp_vertexFiber`, `iUnion_vertexFiber_eq_univ`,
  `disjoint_vertexFiber`, `prod_pow_add_one_sub_pow_ge`,
  `norm_mvBernsteinOp_sub_le_of_mem_vertexFiber`, `contractingWith_mvBernsteinOp_vertexFiber`,
  `mvBernsteinOp_mvLimitOp`, `tendsto_iterate_mvBernsteinOp_mvLimitOp`.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval Polynomial Matrix NNReal

namespace Papers.arxiv_2402_16485

open ContinuousMap

section VertexFibersAndContraction

/-- The vertex fiber `X_α = {f ∈ C([0, 1]^d, ℝ) | ∀ v ∈ {0, 1}^d, f v = α v}`. -/
def vertexFiber {d : ℕ} (α : (Fin d → unitInterval) → ℝ) : Set C(Fin d → unitInterval, ℝ) :=
  {f | ∀ v ∈ cubeVertices d, f v = α v}

/-- Definitional equation for `ContinuousMap.vertexFiber`. -/
lemma vertexFiber_def {d : ℕ} (α : (Fin d → unitInterval) → ℝ) :
    vertexFiber α = {f | ∀ v ∈ cubeVertices d, f v = α v} := rfl

/-- Membership characterization for `ContinuousMap.vertexFiber`. -/
@[simp, grind =]
theorem mem_vertexFiber_iff {d : ℕ} {α : (Fin d → unitInterval) → ℝ}
    {f : C(Fin d → unitInterval, ℝ)} :
    f ∈ vertexFiber α ↔ ∀ v ∈ cubeVertices d, f v = α v := Iff.rfl

/-- Each vertex fiber `vertexFiber α` is a closed subset of `C([0, 1]^d, ℝ)`. -/
theorem isClosed_vertexFiber {d : ℕ} (α : (Fin d → unitInterval) → ℝ) :
    IsClosed (vertexFiber α) := by
  have heq : vertexFiber α =
      ⋂ v ∈ cubeVertices d, {f : C(Fin d → unitInterval, ℝ) | f v = α v} := by ext f; simp
  rw [heq]; exact isClosed_biInter fun v _ ↦ isClosed_eq (continuous_eval_const v) continuous_const

/-- Each vertex fiber `vertexFiber α` is nonempty (witnessed by multiaffine interpolation). -/
theorem nonempty_vertexFiber {d : ℕ} (α : (Fin d → unitInterval) → ℝ) :
    (vertexFiber α).Nonempty := by
  let g : C(Fin d → unitInterval, ℝ) :=
    ∑ ε ∈ cubeVertices d, α ε •
      ⟨fun x ↦ ∏ δ : Fin d, (if ε δ = 0 then 1 - (x δ : ℝ) else (x δ : ℝ)),
        continuous_finsetProd Finset.univ fun δ _ ↦ by
          by_cases h0 : ε δ = 0
          · simp only [h0, ↓reduceIte]
            exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply δ))
          · simp only [h0, ↓reduceIte]
            exact continuous_subtype_val.comp (continuous_apply δ)⟩
  refine ⟨g, fun v hv ↦ ?_⟩; rw [mem_cubeVertices_iff] at hv
  simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · have hprod : ∏ δ : Fin d, (if v δ = 0 then 1 - (v δ : ℝ) else (v δ : ℝ)) = 1 :=
      Finset.prod_eq_one fun δ _ ↦ by
        rcases hv δ with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [hprod, mul_one]
  · intro ε hε hne
    have hex : ∃ δ : Fin d, ε δ ≠ v δ := by by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨δ, hδ⟩ := hex; rw [mem_cubeVertices_iff] at hε
    have hzero : (if ε δ = 0 then 1 - (v δ : ℝ) else (v δ : ℝ)) = 0 := by
      rcases hε δ with hε0 | hε1 <;> rcases hv δ with hv0 | hv1
      · exact absurd (hε0.trans hv0.symm) hδ
      · simp [hε0, hv1]
      · simp [hε1, hv0]
      · exact absurd (hε1.trans hv1.symm) hδ
    rw [Finset.prod_eq_zero (Finset.mem_univ δ) hzero, mul_zero]
  · intro h; exact absurd ((mem_cubeVertices_iff).mpr hv) h

private lemma bernstein_at_zero_or_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1))
    {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    bernstein n k t = if bernstein.z k = t then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  rcases ht with rfl | rfl
  · by_cases hk : k = 0
    · subst hk; simp [bernstein.z_zero, bernstein_apply]
    · have hkval : (k : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hk
      have hzne : bernstein.z k ≠ 0 := fun h ↦ hkval <| Nat.cast_eq_zero.mp <|
        (div_eq_zero_iff.mp (congrArg Subtype.val h)).resolve_right (Nat.cast_ne_zero.mpr hn0)
      simp [hzne, bernstein_apply, hkval]
  · by_cases hk : k = Fin.last n
    · subst hk; simp [bernstein.z_last hn0, bernstein_apply]
    · have hklt : (k : ℕ) < n :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hk (Fin.ext h))
      have hzne : bernstein.z k ≠ 1 := fun h ↦ by
        have : (k : ℕ) = n := Nat.cast_inj.mp
          ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hn0)).mp (congrArg Subtype.val h))
        omega
      simp [hzne, bernstein_apply, show n - (k : ℕ) ≠ 0 by omega]

/-- Vertex interpolation of `mvBernsteinOp l` when `∀ δ, 1 ≤ l δ`. -/
theorem mvBernsteinOp_eval_cubeVertex {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (f : C(Fin d → unitInterval, ℝ)) {v : Fin d → unitInterval} (hv : v ∈ cubeVertices d) :
    mvBernsteinOp l f v = f v := by
  rw [mvBernsteinOp_apply_eq_sum_prod]; rw [mem_cubeVertices_iff] at hv
  let i₀ : (δ : Fin d) → Fin (l δ + 1) := fun δ ↦ if v δ = 0 then 0 else Fin.last (l δ)
  have hi₀ : (fun δ ↦ bernstein.z (i₀ δ)) = v := funext fun δ ↦ by
    rcases hv δ with h0 | h1
    · simp [i₀, h0, bernstein.z_zero]
    · simp [i₀, h1, bernstein.z_last (show l δ ≠ 0 by have := hl δ; omega)]
  rw [Finset.sum_eq_single i₀]
  · have hprod : ∏ δ : Fin d, bernstein (l δ) (i₀ δ) (v δ) = 1 :=
      Finset.prod_eq_one fun δ _ ↦ by
        rw [bernstein_at_zero_or_one (hl δ) (i₀ δ) (hv δ), congrFun hi₀ δ]; simp
    rw [hi₀, hprod, mul_one]
  · intro i _ hine
    have hex : ∃ δ : Fin d, bernstein.z (i δ) ≠ v δ := by
      by_contra h; push Not at h; apply hine; funext δ
      have hδ := h δ; have hlr : (l δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hl δ; omega)
      rcases hv δ with h0 | h1
      · have hv0 : ((i δ : ℕ) : ℝ) / (l δ : ℝ) = 0 := by
          simpa [bernstein.z] using congrArg Subtype.val (hδ.trans h0)
        have hi0 : (i δ : ℕ) = 0 := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hv0).resolve_right hlr)
        exact Fin.ext (by simp [i₀, h0, hi0])
      · have hv1 : ((i δ : ℕ) : ℝ) / (l δ : ℝ) = 1 := by
          simpa [bernstein.z] using congrArg Subtype.val (hδ.trans h1)
        have hil : (i δ : ℕ) = l δ := Nat.cast_inj.mp ((div_eq_one_iff_eq hlr).mp hv1)
        exact Fin.ext (by simp [i₀, h1, hil])
    obtain ⟨δ, hδ⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ δ)
      (by rw [bernstein_at_zero_or_one (hl δ) (i δ) (hv δ)]; simp [hδ]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Forward invariance of each vertex fiber `vertexFiber α` under `mvBernsteinOp l` when
`∀ δ, 1 ≤ l δ`. -/
theorem mapsTo_mvBernsteinOp_vertexFiber {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (α : (Fin d → unitInterval) → ℝ) :
    Set.MapsTo (mvBernsteinOp l) (vertexFiber α) (vertexFiber α) := fun f hf v hv ↦ by
  rw [mvBernsteinOp_eval_cubeVertex hl f hv]; exact hf v hv

/-- Non-surjectivity on each vertex fiber for `1 ≤ d` and `∀ δ, 1 ≤ l δ`. -/
theorem not_surjOn_mvBernsteinOp_vertexFiber {d : ℕ} (hd : 1 ≤ d) {l : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (α : (Fin d → unitInterval) → ℝ) :
    ¬ Set.SurjOn (mvBernsteinOp l) (vertexFiber α) (vertexFiber α) := by
  intro hsurj; obtain ⟨f₀, hf₀⟩ := nonempty_vertexFiber α
  let i₀ : Fin d := ⟨0, hd⟩; let m : ℕ := l i₀
  let g : C(Fin d → unitInterval, ℝ) :=
    mvLimitOp d f₀ +
      ⟨fun x ↦ (x i₀ : ℝ) ^ (m + 1) - (x i₀ : ℝ),
        ((continuous_subtype_val.comp (continuous_apply i₀)).pow (m + 1)).sub
          (continuous_subtype_val.comp (continuous_apply i₀))⟩
  have hg_mem : g ∈ vertexFiber α := fun v hv ↦ by
    have hlim : mvLimitOp d f₀ v = α v := by
      rw [mvLimitOp_def, mvBernsteinOp_eval_cubeVertex (fun _ ↦ le_rfl) f₀ hv]; exact hf₀ v hv
    have hvan : (v i₀ : ℝ) ^ (m + 1) - (v i₀ : ℝ) = 0 := by
      rcases (mem_cubeVertices_iff.mp hv) i₀ with h0 | h1
      · simp [h0]
      · simp [h1]
    change mvLimitOp d f₀ v + ((v i₀ : ℝ) ^ (m + 1) - (v i₀ : ℝ)) = α v; rw [hlim, hvan, add_zero]
  obtain ⟨h, _, hh_eq⟩ := hsurj hg_mem
  obtain ⟨P, _, hPdeg, hPeval⟩ := exists_mvPolynomial_totalDegree_le_mvBernsteinOp l h
  obtain ⟨Q, _, hQdeg, hQeval⟩ :=
    exists_mvPolynomial_totalDegree_le_mvBernsteinOp (fun _ : Fin d ↦ 1) f₀
  let substPoly : MvPolynomial (Fin d) ℝ →+* ℝ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i₀ then Polynomial.X else 0)
  have hsubst_eval : ∀ (R : MvPolynomial (Fin d) ℝ) (t : unitInterval),
      (substPoly R).eval (t : ℝ) =
        MvPolynomial.eval (fun j ↦ if j = i₀ then (t : ℝ) else 0) R := fun R t ↦ by
    induction R using MvPolynomial.induction_on with
    | C _ => simp [substPoly]
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X _ j hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      by_cases hj : j = i₀ <;> simp [substPoly, hj]
  have hsubst_deg : ∀ (R : MvPolynomial (Fin d) ℝ),
      (substPoly R).natDegree ≤ R.degreeOf i₀ := fun R ↦ by
    refine Polynomial.natDegree_le_of_degree_le ?_; conv_lhs => rw [R.as_sum]
    rw [map_sum]; refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : (substPoly (MvPolynomial.C (R.coeff s))).degree ≤ 0 := by
      simpa [substPoly] using Polynomial.degree_C_le
    by_cases hother : ∃ j ∈ s.support, j ≠ i₀
    · obtain ⟨j, hj, hjne⟩ := hother
      have hzero : ∏ k ∈ s.support, substPoly ((MvPolynomial.X k) ^ s k) = 0 :=
        Finset.prod_eq_zero hj (by
          rw [map_pow]; simp [substPoly, hjne, zero_pow (Finsupp.mem_support_iff.mp hj)])
      rw [hzero, mul_zero, Polynomial.degree_zero]; exact bot_le
    · push Not at hother
      have hprod_le : (∏ k ∈ s.support, substPoly ((MvPolynomial.X k) ^ s k)).degree ≤
          (s i₀ : WithBot ℕ) := by
        by_cases hi : i₀ ∈ s.support
        · have heq : s.support = {i₀} := by
            ext k; simp only [Finset.mem_singleton]; exact ⟨fun hk ↦ hother k hk, fun hk ↦ hk ▸ hi⟩
          rw [heq, Finset.prod_singleton, map_pow]; simp [substPoly]
        · have heq : s.support = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hi (hother k hk ▸ hk)
          rw [heq, Finset.prod_empty, Polynomial.degree_one]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      have hsi : s i₀ ≤ R.degreeOf i₀ := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s i₀) hs
      exact (Polynomial.degree_mul_le _ _).trans ((add_le_add hC hprod_le).trans
        (by rw [zero_add]; exact WithBot.coe_le_coe.mpr hsi))
  let pPoly : ℝ[X] := substPoly P
  let qPoly : ℝ[X] := substPoly Q + Polynomial.X ^ (m + 1) - Polynomial.X
  have heq_on_I : ∀ t : unitInterval, pPoly.eval (t : ℝ) = qPoly.eval (t : ℝ) := fun t ↦ by
    let x : Fin d → unitInterval := Function.update (fun _ ↦ 0) i₀ t
    have hx_val : (fun j ↦ (x j : ℝ)) = fun j ↦ if j = i₀ then (t : ℝ) else 0 := funext fun j ↦ by
      by_cases hj : j = i₀ <;> simp [x, hj]
    have h1 := congrArg (fun u : C(Fin d → unitInterval, ℝ) ↦ u x) hh_eq
    have hP := hPeval x; have hQ := hQeval x; rw [hx_val] at hP hQ
    rw [show pPoly.eval (t : ℝ) = MvPolynomial.eval (fun j ↦ if j = i₀ then (t : ℝ) else 0) P from
      hsubst_eval P t, hP, h1]
    simp only [qPoly, g, mvLimitOp_def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, ContinuousMap.add_apply, ContinuousMap.coe_mk,
      x, Function.update_self, hsubst_eval Q t, hQ]; ring
  have hpoly_eq : pPoly = qPoly := Polynomial.eq_of_infinite_eval_eq pPoly qPoly <|
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono fun r hr ↦ heq_on_I ⟨r, hr⟩
  have hp_deg : pPoly.natDegree ≤ m := (hsubst_deg P).trans (hPdeg i₀)
  have hq_deg : qPoly.natDegree = m + 1 := by
    have hsub1 : (substPoly Q - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((hsubst_deg Q).trans (hQdeg i₀)) (by simp))
    have hlt : (substPoly Q - Polynomial.X).natDegree < (Polynomial.X ^ (m + 1) : ℝ[X]).natDegree :=
      by rw [Polynomial.natDegree_X_pow]; have := hl i₀; omega
    rw [show qPoly = (substPoly Q - Polynomial.X) + Polynomial.X ^ (m + 1) by dsimp [qPoly]; ring,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [hpoly_eq, hq_deg] at hp_deg; omega

/-- The vertex fibers cover all of `C([0, 1]^d, ℝ)`. -/
theorem iUnion_vertexFiber_eq_univ (d : ℕ) :
    (⋃ α : (Fin d → unitInterval) → ℝ, vertexFiber α) = Set.univ := by
  ext f; simp only [Set.mem_iUnion, mem_vertexFiber_iff, Set.mem_univ, iff_true]
  exact ⟨fun v ↦ f v, fun _ _ ↦ rfl⟩

/-- Distinct vertex assignments define disjoint vertex fibers. -/
theorem disjoint_vertexFiber {d : ℕ} {α β : (Fin d → unitInterval) → ℝ}
    (h : ∃ v ∈ cubeVertices d, α v ≠ β v) :
    Disjoint (vertexFiber α) (vertexFiber β) :=
  Set.disjoint_left.mpr fun _ hfa hfb ↦ by
    obtain ⟨v, hv, hne⟩ := h; exact hne ((hfa v hv).symm.trans (hfb v hv))

private lemma pow_add_one_sub_pow_ge {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    ((2 : ℝ) ^ (n - 1))⁻¹ ≤ (1 - (x : ℝ)) ^ n + (x : ℝ) ^ n := by
  have hmid := (convexOn_pow n).2 (sub_nonneg.mpr x.2.2) x.2.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (1 - (x : ℝ)) + (1 / 2 : ℝ) * (x : ℝ) = (1 / 2 : ℝ) by ring,
    one_div, inv_pow] at hmid
  have h2 : (2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  linarith

/-- Exact lower bound for the sum of corner Bernstein weights on `[0, 1]^d`. -/
theorem prod_pow_add_one_sub_pow_ge {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (x : Fin d → unitInterval) :
    (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹ ≤
      ∏ δ : Fin d, ((1 - (x δ : ℝ)) ^ l δ + (x δ : ℝ) ^ l δ) := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_le_prod₀ (fun δ _ ↦ by positivity) fun δ _ ↦ pow_add_one_sub_pow_ge (hl δ) (x δ)

/-- Equality is attained in `prod_pow_add_one_sub_pow_ge` at `(1/2, …, 1/2)`. -/
theorem prod_pow_add_one_sub_pow_half {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ) :
    ∏ δ : Fin d, ((1 - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) ^ l δ +
      ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) ^ l δ) =
      (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹ := by
  rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun δ _ ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hl δ); rw [hm]; simp only [Nat.add_sub_cancel]
  have hhalf : (1 : ℝ) - (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, inv_pow, pow_succ]; field_simp; ring

/-- Contraction norm estimate for `mvBernsteinOp l` on each vertex fiber `vertexFiber α`. -/
theorem norm_mvBernsteinOp_sub_le_of_mem_vertexFiber {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    {α : (Fin d → unitInterval) → ℝ} {f g : C(Fin d → unitInterval, ℝ)}
    (hf : f ∈ vertexFiber α) (hg : g ∈ vertexFiber α) :
    ‖mvBernsteinOp l f - mvBernsteinOp l g‖ ≤
      (1 - (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹) * ‖f - g‖ := by
  have hc_le : (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr
      (Finset.one_le_prod₀ fun δ _ ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  rw [ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hc_le) (norm_nonneg (f - g)))]
  intro x
  rw [Real.norm_eq_abs, show (mvBernsteinOp l f - mvBernsteinOp l g) x =
      mvBernsteinOp l (f - g) x by rw [map_sub], mvBernsteinOp_apply_eq_sum_prod]
  let cornerIdx : Finset ((δ : Fin d) → Fin (l δ + 1)) :=
    Fintype.piFinset (fun δ : Fin d ↦ ({0, Fin.last (l δ)} : Finset (Fin (l δ + 1))))
  have hvan : ∀ i ∈ cornerIdx, (f - g) (fun δ ↦ bernstein.z (i δ)) = 0 := fun i hi ↦ by
    have hv : (fun δ ↦ bernstein.z (i δ)) ∈ cubeVertices d := mem_cubeVertices_iff.mpr fun δ ↦ by
      have hiδ := (Fintype.mem_piFinset.mp hi) δ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiδ
      rcases hiδ with h0 | hlast
      · left; rw [h0, bernstein.z_zero]
      · right; rw [hlast, bernstein.z_last (by have := hl δ; omega)]
    simp [hf _ hv, hg _ hv]
  have hsum_split : ∑ i : (δ : Fin d) → Fin (l δ + 1),
      (f - g) (fun δ ↦ bernstein.z (i δ)) * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) =
      ∑ i ∈ cornerIdxᶜ,
        (f - g) (fun δ ↦ bernstein.z (i δ)) * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) := by
    rw [← Finset.sum_add_sum_compl cornerIdx,
      Finset.sum_eq_zero fun i hi ↦ by rw [hvan i hi, zero_mul], zero_add]
  have htot : ∑ i : (δ : Fin d) → Fin (l δ + 1), ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) = 1 := by
    rw [← Fintype.prod_sum (fun δ (k : Fin (l δ + 1)) ↦ bernstein (l δ) k (x δ))]
    exact Finset.prod_eq_one fun δ _ ↦ bernstein.probability (l δ) (x δ)
  have hcorner : ∑ i ∈ cornerIdx, ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) =
      ∏ δ : Fin d, ((1 - (x δ : ℝ)) ^ l δ + (x δ : ℝ) ^ l δ) := by
    rw [← Finset.prod_univ_sum (t := fun δ : Fin d ↦
      ({0, Fin.last (l δ)} : Finset (Fin (l δ + 1)))) (f := fun δ k ↦ bernstein (l δ) k (x δ))]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    have hne : (0 : Fin (l δ + 1)) ≠ Fin.last (l δ) := fun heq ↦ by
      have hval := congrArg Fin.val heq; have hhl := hl δ
      simp only [Fin.val_zero, Fin.val_last] at hval; omega
    rw [Finset.sum_pair hne]; simp [bernstein_apply]
  have hcompl : ∑ i ∈ cornerIdxᶜ, ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) =
      1 - ∏ δ : Fin d, ((1 - (x δ : ℝ)) ^ l δ + (x δ : ℝ) ^ l δ) := by
    have hadd := Finset.sum_add_sum_compl cornerIdx
      (fun i : (δ : Fin d) → Fin (l δ + 1) ↦ ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ))
    rw [htot, hcorner] at hadd; linarith
  rw [hsum_split]
  calc |∑ i ∈ cornerIdxᶜ,
        (f - g) (fun δ ↦ bernstein.z (i δ)) * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ)|
      ≤ ∑ i ∈ cornerIdxᶜ,
        |(f - g) (fun δ ↦ bernstein.z (i δ)) * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ cornerIdxᶜ,
        ‖(f - g) (fun δ ↦ bernstein.z (i δ))‖ * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, Real.norm_eq_abs,
            abs_of_nonneg (Finset.prod_nonneg fun δ _ ↦ bernstein_nonneg)]
    _ ≤ ∑ i ∈ cornerIdxᶜ, ‖f - g‖ * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (f - g) _)
            (Finset.prod_nonneg fun δ _ ↦ bernstein_nonneg)
    _ = (1 - ∏ δ : Fin d, ((1 - (x δ : ℝ)) ^ l δ + (x δ : ℝ) ^ l δ)) * ‖f - g‖ := by
        rw [← Finset.mul_sum, hcompl, mul_comm]
    _ ≤ (1 - (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹) * ‖f - g‖ := by
        gcongr; exact prod_pow_add_one_sub_pow_ge hl x

/-- The restriction of `mvBernsteinOp l` to each vertex fiber `vertexFiber α` is a contraction. -/
theorem contractingWith_mvBernsteinOp_vertexFiber {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (α : (Fin d → unitInterval) → ℝ) :
    ContractingWith
      (⟨1 - (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹,
        sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr
          (Finset.one_le_prod₀ fun δ _ ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩ : ℝ≥0)
      ((mapsTo_mvBernsteinOp_vertexFiber hl α).restrict
        (mvBernsteinOp l) (vertexFiber α) (vertexFiber α)) := by
  let K : ℝ≥0 := ⟨1 - (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹,
    sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr
      (Finset.one_le_prod₀ fun δ _ ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩
  change ContractingWith K _
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹ := by positivity
    have hlt : (K : ℝ) < (1 : ℝ) := by
      change 1 - (∏ δ : Fin d, (2 : ℝ) ^ (l δ - 1))⁻¹ < 1; linarith
    exact_mod_cast hlt
  · rw [lipschitzWith_iff_dist_le_mul]; intro f g
    change dist (mvBernsteinOp l f.1) (mvBernsteinOp l g.1) ≤ (K : ℝ) * dist f.1 g.1
    rw [dist_eq_norm, dist_eq_norm]; exact norm_mvBernsteinOp_sub_le_of_mem_vertexFiber hl f.2 g.2

/-- `mvLimitOp d f` is a fixed point of `mvBernsteinOp l` whenever `∀ δ, 1 ≤ l δ`. -/
theorem mvBernsteinOp_mvLimitOp {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (f : C(Fin d → unitInterval, ℝ)) : mvBernsteinOp l (mvLimitOp d f) = mvLimitOp d f := by
  rw [mvLimitOp_def, mvBernsteinOp_def, mvBernsteinOp_def]
  change ((mvParametricComp (fun δ ↦ bernsteinCLM (l δ))).comp
    (mvParametricComp (fun _ ↦ bernsteinCLM 1))) f = _
  rw [mvParametricComp_comp]; congr 1; congr 1; ext δ g x; rw [ContinuousLinearMap.comp_apply]
  have haff : bernsteinCLM 1 g =
      (g 1 - g 0) • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ (g 0) := by
    ext t; rw [bernsteinCLM_one_apply]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.subtypeVal_apply,
      ContinuousMap.const_apply, smul_eq_mul]; ring
  rw [haff, bernsteinCLM_affine (hl δ)]

/-- `mvLimitOp d f` belongs to the vertex fiber of `f`. -/
theorem mvLimitOp_mem_vertexFiber {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    mvLimitOp d f ∈ vertexFiber f := fun v hv ↦ by
  rw [mvLimitOp_def, mvBernsteinOp_eval_cubeVertex (fun _ ↦ le_rfl) f hv]

/-- Uniform convergence of iterates of `mvBernsteinOp l` to `mvLimitOp d` when `∀ δ, 1 ≤ l δ`. -/
theorem tendsto_iterate_mvBernsteinOp_mvLimitOp {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (f : C(Fin d → unitInterval, ℝ)) :
    Tendsto (fun n ↦ (mvBernsteinOp l)^[n] f) atTop (𝓝 (mvLimitOp d f)) := by
  let hmaps := mapsTo_mvBernsteinOp_vertexFiber hl f
  let hcontr := contractingWith_mvBernsteinOp_vertexFiber hl f
  obtain ⟨y, hy_mem, hy_fix, hy_tendsto, _⟩ :=
    hcontr.exists_fixedPoint' (isClosed_vertexFiber f).isComplete hmaps (fun _ _ ↦ rfl)
      (edist_ne_top _ _)
  have huniq : y = mvLimitOp d f := by
    let R := hmaps.restrict (mvBernsteinOp l) (vertexFiber f) (vertexFiber f)
    have hfix1 : Function.IsFixedPt R ⟨y, hy_mem⟩ := Subtype.ext hy_fix
    have hfix2 : Function.IsFixedPt R ⟨mvLimitOp d f, mvLimitOp_mem_vertexFiber f⟩ :=
      Subtype.ext (mvBernsteinOp_mvLimitOp hl f)
    exact congrArg Subtype.val
      ((hcontr.eq_or_edist_eq_top_of_fixedPoints hfix1 hfix2).resolve_right (edist_ne_top _ _))
  rwa [huniq] at hy_tendsto

end VertexFibersAndContraction

section BivariateAndSikkema

/-- Homeomorphism between `[0, 1] × [0, 1]` and `Fin 2 → [0, 1]`. -/
def bivHomeomorphFin2 : unitInterval × unitInterval ≃ₜ (Fin 2 → unitInterval) :=
  (Homeomorph.finTwoArrow (X := unitInterval)).symm

/-- Definitional equation for `ContinuousMap.bivHomeomorphFin2`. -/
lemma bivHomeomorphFin2_def :
    bivHomeomorphFin2 = (Homeomorph.finTwoArrow (X := unitInterval)).symm := rfl

/-- Evaluation of `bivHomeomorphFin2` at a pair `(x, y)`. -/
@[simp, grind =]
theorem bivHomeomorphFin2_apply (p : unitInterval × unitInterval) :
    bivHomeomorphFin2 p = ![p.1, p.2] := by ext i; fin_cases i <;> rfl

/-- Evaluation of `bivHomeomorphFin2.symm` at `v : Fin 2 → unitInterval`. -/
@[simp, grind =]
theorem bivHomeomorphFin2_symm_apply (v : Fin 2 → unitInterval) :
    bivHomeomorphFin2.symm v = (v 0, v 1) := rfl

/-- Isometric linear isomorphism `C([0, 1] × [0, 1], ℝ) ≃ₗᵢ[ℝ] C(Fin 2 → [0, 1], ℝ)`. -/
noncomputable def bivLinearIsometryEquiv :
    C(unitInterval × unitInterval, ℝ) ≃ₗᵢ[ℝ] C(Fin 2 → unitInterval, ℝ) :=
  { toFun := fun f ↦ f.comp ⟨bivHomeomorphFin2.symm, bivHomeomorphFin2.symm.continuous⟩
    invFun := fun g ↦ g.comp ⟨bivHomeomorphFin2, bivHomeomorphFin2.continuous⟩
    left_inv := fun f ↦ by ext p; simp
    right_inv := fun g ↦ by ext v; simp
    map_add' := fun _ _ ↦ by ext v; rfl
    map_smul' := fun _ _ ↦ by ext v; rfl
    norm_map' := fun f ↦ le_antisymm
      ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun v ↦
        ContinuousMap.norm_coe_le_norm f (bivHomeomorphFin2.symm v))
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p ↦ by
        simpa using ContinuousMap.norm_coe_le_norm
          (f.comp ⟨bivHomeomorphFin2.symm, bivHomeomorphFin2.symm.continuous⟩)
          (bivHomeomorphFin2 p)) }

/-- Definitional equation for `ContinuousMap.bivLinearIsometryEquiv`. -/
lemma bivLinearIsometryEquiv_def (f : C(unitInterval × unitInterval, ℝ)) :
    bivLinearIsometryEquiv f =
      f.comp ⟨bivHomeomorphFin2.symm, bivHomeomorphFin2.symm.continuous⟩ := rfl

/-- Pointwise evaluation of `bivLinearIsometryEquiv f`. -/
@[simp, grind =]
theorem bivLinearIsometryEquiv_apply (f : C(unitInterval × unitInterval, ℝ))
    (v : Fin 2 → unitInterval) : bivLinearIsometryEquiv f v = f (v 0, v 1) := rfl

/-- Pointwise evaluation of `bivLinearIsometryEquiv.symm g`. -/
@[simp, grind =]
theorem bivLinearIsometryEquiv_symm_apply (g : C(Fin 2 → unitInterval, ℝ))
    (p : unitInterval × unitInterval) :
    bivLinearIsometryEquiv.symm g p = g ![p.1, p.2] := by
  change g (bivHomeomorphFin2 p) = g ![p.1, p.2]; rw [bivHomeomorphFin2_apply]

/-- The bivariate tensor-product Bernstein operator `B_l ⊗ B_m` on `C([0, 1] × [0, 1], ℝ)`. -/
noncomputable def bivBernsteinOp (l m : ℕ) :
    C(unitInterval × unitInterval, ℝ) →L[ℝ] C(unitInterval × unitInterval, ℝ) :=
  (bivLinearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mvBernsteinOp ![l, m])).comp
    bivLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional equation for `ContinuousMap.bivBernsteinOp`. -/
lemma bivBernsteinOp_def (l m : ℕ) :
    bivBernsteinOp l m =
      (bivLinearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mvBernsteinOp ![l, m])).comp
        bivLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap := rfl

/-- Intertwining identity between `bivBernsteinOp l m` and `mvBernsteinOp ![l, m]`. -/
theorem bivLinearIsometryEquiv_bivBernsteinOp (l m : ℕ)
    (f : C(unitInterval × unitInterval, ℝ)) :
    bivLinearIsometryEquiv (bivBernsteinOp l m f) =
      mvBernsteinOp ![l, m] (bivLinearIsometryEquiv f) := by simp [bivBernsteinOp_def]

/-- Explicit double-sum evaluation of `bivBernsteinOp l m f (x, y)`. -/
@[simp, grind =]
theorem bivBernsteinOp_apply (l m : ℕ) (f : C(unitInterval × unitInterval, ℝ))
    (p : unitInterval × unitInterval) :
    bivBernsteinOp l m f p = ∑ i : Fin (l + 1), ∑ j : Fin (m + 1),
      f (bernstein.z i, bernstein.z j) * bernstein l i p.1 * bernstein m j p.2 := by
  rw [bivBernsteinOp_def]
  change bivLinearIsometryEquiv.symm (mvBernsteinOp ![l, m] (bivLinearIsometryEquiv f)) p = _
  rw [bivLinearIsometryEquiv_symm_apply, mvBernsteinOp_apply_eq_sum_prod]
  let e : ((δ : Fin 2) → Fin ((![l, m] : Fin 2 → ℕ) δ + 1)) ≃ Fin (l + 1) × Fin (m + 1) :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun q δ ↦ match δ with | ⟨0, _⟩ => q.1 | ⟨1, _⟩ => q.2
      left_inv := fun k ↦ by ext δ; fin_cases δ <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun q ↦
    f (bernstein.z q.1, bernstein.z q.2) * (bernstein l q.1 p.1 * bernstein m q.2 p.2))]
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro k; simp [e, Fin.prod_univ_two]

/-- The bivariate limiting bilinear interpolation operator `L = B_1 ⊗ B_1`. -/
noncomputable def bivLimitOp :
    C(unitInterval × unitInterval, ℝ) →L[ℝ] C(unitInterval × unitInterval, ℝ) :=
  bivBernsteinOp 1 1

/-- Definitional equation for `ContinuousMap.bivLimitOp`. -/
lemma bivLimitOp_def : bivLimitOp = bivBernsteinOp 1 1 := rfl

/-- Identification `bivLimitOp = bivBernsteinOp 1 1`. -/
theorem bivLimitOp_eq_bivBernsteinOp_one_one : bivLimitOp = bivBernsteinOp 1 1 := rfl

/-- Bilinear polynomial expansion of `bivLimitOp f (x, y)`. -/
theorem bivLimitOp_apply_bilinear (f : C(unitInterval × unitInterval, ℝ))
    (x y : unitInterval) :
    bivLimitOp f (x, y) = f (0, 0) + (f (1, 0) - f (0, 0)) * (x : ℝ) +
      (f (0, 1) - f (0, 0)) * (y : ℝ) +
      (f (0, 0) + f (1, 1) - f (1, 0) - f (0, 1)) * (x : ℝ) * (y : ℝ) := by
  have hz1 : bernstein.z (1 : Fin 2) = 1 := bernstein.z_last one_ne_zero
  rw [bivLimitOp_def, bivBernsteinOp_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    bernstein.z_zero, hz1]
  simp [bernstein_apply]; ring

/-- Bilinear `2 × 2` matrix representation of `bivLimitOp f (x, y)`. -/
theorem bivLimitOp_apply_matrix (f : C(unitInterval × unitInterval, ℝ)) (x y : unitInterval) :
    bivLimitOp f (x, y) = dotProduct ![1 - (x : ℝ), (x : ℝ)]
      ((Matrix.of fun i j : Fin 2 ↦
        f (if i = 0 then 0 else 1, if j = 0 then 0 else 1)).mulVec ![1 - (y : ℝ), (y : ℝ)]) := by
  rw [bivLimitOp_apply_bilinear]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, h10]
  ring

/-- Uniform convergence of iterates of `bivBernsteinOp l m` to `bivLimitOp` for `1 ≤ l, 1 ≤ m`. -/
theorem tendsto_iterate_bivBernsteinOp_bivLimitOp {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (f : C(unitInterval × unitInterval, ℝ)) :
    Tendsto (fun n ↦ (bivBernsteinOp l m)^[n] f) atTop (𝓝 (bivLimitOp f)) := by
  have hhl : ∀ δ : Fin 2, 1 ≤ (![l, m] : Fin 2 → ℕ) δ := fun δ ↦ by
    fin_cases δ <;> simpa using ‹_›
  have hiter : ∀ n, (bivBernsteinOp l m)^[n] f =
      bivLinearIsometryEquiv.symm (((mvBernsteinOp ![l, m])^[n]) (bivLinearIsometryEquiv f)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [bivBernsteinOp_def]
  have hlim_eq : bivLimitOp f =
      bivLinearIsometryEquiv.symm (mvLimitOp 2 (bivLinearIsometryEquiv f)) := by
    have hones : (![1, 1] : Fin 2 → ℕ) = fun _ : Fin 2 ↦ 1 := by ext δ; fin_cases δ <;> rfl
    simp [bivLimitOp_def, bivBernsteinOp_def, mvLimitOp_def, hones]
  have hconv := tendsto_iterate_mvBernsteinOp_mvLimitOp hhl (bivLinearIsometryEquiv f)
  rw [hlim_eq]
  exact (bivLinearIsometryEquiv.symm.continuous.continuousAt.tendsto.comp hconv).congr fun n ↦
    (hiter n).symm

/-- Sikkema's overiteration theorem: for every `f : unitInterval → ℝ` and `1 ≤ n`, iterates
`B_n^k f` converge uniformly on `[0, 1]` to `B_1 f`. -/
theorem tendstoUniformly_iterate_bernsteinRawOp {n : ℕ} (hn : 1 ≤ n) (f : unitInterval → ℝ) :
    TendstoUniformly (fun k x ↦ ((fun g : unitInterval → ℝ ↦ ⇑(bernsteinRawOp n g))^[k] f) x)
      (⇑(bernsteinRawOp 1 f)) atTop := by
  let g₁ : C(unitInterval, ℝ) := bernsteinRawOp n f
  have hiter_succ : ∀ m, (fun g : unitInterval → ℝ ↦ ⇑(bernsteinRawOp n g))^[m + 1] f =
      ⇑((bernsteinCLM n)^[m] g₁) := fun m ↦ by
    induction m with
    | zero => simp [g₁]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact (congrArg DFunLike.coe (bernsteinCLM_eq_bernsteinRawOp n _)).symm
  have hlim_eq : bernsteinCLM 1 g₁ = bernsteinRawOp 1 f := by
    ext x; rw [bernsteinCLM_one_apply, bernsteinRawOp_one_apply]
    simp only [g₁, bernsteinRawOp_eval_zero, bernsteinRawOp_eval_one hn]
  let e1 : unitInterval ≃ₜ (Fin 1 → unitInterval) :=
    (Homeomorph.funUnique (Fin 1) unitInterval).symm
  let Φ : C(unitInterval, ℝ) ≃ₗᵢ[ℝ] C(Fin 1 → unitInterval, ℝ) :=
    { toFun := fun h ↦ h.comp ⟨e1.symm, e1.symm.continuous⟩
      invFun := fun h ↦ h.comp ⟨e1, e1.continuous⟩
      left_inv := fun h ↦ by ext x; simp
      right_inv := fun h ↦ by ext v; simp
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl
      norm_map' := fun h ↦ le_antisymm
        ((ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun v ↦
          ContinuousMap.norm_coe_le_norm h (e1.symm v))
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
          simpa using ContinuousMap.norm_coe_le_norm
            (h.comp ⟨e1.symm, e1.symm.continuous⟩) (e1 x)) }
  have hΦ_step : ∀ (r : ℕ) (h : C(unitInterval, ℝ)),
      Φ (bernsteinCLM r h) = mvBernsteinOp (fun _ : Fin 1 ↦ r) (Φ h) := fun r h ↦ by
    ext v
    have hcomp : mvBernsteinOp (fun _ : Fin 1 ↦ r) (Φ h) v =
        bernsteinCLM r (coordSlice (Φ h) 0 v) (v 0) := by
      simp [mvBernsteinOp_def, mvParametricComp_def, List.ofFn_succ]
    have hslice : coordSlice (Φ h) 0 v = h := by
      ext t; change h (e1.symm (Function.update v 0 t)) = h t
      rw [show e1.symm (Function.update v 0 t) = t by simp [e1]]
    rw [hcomp, hslice]; rfl
  have hΦ_iter : ∀ m, (bernsteinCLM n)^[m] g₁ =
      Φ.symm (((mvBernsteinOp (fun _ : Fin 1 ↦ n))^[m]) (Φ g₁)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      let u := ((mvBernsteinOp (fun _ : Fin 1 ↦ n))^[m]) (Φ g₁)
      simpa [u] using congrArg Φ.symm (hΦ_step n (Φ.symm u))
  have hΦ_lim : bernsteinCLM 1 g₁ = Φ.symm (mvLimitOp 1 (Φ g₁)) := by
    simpa [mvLimitOp_def] using congrArg Φ.symm (hΦ_step 1 g₁)
  have htend_clm : Tendsto (fun m ↦ (bernsteinCLM n)^[m] g₁) atTop (𝓝 (bernsteinRawOp 1 f)) := by
    rw [← hlim_eq, hΦ_lim]
    have h1d := tendsto_iterate_mvBernsteinOp_mvLimitOp (d := 1) (l := fun _ ↦ n)
      (fun _ ↦ hn) (Φ g₁)
    exact (Φ.symm.continuous.continuousAt.tendsto.comp h1d).congr fun m ↦ (hΦ_iter m).symm
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_clm ε hε
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hdist : ‖(bernsteinCLM n)^[m] g₁ - bernsteinRawOp 1 f‖ < ε := by
    simpa [dist_eq_norm] using hN m (by omega)
  rw [hiter_succ m, dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt
    (ContinuousMap.norm_coe_le_norm ((bernsteinCLM n)^[m] g₁ - bernsteinRawOp 1 f) x) hdist

end BivariateAndSikkema

end Papers.arxiv_2402_16485
