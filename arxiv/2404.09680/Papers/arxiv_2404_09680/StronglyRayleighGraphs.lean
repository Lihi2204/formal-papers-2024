module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohabat Tarkeshian, "On the geometry of
   exponential random graphs and applications", arXiv:2404.09680,
   https://arxiv.org/abs/2404.09680. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09680.Defs
public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import PaperLib.Analysis.Complex.HalfPlaneStability.Rayleigh

/-!
# Section 4: Strongly Rayleigh Markov Random Graphs

Formalizes Section 4 (`\label{sec:strongly_rayleigh_markov_random_graphs}`,
`extensions--ergms.tex`, lines 254–301) of Mohabat Tarkeshian, *On the geometry of exponential
random graphs and applications* (`arXiv:2404.09680`):
- Negative lattice condition (`IsStronglyRayleigh.mul_le_mul_insert`, `rayleigh_eval_le`).
- Proposition 4.5 (`isStronglyRayleigh_markovGraphProb_withBeta1_iff`).
- Proposition 4.2 (`isStronglyRayleigh_cubicMarkov_iff`, `isStronglyRayleigh_cubicMarkov_of_curve`,
  `exists_cubicMarkov_isStronglyRayleigh_not_on_curve`).
- Proposition 4.1 (`isStronglyRayleigh_cubicMarkov_edgeTriangle_iff`).
- Propositions 4.3 & 4.4 (`beta2_le_zero_of_isStronglyRayleigh_of_hasTwoStar`,
  `beta_le_zero_of_isStronglyRayleigh_of_hasTriangle`,
  `beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle`,
  `beta3_le_zero_of_isStronglyRayleigh_of_hasThreeStar`,
  `beta3_le_neg_one_fifth_card_mul_beta2_of_isStronglyRayleigh_of_hasThreeStar`).
-/

public section

open Finset SimpleGraph MvPolynomial

namespace Papers.arxiv_2404_09680

/-! ### 1. Negative Lattice Condition for Strongly Rayleigh Distributions -/

section NegativeLatticeCondition

variable {E : Type*}

private noncomputable def setFinsupp (S : Finset E) : E →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 1

private lemma setFinsupp_apply [DecidableEq E] (S : Finset E) (e : E) :
    setFinsupp S e = if e ∈ S then 1 else 0 := by
  unfold setFinsupp
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases h : a = e
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

private lemma setFinsupp_injective : Function.Injective (setFinsupp : Finset E → E →₀ ℕ) := by
  classical
  intro S₁ S₂ h
  ext e
  have he := congrArg (fun m : E →₀ ℕ ↦ m e) h
  simp only [setFinsupp_apply] at he
  by_cases h1 : e ∈ S₁ <;> by_cases h2 : e ∈ S₂ <;> simp [h1, h2] at he ⊢

private lemma setFinsupp_insert [DecidableEq E] {e : E} {S : Finset E} (he : e ∉ S) :
    setFinsupp (insert e S) = Finsupp.single e 1 + setFinsupp S := by
  unfold setFinsupp; exact sum_insert he

private lemma setMonomial_eq_monomial (S : Finset E) :
    setMonomial S = monomial (setFinsupp S) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : setFinsupp (∅ : Finset E) = 0 := sum_empty
    rw [setMonomial_empty, h0, monomial_zero', C_1]
  | insert a s ha ih =>
    rw [setMonomial_insert ha, setFinsupp_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma coeff_generatingPoly [Fintype E] (P : Finset E → ℝ) (S : Finset E) :
    (generatingPoly P).coeff (setFinsupp S) = P S := by
  classical
  rw [generatingPoly_def, coeff_sum]
  simp_rw [coeff_C_mul, setMonomial_eq_monomial, coeff_monomial]
  rw [sum_eq_single S
      (fun T _ hTS ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (setFinsupp_injective h) hTS, mul_zero])
      (fun h ↦ absurd (mem_univ S) h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]

private lemma isMultiaffine_generatingPoly [Fintype E] (P : Finset E → ℝ) :
    IsMultiaffine (generatingPoly P) := by
  classical
  rw [isMultiaffine_iff]; intro e; rw [degreeOf_le_iff]; intro m hm
  rw [mem_support_iff, generatingPoly_def, coeff_sum] at hm
  obtain ⟨S, _, hS⟩ := exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_C_mul, setMonomial_eq_monomial, coeff_monomial] at hS
  split_ifs at hS with hmeq
  · subst hmeq; rw [setFinsupp_apply]; split_ifs <;> omega
  · simp at hS

private lemma isRealStable_iff_eq_zero_or_isHalfPlaneStable (f : MvPolynomial E ℝ) :
    f.IsRealStable ↔ f = 0 ∨ (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [isRealStable_iff, isHalfPlaneStable_iff_forall]
  refine or_congr Iff.rfl (forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_)
  rw [eval_map, aeval_def]

private lemma IsRealStable.rayleigh_eval_le {f : MvPolynomial E ℝ} (hf : f.IsRealStable)
    {i j : E} (hij : i ≠ j) (hdi : f.degreeOf i ≤ 1) (hdj : f.degreeOf j ≤ 1) (x : E → ℝ) :
    eval x f * eval x (pderiv i (pderiv j f)) ≤ eval x (pderiv i f) * eval x (pderiv j f) := by
  rcases (isRealStable_iff_eq_zero_or_isHalfPlaneStable f).mp hf with rfl | hstab
  · simp
  · exact hstab.rayleigh_eval_le hij hdi hdj x

/-- Functional Rayleigh inequality for the generating polynomial `g_P` of a strongly Rayleigh
distribution `P` (`extensions--ergms.tex`, lines 234–240). -/
theorem IsStronglyRayleigh.rayleigh_eval_le [Fintype E] {P : Finset E → ℝ}
    (hSR : IsStronglyRayleigh P) {i j : E} (hij : i ≠ j) (x : E → ℝ) :
    eval x (generatingPoly P) * eval x (pderiv i (pderiv j (generatingPoly P))) ≤
      eval x (pderiv i (generatingPoly P)) * eval x (pderiv j (generatingPoly P)) :=
  IsRealStable.rayleigh_eval_le ((isStronglyRayleigh_iff P).mp hSR) hij
    ((isMultiaffine_iff _).mp (isMultiaffine_generatingPoly P) i)
    ((isMultiaffine_iff _).mp (isMultiaffine_generatingPoly P) j) x

private lemma coeff_multiPDeriv_setFinsupp (S₀ : Finset E)
    (f : MvPolynomial E ℝ) {m : E →₀ ℕ} (hm : ∀ e ∈ S₀, m e = 0) :
    (multiPDeriv (setFinsupp S₀) f).coeff m = f.coeff (m + setFinsupp S₀) := by
  classical
  rw [coeff_multiPDeriv]
  have hprod : (∏ e ∈ (setFinsupp S₀).support,
      (m e + setFinsupp S₀ e).descFactorial (setFinsupp S₀ e)) = 1 :=
    prod_eq_one fun e he ↦ by
      rw [Finsupp.mem_support_iff, setFinsupp_apply] at he
      split_ifs at he with heS
      · rw [hm e heS, setFinsupp_apply, ite_eq_left_iff.mpr fun h ↦ absurd heS h]; rfl
      · exact absurd rfl he
  rw [hprod, one_smul]

/-- **Negative Lattice Condition** (`extensions--ergms.tex`, lines 275–276):
Every strongly Rayleigh probability distribution `P` on `P(E)` satisfies
`P(S_0) P(S_0 ∪ {i, j}) ≤ P(S_0 ∪ {i}) P(S_0 ∪ {j})` for distinct `i, j ∉ S_0`. -/
theorem IsStronglyRayleigh.mul_le_mul_insert [Fintype E] [DecidableEq E] {P : Finset E → ℝ}
    (hSR : IsStronglyRayleigh P) {S₀ : Finset E} {i j : E}
    (hij : i ≠ j) (hi : i ∉ S₀) (hj : j ∉ S₀) :
    P S₀ * P (insert i (insert j S₀)) ≤ P (insert i S₀) * P (insert j S₀) := by
  let α := setFinsupp S₀
  let q := multiPDeriv α (generatingPoly P)
  have hq_stab : q.IsRealStable := by
    have hmap : ∀ g : MvPolynomial E ℝ,
        (multiPDeriv α g).map (algebraMap ℝ ℂ) = multiPDeriv α (g.map (algebraMap ℝ ℂ)) :=
      fun g ↦ by ext m; rw [coeff_map, coeff_multiPDeriv, coeff_multiPDeriv, coeff_map, map_nsmul]
    rw [isStronglyRayleigh_iff] at hSR
    rw [isRealStable_iff_eq_zero_or_isHalfPlaneStable] at hSR ⊢
    rcases hSR with h0 | hf
    · left; simp [q, h0]
    · rw [hmap]
      rcases hf.multiPDeriv_eq_zero_or_isHalfPlaneStable α with h0 | hstab
      · left; rw [← hmap] at h0
        exact map_injective (algebraMap ℝ ℂ) (RingHom.injective _) (by simpa using h0)
      · exact Or.inr hstab
  have hq_deg : ∀ e : E, q.degreeOf e ≤ 1 := fun e ↦ by
    rw [degreeOf_le_iff]; intro m hm
    rw [mem_support_iff, coeff_multiPDeriv] at hm
    have hle := (degreeOf_le_iff.mp ((isMultiaffine_iff _).mp (isMultiaffine_generatingPoly P) e))
      (m + α) (mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, smul_zero]))
    rw [Finsupp.add_apply] at hle; omega
  have hray := IsRealStable.rayleigh_eval_le hq_stab hij (hq_deg i) (hq_deg j) 0
  have hev0 : ∀ f : MvPolynomial E ℝ, eval 0 f = f.coeff 0 := fun f ↦ by
    rw [eval_zero, constantCoeff_eq]
  have hpd0 : ∀ (k : E) (f : MvPolynomial E ℝ),
      (pderiv k f).coeff 0 = f.coeff (Finsupp.single k 1) := fun k f ↦ by
    rw [← multiPDeriv_single_one, coeff_multiPDeriv, zero_add,
      Finsupp.support_single k one_ne_zero, prod_singleton, Finsupp.single_eq_same]; simp
  have h0 : eval 0 q = P S₀ := by
    rw [hev0, coeff_multiPDeriv_setFinsupp S₀ _ (fun _ _ ↦ rfl), zero_add, coeff_generatingPoly]
  have hi_eval : eval 0 (pderiv i q) = P (insert i S₀) := by
    rw [hev0, hpd0, coeff_multiPDeriv_setFinsupp S₀ _ (fun e he ↦
      Finsupp.single_eq_of_ne (by rintro rfl; exact hi he)),
      ← setFinsupp_insert hi, coeff_generatingPoly]
  have hj_eval : eval 0 (pderiv j q) = P (insert j S₀) := by
    rw [hev0, hpd0, coeff_multiPDeriv_setFinsupp S₀ _ (fun e he ↦
      Finsupp.single_eq_of_ne (by rintro rfl; exact hj he)),
      ← setFinsupp_insert hj, coeff_generatingPoly]
  have hij_eval : eval 0 (pderiv i (pderiv j q)) = P (insert i (insert j S₀)) := by
    rw [hev0, hpd0, ← multiPDeriv_single_one j q, coeff_multiPDeriv,
      Finsupp.support_single j one_ne_zero, prod_singleton,
      Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_same]
    change (1 : ℕ) • q.coeff (Finsupp.single i 1 + Finsupp.single j 1) = _
    rw [one_smul, coeff_multiPDeriv_setFinsupp S₀]
    · rw [add_assoc, ← setFinsupp_insert hj, ← setFinsupp_insert (by simp [hij, hi]),
        coeff_generatingPoly]
    · intro e he
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hi he),
        Finsupp.single_eq_of_ne (by rintro rfl; exact hj he)]; rfl
  rwa [h0, hi_eval, hj_eval, hij_eval] at hray

end NegativeLatticeCondition

/-! ### 2. Proposition 4.5: Invariance Under the Edge Parameter `β_1` -/

section EdgeParameterInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma starHomDensity_one_spanningSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) :
    starHomDensity 1 (spanningSubgraph G S) = (2 * (S.card : ℝ)) / (Fintype.card V : ℝ) ^ 2 := by
  rw [starHomDensity_apply]
  have hsum : (∑ v : V, ((spanningSubgraph G S).degree v : ℝ) ^ 1) = 2 * (S.card : ℝ) := by
    exact_mod_cast (by simpa using sum_degree_spanningSubgraph G S)
  rw [hsum]

private lemma one_le_maxDegree_spanningSubgraph_of_nonempty (G : SimpleGraph V)
    {S : Finset G.edgeSet} (hS : S.Nonempty) : 1 ≤ (spanningSubgraph G S).maxDegree := by
  have hpos : 0 < ∑ v : V, (spanningSubgraph G S).degree v := by
    rw [sum_degree_spanningSubgraph G S]; exact Nat.mul_pos (by decide) hS.card_pos
  obtain ⟨v, _, hdeg⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact Nat.le_trans (Nat.one_le_iff_ne_zero.mpr hdeg)
    ((spanningSubgraph G S).degree_le_maxDegree v)

private lemma markovGraphWeight_withBeta1 (G : SimpleGraph V) (params : MarkovGraphParams)
    (β₁' : ℝ) (S : Finset G.edgeSet) :
    markovGraphWeight G (params.withBeta1 β₁') S =
      markovGraphWeight G params S *
        Real.exp ((1 / params.T) * ((β₁' - params.βStar 1) *
          (2 / (Fintype.card V : ℝ) ^ 2))) ^ S.card := by
  have hexp : markovGraphExponent G (params.withBeta1 β₁') S =
      markovGraphExponent G params S +
        (β₁' - params.βStar 1) * ((2 * (S.card : ℝ)) / (Fintype.card V : ℝ) ^ 2) := by
    by_cases hS : S = ∅
    · subst hS; simp
    · have h1 : 1 ∈ Icc 1 (spanningSubgraph G S).maxDegree :=
        mem_Icc.mpr ⟨le_rfl,
          one_le_maxDegree_spanningSubgraph_of_nonempty G (nonempty_iff_ne_empty.mpr hS)⟩
      rw [markovGraphExponent_def, markovGraphExponent_def, MarkovGraphParams.withBeta1_β,
        ← sum_erase_add _ _ h1, ← sum_erase_add (Icc 1 (spanningSubgraph G S).maxDegree)
          (fun k ↦ params.βStar k * starHomDensity k (spanningSubgraph G S)) h1]
      have hcongr : ∑ k ∈ (Icc 1 (spanningSubgraph G S).maxDegree).erase 1,
          (params.withBeta1 β₁').βStar k * starHomDensity k (spanningSubgraph G S) =
          ∑ k ∈ (Icc 1 (spanningSubgraph G S).maxDegree).erase 1,
            params.βStar k * starHomDensity k (spanningSubgraph G S) :=
        sum_congr rfl fun k hk ↦ by
          rw [MarkovGraphParams.withBeta1_βStar_of_ne params β₁' (ne_of_mem_erase hk)]
      rw [hcongr, MarkovGraphParams.withBeta1_βStar_one, starHomDensity_one_spanningSubgraph]; ring
  rw [markovGraphWeight_def, markovGraphWeight_def, MarkovGraphParams.withBeta1_T, hexp,
    ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private lemma aeval_setMonomial_scale {E : Type*} (S : Finset E) (a : ℂ) (z : E → ℂ) :
    aeval (fun e ↦ a * z e) (setMonomial S) = a ^ S.card * aeval z (setMonomial S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [setMonomial_insert he, card_insert_of_notMem he, pow_succ', map_mul, map_mul,
      aeval_X, aeval_X, ih]; ring

/-- **Proposition 4.5** (unlabeled, `extensions--ergms.tex`, lines 292–296; `\cite{mthesis}`,
Theorem 6.7): If `P` is a Markov random graph on a finite graph `G`, then the edge parameter
`β_1` does not affect the stability of `g_P`. -/
theorem isStronglyRayleigh_markovGraphProb_withBeta1_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (β₁' : ℝ) :
    IsStronglyRayleigh (markovGraphProb G (params.withBeta1 β₁')) ↔
      IsStronglyRayleigh (markovGraphProb G params) := by
  have hne0 : ∀ p : MarkovGraphParams, generatingPoly (markovGraphProb G p) ≠ 0 := fun p h0 ↦ by
    have hc := congrArg (fun f ↦ f.coeff (setFinsupp (∅ : Finset G.edgeSet))) h0
    simp only [coeff_generatingPoly, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hc
    exact (markovGraphProb_pos G p ∅).ne' hc
  let a := Real.exp ((1 / params.T) * ((β₁' - params.βStar 1) * (2 / (Fintype.card V : ℝ) ^ 2)))
  have ha : 0 < a := Real.exp_pos _
  have hZ : (markovGraphZ G params : ℂ) ≠ 0 := by exact_mod_cast (markovGraphZ_pos G params).ne'
  have hZratio : (((markovGraphZ G params / markovGraphZ G (params.withBeta1 β₁') : ℝ) : ℂ)) ≠ 0 :=
    by exact_mod_cast (div_pos (markovGraphZ_pos G params)
      (markovGraphZ_pos G (params.withBeta1 β₁'))).ne'
  have haeval : ∀ z : G.edgeSet → ℂ,
      aeval z (generatingPoly (markovGraphProb G (params.withBeta1 β₁'))) =
        ((markovGraphZ G params / markovGraphZ G (params.withBeta1 β₁') : ℝ) : ℂ) *
          aeval (fun e ↦ (a : ℂ) * z e) (generatingPoly (markovGraphProb G params)) := fun z ↦ by
    have halg : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    rw [generatingPoly_def, generatingPoly_def, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, map_mul, aeval_C, aeval_C, halg, halg, aeval_setMonomial_scale,
      markovGraphProb_def, markovGraphProb_def, markovGraphWeight_withBeta1]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    change (markovGraphWeight G params S : ℂ) * (a : ℂ) ^ S.card /
        (markovGraphZ G (params.withBeta1 β₁') : ℂ) * aeval z (setMonomial S) =
      (markovGraphZ G params : ℂ) / (markovGraphZ G (params.withBeta1 β₁') : ℂ) *
        ((markovGraphWeight G params S : ℂ) / (markovGraphZ G params : ℂ) *
          ((a : ℂ) ^ S.card * aeval z (setMonomial S)))
    field_simp [hZ]
  rw [isStronglyRayleigh_iff, isStronglyRayleigh_iff, isRealStable_iff, isRealStable_iff]
  simp only [hne0, false_or]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hne := h (fun e ↦ ((a⁻¹ : ℝ) : ℂ) * z e) fun e ↦ by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.mpr ha) (hz e)
    rw [haeval] at hne
    have hscale : (fun e ↦ (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z e)) = z := by
      ext e
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
    rw [hscale] at hne; exact right_ne_zero_of_mul hne
  · rw [haeval]
    refine mul_ne_zero hZratio (h (fun e ↦ (a : ℂ) * z e) fun e ↦ ?_)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha (hz e)

end EdgeParameterInvariance

/-! ### 3. Propositions 4.1 & 4.2: Strongly Rayleigh Cubic Markov Random Graphs (`K_3`) -/

section CubicStronglyRayleigh

private lemma generatingPoly_K3_eq_of_beta1_zero (params : MarkovGraphParams)
    (hβ1 : params.βStar 1 = 0) :
    let b := Real.exp (2 / (9 * params.T) * params.βStar 2)
    let c := Real.exp (2 / (9 * params.T) * params.β)
    C (markovGraphZ K3 params) * generatingPoly (markovGraphProb K3 params) =
      1 + (X k3Edge1 + X k3Edge2 + X k3Edge3) +
        C b * (X k3Edge1 * X k3Edge2 + X k3Edge1 * X k3Edge3 + X k3Edge2 * X k3Edge3) +
        C (b ^ 2 * c) * (X k3Edge1 * X k3Edge2 * X k3Edge3) := by
  intro b c
  rw [generatingPoly_def, mul_sum]
  have hZ : markovGraphZ K3 params ≠ 0 := (markovGraphZ_pos K3 params).ne'
  simp_rw [show ∀ S : Finset K3.edgeSet,
      C (markovGraphZ K3 params) * (C (markovGraphProb K3 params S) * setMonomial S) =
        C (markovGraphWeight K3 params S) * setMonomial S from fun S ↦ by
    rw [← mul_assoc, ← map_mul, markovGraphProb_def, mul_div_cancel₀ _ hZ]]
  have h23 : k3Edge2 ∉ ({k3Edge3} : Finset K3.edgeSet) := by simp [k3Edge2_ne_k3Edge3]
  have h03 : (∅ : Finset K3.edgeSet) ≠ {k3Edge3} := (singleton_ne_empty k3Edge3).symm
  have hp3 : ({k3Edge3} : Finset K3.edgeSet).powerset = {∅, {k3Edge3}} := by
    ext s; simp [subset_singleton_iff]
  rw [← powerset_univ, univ_k3_edgeSet,
    sum_powerset_insert (by simp [k3Edge1_ne_k3Edge2, k3Edge1_ne_k3Edge3])]
  simp_rw [sum_powerset_insert h23, hp3, sum_pair h03, insert_empty_eq]
  have hw1 : ∀ {S : Finset K3.edgeSet}, S.card = 1 → markovGraphWeight K3 params S = 1 :=
    fun hS ↦ by rw [markovGraphWeight_K3_card_one params hS, hβ1, mul_zero, Real.exp_zero]
  have hw2 : ∀ {S : Finset K3.edgeSet}, S.card = 2 → markovGraphWeight K3 params S = b :=
    fun hS ↦ by
      rw [markovGraphWeight_K3_card_two params hS, hβ1, mul_zero, zero_add]; dsimp only [b]
      congr 1; ring
  have hw3 : ∀ {S : Finset K3.edgeSet}, S.card = 3 → markovGraphWeight K3 params S = b ^ 2 * c :=
    fun hS ↦ by
      rw [markovGraphWeight_K3_card_three params hS, hβ1, mul_zero, zero_add]; dsimp only [b, c]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hc123 : ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, k3Edge1_ne_k3Edge2, k3Edge1_ne_k3Edge3, k3Edge2_ne_k3Edge3, rfl⟩
  have h123 : k3Edge1 ∉ ({k3Edge2, k3Edge3} : Finset K3.edgeSet) := by
    simp [k3Edge1_ne_k3Edge2, k3Edge1_ne_k3Edge3]
  have h13 : k3Edge1 ∉ ({k3Edge3} : Finset K3.edgeSet) := by simp [k3Edge1_ne_k3Edge3]
  have h12 : k3Edge1 ∉ ({k3Edge2} : Finset K3.edgeSet) := by simp [k3Edge1_ne_k3Edge2]
  rw [markovGraphWeight_K3_card_zero params card_empty, hw1 (card_singleton k3Edge3),
    hw1 (card_singleton k3Edge2), hw1 (card_singleton k3Edge1),
    hw2 (card_pair k3Edge2_ne_k3Edge3), hw2 (card_pair k3Edge1_ne_k3Edge3),
    hw2 (card_pair k3Edge1_ne_k3Edge2), hw3 hc123]
  simp only [setMonomial_empty, setMonomial_insert h123, setMonomial_insert h23,
    setMonomial_insert h13, setMonomial_insert h12, setMonomial_singleton, C_1]
  ring

private lemma k3_rayleigh_quadratic_nonneg (params : MarkovGraphParams)
    (hβ1 : params.βStar 1 = 0) (hSR : IsStronglyRayleigh (markovGraphProb K3 params)) (t : ℝ) :
    let b := Real.exp (2 / (9 * params.T) * params.βStar 2)
    let c := Real.exp (2 / (9 * params.T) * params.β)
    0 ≤ b ^ 2 * (1 - c) * t ^ 2 + b * (1 - b * c) * t + (1 - b) := by
  intro b c
  let x : K3.edgeSet → ℝ := fun e ↦ if e = k3Edge3 then t else 0
  have hx1 : x k3Edge1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h k3Edge1_ne_k3Edge3
  have hx2 : x k3Edge2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h k3Edge2_ne_k3Edge3
  have hx3 : x k3Edge3 = t := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  let g := generatingPoly (markovGraphProb K3 params)
  let Z := markovGraphZ K3 params
  have hZg := generatingPoly_K3_eq_of_beta1_zero params hβ1
  change C Z * g = 1 + (X k3Edge1 + X k3Edge2 + X k3Edge3) +
    C b * (X k3Edge1 * X k3Edge2 + X k3Edge1 * X k3Edge3 + X k3Edge2 * X k3Edge3) +
    C (b ^ 2 * c) * (X k3Edge1 * X k3Edge2 * X k3Edge3) at hZg
  have heval_g : Z * eval x g = 1 + t := by
    have h := congrArg (eval x) hZg
    simp only [map_mul, map_add, map_one, eval_C, eval_X, hx1, hx2, hx3] at h; linarith
  have hp1 : C Z * pderiv k3Edge1 g =
      1 + C b * (X k3Edge2 + X k3Edge3) + C (b ^ 2 * c) * (X k3Edge2 * X k3Edge3) := by
    have h := congrArg (pderiv k3Edge1) hZg
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, ← C_1] at h; rw [h]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne k3Edge1_ne_k3Edge2.symm, pderiv_X_of_ne k3Edge1_ne_k3Edge3.symm, smul_eq_mul]
    ring
  have hp2 : C Z * pderiv k3Edge2 g =
      1 + C b * (X k3Edge1 + X k3Edge3) + C (b ^ 2 * c) * (X k3Edge1 * X k3Edge3) := by
    have h := congrArg (pderiv k3Edge2) hZg
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, ← C_1] at h; rw [h]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne k3Edge1_ne_k3Edge2, pderiv_X_of_ne k3Edge2_ne_k3Edge3.symm, smul_eq_mul]
    ring
  have hp12 : C Z * pderiv k3Edge1 (pderiv k3Edge2 g) = C b + C (b ^ 2 * c) * X k3Edge3 := by
    have h := congrArg (pderiv k3Edge1) hp2
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, ← C_1] at h; rw [h]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne k3Edge1_ne_k3Edge3.symm, smul_eq_mul]; ring
  have heval_p1 : Z * eval x (pderiv k3Edge1 g) = 1 + b * t := by
    have h := congrArg (eval x) hp1
    simp only [map_mul, map_add, map_one, eval_C, eval_X, hx2, hx3] at h; linarith
  have heval_p2 : Z * eval x (pderiv k3Edge2 g) = 1 + b * t := by
    have h := congrArg (eval x) hp2
    simp only [map_mul, map_add, map_one, eval_C, eval_X, hx1, hx3] at h; linarith
  have heval_p12 : Z * eval x (pderiv k3Edge1 (pderiv k3Edge2 g)) = b + b ^ 2 * c * t := by
    have h := congrArg (eval x) hp12
    simp only [map_mul, map_add, eval_C, eval_X, hx3] at h; linarith
  have hmul : 0 ≤ (Z * eval x (pderiv k3Edge1 g)) * (Z * eval x (pderiv k3Edge2 g)) -
      (Z * eval x g) * (Z * eval x (pderiv k3Edge1 (pderiv k3Edge2 g))) := by
    have h1 := mul_nonneg (sq_nonneg Z) (sub_nonneg.mpr (hSR.rayleigh_eval_le k3Edge1_ne_k3Edge2 x))
    linarith
  rw [heval_p1, heval_p2, heval_g, heval_p12] at hmul; linarith

private lemma cubic_complex_ne_zero {b c : ℝ} (hb_pos : 0 < b) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (hdisc : (1 - b * c) ^ 2 ≤ 4 * (1 - c) * (1 - b))
    {y₁ y₂ y₃ : ℂ} (hy₁ : 0 < y₁.im) (hy₂ : 0 < y₂.im) (hy₃ : 0 < y₃.im) :
    1 + (y₁ + y₂ + y₃) + (b : ℂ) * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) +
      ((b ^ 2 * c : ℝ) : ℂ) * (y₁ * y₂ * y₃) ≠ 0 := by
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have hb_eq : b = 1 := by nlinarith
    subst hb_eq
    have hfac : 1 + (y₁ + y₂ + y₃) + ((1 : ℝ) : ℂ) * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) +
        (((1 : ℝ) ^ 2 * 1 : ℝ) : ℂ) * (y₁ * y₂ * y₃) =
        (1 + y₁) * (1 + y₂) * (1 + y₃) := by push_cast; ring
    rw [hfac]
    have hne : ∀ w : ℂ, 0 < w.im → 1 + w ≠ 0 := fun w hw h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him; linarith
    exact mul_ne_zero (mul_ne_zero (hne y₁ hy₁) (hne y₂ hy₂)) (hne y₃ hy₃)
  · intro h0
    let Q : ℝ → ℝ := fun u ↦ b ^ 2 * (1 - c) * u ^ 2 + b * (1 - b * c) * u + (1 - b)
    have hQ : ∀ u : ℝ, 0 ≤ Q u := fun u ↦ by
      have hsq : 4 * (1 - c) * Q u = (2 * b * (1 - c) * u + (1 - b * c)) ^ 2 +
          (4 * (1 - c) * (1 - b) - (1 - b * c) ^ 2) := by dsimp only [Q]; ring
      exact nonneg_of_mul_nonneg_right
        (by rw [hsq]; positivity [sub_nonneg.mpr hdisc]) (by linarith)
    let A : ℂ := 1 + y₂ + y₃ + (b : ℂ) * (y₂ * y₃)
    let B : ℂ := 1 + (b : ℂ) * (y₂ + y₃) + ((b ^ 2 * c : ℝ) : ℂ) * (y₂ * y₃)
    have hAB : A + y₁ * B = 0 := by rw [← h0]; dsimp only [A, B]; push_cast; ring
    have hre : A.re + (y₁.re * B.re - y₁.im * B.im) = 0 := by
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hAB
    have him : A.im + (y₁.re * B.im + y₁.im * B.re) = 0 := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hAB
    have hcross_le : A.im * B.re - A.re * B.im ≤ 0 := by
      have hid : A.im * B.re - A.re * B.im = (A.im + (y₁.re * B.im + y₁.im * B.re)) * B.re -
          (A.re + (y₁.re * B.re - y₁.im * B.im)) * B.im - y₁.im * (B.re ^ 2 + B.im ^ 2) := by ring
      rw [hid, him, hre]; nlinarith [sq_nonneg B.re, sq_nonneg B.im]
    have hcross_eq : A.im * B.re - A.re * B.im =
        y₂.im * (Q y₃.re + b ^ 2 * (1 - c) * y₃.im ^ 2) +
          y₃.im * (Q y₂.re + b ^ 2 * (1 - c) * y₂.im ^ 2) := by
      dsimp only [A, B, Q]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
    have hpos_term : 0 < y₂.im * (b ^ 2 * (1 - c) * y₃.im ^ 2) := by positivity
    have h1 : 0 ≤ y₂.im * Q y₃.re := mul_nonneg hy₂.le (hQ y₃.re)
    have h2 : 0 ≤ y₃.im * Q y₂.re := mul_nonneg hy₃.le (hQ y₂.re)
    have h3 : 0 ≤ y₃.im * (b ^ 2 * (1 - c) * y₂.im ^ 2) := by positivity
    linarith

/-- **Proposition 4.2** (`\label{prop:cubicmarkovgen}`, `extensions--ergms.tex`, lines 268–273;
`\cite{mthesis}`, Theorem 5.5, sharp characterization):
The cubic Markov random graph on `K_3` is strongly Rayleigh if and only if `β ≤ 0`, `β_2 ≤ 0`,
and `(1 - b c)^2 ≤ 4 (1 - c) (1 - b)`, where `b = exp((2 / (9 T)) β_2)` and
`c = exp((2 / (9 T)) β)`. -/
theorem isStronglyRayleigh_cubicMarkov_iff (params : MarkovGraphParams) :
    IsStronglyRayleigh (markovGraphProb K3 params) ↔
      params.β ≤ 0 ∧ params.βStar 2 ≤ 0 ∧
        (1 - Real.exp (2 / (9 * params.T) * params.βStar 2) *
          Real.exp (2 / (9 * params.T) * params.β)) ^ 2 ≤
          4 * (1 - Real.exp (2 / (9 * params.T) * params.β)) *
            (1 - Real.exp (2 / (9 * params.T) * params.βStar 2)) := by
  rw [← isStronglyRayleigh_markovGraphProb_withBeta1_iff K3 params 0]
  have hT_eq : (params.withBeta1 0).T = params.T := MarkovGraphParams.withBeta1_T params 0
  have hβ_eq : (params.withBeta1 0).β = params.β := MarkovGraphParams.withBeta1_β params 0
  have hβ2_eq : (params.withBeta1 0).βStar 2 = params.βStar 2 :=
    MarkovGraphParams.withBeta1_βStar_of_ne params 0 (by decide)
  rw [← hT_eq, ← hβ_eq, ← hβ2_eq]
  have hβ1 : (params.withBeta1 0).βStar 1 = 0 := MarkovGraphParams.withBeta1_βStar_one params 0
  generalize params.withBeta1 0 = p at hβ1 ⊢
  let b := Real.exp (2 / (9 * p.T) * p.βStar 2)
  let c := Real.exp (2 / (9 * p.T) * p.β)
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hT_coeff : 0 < 2 / (9 * p.T) := div_pos zero_lt_two (mul_pos (by norm_num) p.hT)
  refine ⟨fun hSR ↦ ?_, fun ⟨hβ, hβ2, hdisc⟩ ↦ ?_⟩
  · have hQ := k3_rayleigh_quadratic_nonneg p hβ1 hSR
    change ∀ t : ℝ, 0 ≤ b ^ 2 * (1 - c) * t ^ 2 + b * (1 - b * c) * t + (1 - b) at hQ
    have hb1 : b ≤ 1 := by linarith [hQ 0]
    have hc1 : c ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hc_sub : 0 < c - 1 := sub_pos.mpr hgt
      let t₀ := (1 + 1 / (c - 1)) / b
      have hplus := hQ t₀; have hminus := hQ (-t₀)
      have hsum : (b ^ 2 * (1 - c) * t₀ ^ 2 + b * (1 - b * c) * t₀ + (1 - b)) +
          (b ^ 2 * (1 - c) * (-t₀) ^ 2 + b * (1 - b * c) * (-t₀) + (1 - b)) =
          2 * (-b - c - 1 / (c - 1)) := by dsimp only [t₀]; field_simp [hb.ne', hc_sub.ne']; ring
      have hinv : 0 < 1 / (c - 1) := div_pos one_pos hc_sub
      linarith
    refine ⟨nonpos_of_mul_nonpos_right (Real.exp_le_one_iff.mp hc1) hT_coeff,
      nonpos_of_mul_nonpos_right (Real.exp_le_one_iff.mp hb1) hT_coeff, ?_⟩
    change (1 - b * c) ^ 2 ≤ 4 * (1 - c) * (1 - b)
    rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
    · rw [hc_eq] at hQ ⊢
      have hb_eq : b = 1 := by
        have h1 := hQ (-2 / b)
        have h2 : b ^ 2 * (1 - 1) * (-2 / b) ^ 2 + b * (1 - b * 1) * (-2 / b) + (1 - b) =
            -(1 - b) := by field_simp [hb.ne']; ring
        linarith
      rw [hb_eq]; norm_num
    · have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
      have hv := hQ (-(1 - b * c) / (2 * b * (1 - c)))
      have hid : 4 * (1 - c) *
          (b ^ 2 * (1 - c) * (-(1 - b * c) / (2 * b * (1 - c))) ^ 2 +
            b * (1 - b * c) * (-(1 - b * c) / (2 * b * (1 - c))) + (1 - b)) =
          4 * (1 - c) * (1 - b) - (1 - b * c) ^ 2 := by field_simp [hb.ne', h1c.ne']; ring
      have hmul : 0 ≤ 4 * (1 - c) * (1 - b) - (1 - b * c) ^ 2 := by
        rw [← hid]; exact mul_nonneg (by linarith) hv
      linarith
  · rw [isStronglyRayleigh_iff, isRealStable_iff]; right; intro z hz
    have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT_coeff.le hβ)
    have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT_coeff.le hβ2)
    have halg : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    have hZg := congrArg (aeval z) (generatingPoly_K3_eq_of_beta1_zero p hβ1)
    change aeval z (C (markovGraphZ K3 p) * generatingPoly (markovGraphProb K3 p)) =
      aeval z (1 + (X k3Edge1 + X k3Edge2 + X k3Edge3) +
        C b * (X k3Edge1 * X k3Edge2 + X k3Edge1 * X k3Edge3 + X k3Edge2 * X k3Edge3) +
        C (b ^ 2 * c) * (X k3Edge1 * X k3Edge2 * X k3Edge3)) at hZg
    simp only [map_mul, map_add, map_one, aeval_C, aeval_X, halg, ← Complex.ofReal_mul] at hZg
    have hne := cubic_complex_ne_zero hb hb1 hc1 hdisc (hz k3Edge1) (hz k3Edge2) (hz k3Edge3)
    rw [← hZg] at hne; exact right_ne_zero_of_mul hne

/-- **Proposition 4.2** (`\label{prop:cubicmarkovgen}`, `extensions--ergms.tex`, lines 268–273,
sufficiency of the stated curve):
Any cubic Markov random graph on `K_3` with `β ≤ 0`, `2 / 3 < exp((2 / (9 T)) β)`, and
`β_2 = (9 T / 2) ln(3 exp((2 / (9 T)) β) - 2) - 2 β` is strongly Rayleigh. -/
theorem isStronglyRayleigh_cubicMarkov_of_curve (params : MarkovGraphParams)
    (hβ_le : params.β ≤ 0)
    (hβ_gt : 2 / 3 < Real.exp (2 / (9 * params.T) * params.β))
    (hβ2 : params.βStar 2 =
      (9 * params.T / 2) * Real.log (3 * Real.exp (2 / (9 * params.T) * params.β) - 2) -
        2 * params.β) :
    IsStronglyRayleigh (markovGraphProb K3 params) := by
  rw [isStronglyRayleigh_cubicMarkov_iff]
  let c := Real.exp (2 / (9 * params.T) * params.β)
  have hc_gt : 2 / 3 < c := hβ_gt
  have hT_coeff : 0 < 2 / (9 * params.T) := div_pos zero_lt_two (mul_pos (by norm_num) params.hT)
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT_coeff.le hβ_le)
  have h3c : 0 < 3 * c - 2 := by linarith
  have hb_eq : Real.exp (2 / (9 * params.T) * params.βStar 2) = (3 * c - 2) / c ^ 2 := by
    have hTne : params.T ≠ 0 := params.hT.ne'
    have hexp_arg : 2 / (9 * params.T) * params.βStar 2 =
        Real.log (3 * c - 2) - 2 * (2 / (9 * params.T) * params.β) := by
      rw [hβ2]; dsimp only [c]; field_simp [hTne]
    rw [hexp_arg, Real.exp_sub, Real.exp_log h3c, two_mul, Real.exp_add, sq]
  have hb_le_one : (3 * c - 2) / c ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c - 1)]
  refine ⟨hβ_le, nonpos_of_mul_nonpos_right (Real.exp_le_one_iff.mp (hb_eq ▸ hb_le_one)) hT_coeff,
    ?_⟩
  change (1 - Real.exp (2 / (9 * params.T) * params.βStar 2) * c) ^ 2 ≤
    4 * (1 - c) * (1 - Real.exp (2 / (9 * params.T) * params.βStar 2))
  rw [hb_eq]
  have hc_pos : 0 < c := by linarith
  have hdiff : 4 * (1 - c) * (1 - (3 * c - 2) / c ^ 2) -
      (1 - (3 * c - 2) / c ^ 2 * c) ^ 2 = 4 * (1 - c) ^ 3 / c ^ 2 := by
    field_simp [hc_pos.ne']; ring
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hnn : 0 ≤ 4 * (1 - c) ^ 3 / c ^ 2 := by positivity
  linarith

/-- **Counterexample to the necessity direction of Proposition 4.2** (`\label{prop:cubicmarkovgen}`,
`extensions--ergms.tex`, lines 268–273):
There exists a cubic Markov random graph on `K_3` with `β ≤ 0` and
`3 exp((2 / (9 T)) β) - 2 > 0` that is strongly Rayleigh even though
`β_2 ≠ (9 T / 2) ln(3 exp((2 / (9 T)) β) - 2) - 2 β`. -/
theorem exists_cubicMarkov_isStronglyRayleigh_not_on_curve :
    ∃ params : MarkovGraphParams,
      params.β ≤ 0 ∧
        0 < 3 * Real.exp (2 / (9 * params.T) * params.β) - 2 ∧
        IsStronglyRayleigh (markovGraphProb K3 params) ∧
        params.βStar 2 ≠
          (9 * params.T / 2) * Real.log (3 * Real.exp (2 / (9 * params.T) * params.β) - 2) -
            2 * params.β := by
  let params : MarkovGraphParams :=
    { T := 2 / 9, hT := by norm_num, β := Real.log (5 / 6),
      βStar := fun k ↦ if k = 2 then Real.log (3 / 4) else 0 }
  have hcoeff : 2 / (9 * params.T) = 1 := by dsimp [params]; norm_num
  have hb2 : params.βStar 2 = Real.log (3 / 4) := rfl
  have hβ : params.β = Real.log (5 / 6) := rfl
  refine ⟨params, Real.log_nonpos (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [hcoeff, one_mul, hβ, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 6)]; norm_num
  · rw [isStronglyRayleigh_cubicMarkov_iff, hcoeff, one_mul, one_mul, hb2, hβ,
      Real.exp_log (by norm_num : (0 : ℝ) < 5 / 6), Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
    exact ⟨Real.log_nonpos (by norm_num) (by norm_num),
      Real.log_nonpos (by norm_num) (by norm_num), by norm_num⟩
  · intro heq
    have hcoeff2 : 9 * params.T / 2 = 1 := by dsimp [params]; norm_num
    rw [hcoeff, hcoeff2, one_mul, one_mul, hb2, hβ,
      Real.exp_log (by norm_num : (0 : ℝ) < 5 / 6)] at heq
    have hexp := congrArg Real.exp heq
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4), Real.exp_sub,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 * (5 / 6) - 2),
      two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 6)] at hexp
    norm_num at hexp

/-- **Proposition 4.1** (`\label{prop:cubicmarkovedgetriangle}`, `extensions--ergms.tex`,
lines 262–266; `\cite{mthesis}`, Theorem 5.4):
The edge-triangle cubic Markov random graph (`G = K_3` with `β_2 = 0`) is strongly Rayleigh if and
only if the triangle parameter `β = 0`. -/
theorem isStronglyRayleigh_cubicMarkov_edgeTriangle_iff (params : MarkovGraphParams)
    (hβ2 : params.βStar 2 = 0) :
    IsStronglyRayleigh (markovGraphProb K3 params) ↔ params.β = 0 := by
  rw [isStronglyRayleigh_cubicMarkov_iff, hβ2, mul_zero, Real.exp_zero, one_mul, sub_self,
    mul_zero]
  refine ⟨fun ⟨_, _, hsq⟩ ↦ ?_, fun hβ ↦ ?_⟩
  · have hc1 : Real.exp (2 / (9 * params.T) * params.β) = 1 := by
      have h0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)); linarith
    have hT_coeff : 2 / (9 * params.T) ≠ 0 :=
      (div_pos zero_lt_two (mul_pos (by norm_num) params.hT)).ne'
    exact (mul_eq_zero.mp (Real.exp_injective (hc1.trans Real.exp_zero.symm))).resolve_left hT_coeff
  · rw [hβ, mul_zero, Real.exp_zero]; norm_num

end CubicStronglyRayleigh

/-! ### 4. Propositions 4.3 & 4.4: Necessary Conditions for Higher-Order Markov Random Graphs -/

section HigherOrderNecessaryConditions

variable {V : Type*}

/-- A simple graph `G` contains at least one triangle (`extensions--ergms.tex`, line 280). -/
def HasTriangle (G : SimpleGraph V) : Prop :=
  ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w

@[simp]
theorem hasTriangle_iff (G : SimpleGraph V) :
    HasTriangle G ↔ ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by rfl

/-- A simple graph `G` contains at least one `3`-star (`extensions--ergms.tex`, line 286). -/
def HasThreeStar (G : SimpleGraph V) : Prop :=
  ∃ u v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ G.Adj u v₃

@[simp]
theorem hasThreeStar_iff (G : SimpleGraph V) :
    HasThreeStar G ↔
      ∃ u v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ G.Adj u v₃ := by
  rfl

private def mkEdge {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.mpr h⟩

private lemma mkEdge_ne_of_right_ne {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : mkEdge huv ≠ mkEdge huw := fun h ↦ by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hvw'⟩ | ⟨_, hvu⟩
  · exact hvw hvw'
  · exact G.ne_of_adj huv hvu.symm

variable [DecidableEq V]

private lemma spanningSubgraph_pair_adj {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (x y : V) :
    (spanningSubgraph G {mkEdge huv, mkEdge huw}).Adj x y ↔
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  rw [spanningSubgraph_adj]
  simp only [map_insert, map_singleton, Function.Embedding.coeFn_mk, mem_insert, mem_singleton,
    mkEdge, Sym2.eq_iff]; tauto

private lemma spanningSubgraph_triangle_adj {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) (x y : V) :
    (spanningSubgraph G {mkEdge huv, mkEdge huw, mkEdge hvw}).Adj x y ↔
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) ∨
        (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
  rw [spanningSubgraph_adj]
  simp only [map_insert, map_singleton, Function.Embedding.coeFn_mk, mem_insert, mem_singleton,
    mkEdge, Sym2.eq_iff]; tauto

private lemma spanningSubgraph_threeStar_adj {G : SimpleGraph V} {u v₁ v₂ v₃ : V}
    (h1 : G.Adj u v₁) (h2 : G.Adj u v₂) (h3 : G.Adj u v₃) (x y : V) :
    (spanningSubgraph G {mkEdge h1, mkEdge h2, mkEdge h3}).Adj x y ↔
      (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u) ∨ (x = u ∧ y = v₂) ∨ (x = v₂ ∧ y = u) ∨
        (x = u ∧ y = v₃) ∨ (x = v₃ ∧ y = u) := by
  rw [spanningSubgraph_adj]
  simp only [map_insert, map_singleton, Function.Embedding.coeFn_mk, mem_insert, mem_singleton,
    mkEdge, Sym2.eq_iff]; tauto

variable [Fintype V]

private lemma markovGraphExponent_add_le_of_isStronglyRayleigh (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams)
    (hSR : IsStronglyRayleigh (markovGraphProb G params))
    {S₀ : Finset G.edgeSet} {i j : G.edgeSet} (hij : i ≠ j) (hi : i ∉ S₀) (hj : j ∉ S₀) :
    markovGraphExponent G params S₀ +
      markovGraphExponent G params (insert i (insert j S₀)) ≤
      markovGraphExponent G params (insert i S₀) +
        markovGraphExponent G params (insert j S₀) := by
  have hlat := hSR.mul_le_mul_insert hij hi hj
  simp only [markovGraphProb_def, div_mul_div_comm] at hlat
  have hmul := (div_le_div_iff_of_pos_right
    (mul_pos (markovGraphZ_pos G params) (markovGraphZ_pos G params))).mp hlat
  simp only [markovGraphWeight_def, ← Real.exp_add, Real.exp_le_exp, ← mul_add] at hmul
  exact (mul_le_mul_iff_right₀ (div_pos one_pos params.hT)).mp hmul

omit [DecidableEq V] in
private lemma nonpos_of_div_card_pow_nonpos (u : V) {x : ℝ} {n : ℕ}
    (h : x / (Fintype.card V : ℝ) ^ n ≤ 0) : x ≤ 0 := by
  have : Nonempty V := ⟨u⟩
  have hcard : 0 < (Fintype.card V : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
  have hmul := mul_nonpos_of_nonpos_of_nonneg h hcard.le
  rwa [div_mul_cancel₀ _ hcard.ne'] at hmul

private lemma maxDegree_spanningSubgraph_le_card (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (spanningSubgraph G S).maxDegree ≤ S.card := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  rw [SimpleGraph.degree, ← card_map ⟨Subtype.val, Subtype.val_injective⟩]
  have hinj : Set.InjOn (fun y : V ↦ s(x, y)) ((spanningSubgraph G S).neighborFinset x) := by
    intro y₁ _ y₂ _ h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [← card_image_of_injOn hinj]
  refine card_le_card fun e he ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp he
  simpa [mem_neighborFinset, spanningSubgraph_adj] using hy

private lemma cliqueFinset_spanningSubgraph_eq_empty_of_card_lt_three (G : SimpleGraph V)
    {S : Finset G.edgeSet} (hS : S.card < 3) : (spanningSubgraph G S).cliqueFinset 3 = ∅ := by
  ext s; simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]; rintro ⟨hcl, hsc⟩
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.mp hsc
  obtain ⟨hG_uv, he_uv⟩ := (spanningSubgraph_adj_iff_exists S u v).mp (hcl (by simp) (by simp) huv)
  obtain ⟨hG_uw, he_uw⟩ := (spanningSubgraph_adj_iff_exists S u w).mp (hcl (by simp) (by simp) huw)
  obtain ⟨hG_vw, he_vw⟩ := (spanningSubgraph_adj_iff_exists S v w).mp (hcl (by simp) (by simp) hvw)
  let e₁ := mkEdge hG_uv; let e₂ := mkEdge hG_uw; let e₃ := mkEdge hG_vw
  have h12 : e₁ ≠ e₂ := mkEdge_ne_of_right_ne hG_uv hG_uw hvw
  have h13 : e₁ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huw h1
  have h23 : e₂ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huw h1
  have hsub : ({e₁, e₂, e₃} : Finset G.edgeSet) ⊆ S := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hcard : ({e₁, e₂, e₃} : Finset G.edgeSet).card = 3 :=
    card_eq_three.mpr ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩
  have hle := card_le_card hsub; omega

private lemma markovGraphExponent_singleton (G : SimpleGraph V) (params : MarkovGraphParams)
    (e : G.edgeSet) :
    markovGraphExponent G params {e} = 2 * (params.βStar 1 / (Fintype.card V : ℝ) ^ 2) := by
  have hmax : (spanningSubgraph G {e}).maxDegree = 1 :=
    le_antisymm (by simpa using maxDegree_spanningSubgraph_le_card G {e})
      (one_le_maxDegree_spanningSubgraph_of_nonempty G (singleton_nonempty e))
  have htri : triangleHomDensity (spanningSubgraph G {e}) = 0 := by
    rw [triangleHomDensity_apply,
      cliqueFinset_spanningSubgraph_eq_empty_of_card_lt_three G (by simp)]; simp
  rw [markovGraphExponent_def, hmax, htri]
  change _ + ∑ k ∈ ({1} : Finset ℕ), _ = _
  rw [sum_singleton, starHomDensity_one_spanningSubgraph, card_singleton]; ring

private lemma markovGraphExponent_twoStar (G : SimpleGraph V) (params : MarkovGraphParams)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    markovGraphExponent G params {mkEdge huv, mkEdge huw} =
      4 * (params.βStar 1 / (Fintype.card V : ℝ) ^ 2) +
        6 * (params.βStar 2 / (Fintype.card V : ℝ) ^ 3) := by
  let S : Finset G.edgeSet := {mkEdge huv, mkEdge huw}; let GS := spanningSubgraph G S
  have huv_ne : u ≠ v := G.ne_of_adj huv; have huw_ne : u ≠ w := G.ne_of_adj huw
  have hScard : S.card = 2 := card_pair (mkEdge_ne_of_right_ne huv huw hvw)
  have hdu : GS.degree u = 2 := by
    have hnu : GS.neighborFinset u = {v, w} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_pair_adj huv huw, mem_insert, mem_singleton]
      grind
    rw [SimpleGraph.degree, hnu, card_pair hvw]
  have hdv : GS.degree v = 1 := by
    have hnv : GS.neighborFinset v = {u} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_pair_adj huv huw, mem_singleton]; grind
    rw [SimpleGraph.degree, hnv, card_singleton]
  have hdw : GS.degree w = 1 := by
    have hnw : GS.neighborFinset w = {u} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_pair_adj huv huw, mem_singleton]; grind
    rw [SimpleGraph.degree, hnw, card_singleton]
  have hdx : ∀ x : V, x ∉ ({u, v, w} : Finset V) → GS.degree x = 0 := fun x hx ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hnx : GS.neighborFinset x = ∅ := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_pair_adj huv huw]
      simp only [notMem_empty, iff_false]; grind
    rw [SimpleGraph.degree, hnx, card_empty]
  have hmax : GS.maxDegree = 2 :=
    le_antisymm (by simpa [hScard] using maxDegree_spanningSubgraph_le_card G S)
      (hdu ▸ GS.degree_le_maxDegree u)
  have htri : triangleHomDensity GS = 0 := by
    rw [triangleHomDensity_apply,
      cliqueFinset_spanningSubgraph_eq_empty_of_card_lt_three G (by omega)]; simp
  have hsum2 : (∑ x : V, (GS.degree x : ℝ) ^ 2) = 6 := by
    rw [← sum_subset (subset_univ ({u, v, w} : Finset V))
      (fun x _ hx ↦ by rw [hdx x hx]; norm_num),
      sum_insert (by simp [huv_ne, huw_ne]), sum_insert (by simp [hvw]), sum_singleton,
      hdu, hdv, hdw]; norm_num
  rw [markovGraphExponent_def, hmax, htri]
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, sum_pair (by decide), starHomDensity_one_spanningSubgraph, hScard,
    starHomDensity_apply, hsum2]; ring

/-- If a finite graph `G` contains a `2`-star (`v ≠ w` both adjacent to `u`) and its Markov random
graph distribution is strongly Rayleigh, then `β_2 ≤ 0` (`extensions--ergms.tex`, lines 278–288). -/
theorem beta2_le_zero_of_isStronglyRayleigh_of_hasTwoStar (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams)
    (h2star : ∃ u v w : V, v ≠ w ∧ G.Adj u v ∧ G.Adj u w)
    (hSR : IsStronglyRayleigh (markovGraphProb G params)) : params.βStar 2 ≤ 0 := by
  obtain ⟨u, v, w, hvw, huv, huw⟩ := h2star
  have hle := markovGraphExponent_add_le_of_isStronglyRayleigh G params hSR (S₀ := ∅)
    (mkEdge_ne_of_right_ne huv huw hvw) (notMem_empty _) (notMem_empty _)
  change markovGraphExponent G params ∅ + markovGraphExponent G params {mkEdge huv, mkEdge huw} ≤
    markovGraphExponent G params {mkEdge huv} + markovGraphExponent G params {mkEdge huw} at hle
  rw [markovGraphExponent_empty, markovGraphExponent_singleton, markovGraphExponent_singleton,
    markovGraphExponent_twoStar G params huv huw hvw] at hle
  exact nonpos_of_div_card_pow_nonpos u (n := 3) (by linarith)

private lemma markovGraphExponent_triangle (G : SimpleGraph V) (params : MarkovGraphParams)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    markovGraphExponent G params {mkEdge huv, mkEdge huw, mkEdge hvw} =
      6 * (params.β / (Fintype.card V : ℝ) ^ 3) +
        6 * (params.βStar 1 / (Fintype.card V : ℝ) ^ 2) +
        12 * (params.βStar 2 / (Fintype.card V : ℝ) ^ 3) := by
  let S : Finset G.edgeSet := {mkEdge huv, mkEdge huw, mkEdge hvw}; let GS := spanningSubgraph G S
  have huv_ne : u ≠ v := G.ne_of_adj huv; have huw_ne : u ≠ w := G.ne_of_adj huw
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hdu : GS.degree u = 2 := by
    have hnu : GS.neighborFinset u = {v, w} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_triangle_adj huv huw hvw, mem_insert,
        mem_singleton]; grind
    rw [SimpleGraph.degree, hnu, card_pair hvw_ne]
  have hdv : GS.degree v = 2 := by
    have hnv : GS.neighborFinset v = {u, w} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_triangle_adj huv huw hvw, mem_insert,
        mem_singleton]; grind
    rw [SimpleGraph.degree, hnv, card_pair huw_ne]
  have hdw : GS.degree w = 2 := by
    have hnw : GS.neighborFinset w = {u, v} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_triangle_adj huv huw hvw, mem_insert,
        mem_singleton]; grind
    rw [SimpleGraph.degree, hnw, card_pair huv_ne]
  have hdx : ∀ x : V, x ∉ ({u, v, w} : Finset V) → GS.degree x = 0 := fun x hx ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hnx : GS.neighborFinset x = ∅ := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_triangle_adj huv huw hvw]
      simp only [notMem_empty, iff_false]; grind
    rw [SimpleGraph.degree, hnx, card_empty]
  have hmax : GS.maxDegree = 2 := by
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_)
      (hdu ▸ GS.degree_le_maxDegree u)
    by_cases hx : x ∈ ({u, v, w} : Finset V)
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
    · rw [hdx x hx]; omega
  have hcl : GS.cliqueFinset 3 = {{u, v, w}} := by
    ext s; rw [mem_cliqueFinset_iff, mem_singleton]
    refine ⟨fun ⟨h, hsc⟩ ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hsc
      have h1 := (spanningSubgraph_triangle_adj huv huw hvw a b).mp (h (by simp) (by simp) hab)
      have h2 := (spanningSubgraph_triangle_adj huv huw hvw a c).mp (h (by simp) (by simp) hac)
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [hsc, card_eq_three.mpr ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩])
      simp only [mem_insert, mem_singleton] at hx ⊢; grind
    · subst hs
      refine ⟨fun x hx y hy hxy ↦ ?_, card_eq_three.mpr ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩⟩
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rw [spanningSubgraph_triangle_adj huv huw hvw]; grind
  have hsum_deg : ∀ k : ℕ, 1 ≤ k → (∑ x : V, (GS.degree x : ℝ) ^ k) = 3 * (2 : ℝ) ^ k :=
    fun k hk ↦ by
      rw [← sum_subset (subset_univ ({u, v, w} : Finset V))
        (fun x _ hx ↦ by rw [hdx x hx, Nat.cast_zero, zero_pow (by omega)]),
        sum_insert (by simp [huv_ne, huw_ne]), sum_insert (by simp [hvw_ne]), sum_singleton,
        hdu, hdv, hdw]; push_cast; ring
  rw [markovGraphExponent_def, hmax, triangleHomDensity_apply, hcl, card_singleton]
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, sum_pair (by decide), starHomDensity_apply, starHomDensity_apply,
    hsum_deg 1 le_rfl, hsum_deg 2 (by decide)]; ring

/-- If a finite graph `G` contains a triangle and its Markov random graph distribution is strongly
Rayleigh, then `β ≤ 0` (`extensions--ergms.tex`, lines 278–282). -/
theorem beta_le_zero_of_isStronglyRayleigh_of_hasTriangle (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (htri : HasTriangle G)
    (hSR : IsStronglyRayleigh (markovGraphProb G params)) : params.β ≤ 0 := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := htri
  have huv_ne : u ≠ v := G.ne_of_adj huv; have huw_ne : u ≠ w := G.ne_of_adj huw
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  let e₁ := mkEdge huv; let e₂ := mkEdge huw; let e₃ := mkEdge hvw
  have hvu : G.Adj v u := G.adj_symm huv
  have he₁ : e₁ = mkEdge hvu := Subtype.ext Sym2.eq_swap
  have h12 : e₁ ≠ e₂ := mkEdge_ne_of_right_ne huv huw hvw_ne
  have h13 : e₁ ≠ e₃ := he₁ ▸ mkEdge_ne_of_right_ne hvu hvw huw_ne
  have h23 : e₂ ≠ e₃ := by
    have hwu := G.adj_symm huw; have hwv := G.adj_symm hvw
    rw [show e₂ = mkEdge hwu from Subtype.ext Sym2.eq_swap,
      show e₃ = mkEdge hwv from Subtype.ext Sym2.eq_swap]
    exact mkEdge_ne_of_right_ne hwu hwv huv_ne
  have hle := markovGraphExponent_add_le_of_isStronglyRayleigh G params hSR (S₀ := {e₁})
    h23 (by simp [h12.symm]) (by simp [h13.symm])
  rw [show (insert e₂ (insert e₃ {e₁}) : Finset G.edgeSet) = {e₁, e₂, e₃} by
        ext; simp [or_left_comm, or_comm],
      show (insert e₂ {e₁} : Finset G.edgeSet) = {e₁, e₂} by ext; simp [or_comm],
      show (insert e₃ {e₁} : Finset G.edgeSet) = {mkEdge hvu, mkEdge hvw} by
        ext; simp [he₁, e₃, or_comm],
      markovGraphExponent_singleton, markovGraphExponent_triangle G params huv huw hvw,
      markovGraphExponent_twoStar G params huv huw hvw_ne,
      markovGraphExponent_twoStar G params hvu hvw huw_ne] at hle
  exact nonpos_of_div_card_pow_nonpos u (n := 3) (by linarith)

/-- **Proposition 4.3** (`\label{prop:neccondition1}`, `extensions--ergms.tex`, lines 278–282;
`\cite{mthesis}`, Theorem 5.6):
If `P` is a strongly Rayleigh Markov random graph on a finite graph `G` with at least one triangle,
then `β ≤ -β_2`. -/
theorem beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (htri : HasTriangle G)
    (hSR : IsStronglyRayleigh (markovGraphProb G params)) : params.β ≤ -params.βStar 2 := by
  have hβ := beta_le_zero_of_isStronglyRayleigh_of_hasTriangle G params htri hSR
  obtain ⟨u, v, w, huv, huw, hvw⟩ := htri
  have hβ2 := beta2_le_zero_of_isStronglyRayleigh_of_hasTwoStar G params
    ⟨u, v, w, G.ne_of_adj hvw, huv, huw⟩ hSR
  linarith

private lemma markovGraphExponent_threeStar (G : SimpleGraph V) (params : MarkovGraphParams)
    {u v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h1 : G.Adj u v₁) (h2 : G.Adj u v₂) (h3 : G.Adj u v₃) :
    markovGraphExponent G params {mkEdge h1, mkEdge h2, mkEdge h3} =
      6 * (params.βStar 1 / (Fintype.card V : ℝ) ^ 2) +
        12 * (params.βStar 2 / (Fintype.card V : ℝ) ^ 3) +
        30 * (params.βStar 3 / (Fintype.card V : ℝ) ^ 4) := by
  let S : Finset G.edgeSet := {mkEdge h1, mkEdge h2, mkEdge h3}; let GS := spanningSubgraph G S
  have hu1 : u ≠ v₁ := G.ne_of_adj h1; have hu2 : u ≠ v₂ := G.ne_of_adj h2
  have hu3 : u ≠ v₃ := G.ne_of_adj h3
  have hdu : GS.degree u = 3 := by
    have hnu : GS.neighborFinset u = {v₁, v₂, v₃} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_threeStar_adj h1 h2 h3, mem_insert,
        mem_insert, mem_singleton]; grind
    rw [SimpleGraph.degree, hnu, card_eq_three.mpr ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩]
  have hdv1 : GS.degree v₁ = 1 := by
    have hnv : GS.neighborFinset v₁ = {u} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_threeStar_adj h1 h2 h3, mem_singleton]; grind
    rw [SimpleGraph.degree, hnv, card_singleton]
  have hdv2 : GS.degree v₂ = 1 := by
    have hnv : GS.neighborFinset v₂ = {u} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_threeStar_adj h1 h2 h3, mem_singleton]; grind
    rw [SimpleGraph.degree, hnv, card_singleton]
  have hdv3 : GS.degree v₃ = 1 := by
    have hnv : GS.neighborFinset v₃ = {u} := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_threeStar_adj h1 h2 h3, mem_singleton]; grind
    rw [SimpleGraph.degree, hnv, card_singleton]
  have hdx : ∀ x : V, x ∉ ({u, v₁, v₂, v₃} : Finset V) → GS.degree x = 0 := fun x hx ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hnx : GS.neighborFinset x = ∅ := by
      ext y; rw [mem_neighborFinset, spanningSubgraph_threeStar_adj h1 h2 h3]
      simp only [notMem_empty, iff_false]; grind
    rw [SimpleGraph.degree, hnx, card_empty]
  have hmax : GS.maxDegree = 3 := by
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_)
      (hdu ▸ GS.degree_le_maxDegree u)
    by_cases hx : x ∈ ({u, v₁, v₂, v₃} : Finset V)
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · rw [hdx x hx]; omega
  have hcl : GS.cliqueFinset 3 = ∅ := by
    ext s; simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]; rintro ⟨hcl, hsc⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hsc
    have h1' := (spanningSubgraph_threeStar_adj h1 h2 h3 a b).mp (hcl (by simp) (by simp) hab)
    have h2' := (spanningSubgraph_threeStar_adj h1 h2 h3 a c).mp (hcl (by simp) (by simp) hac)
    have h3' := (spanningSubgraph_threeStar_adj h1 h2 h3 b c).mp (hcl (by simp) (by simp) hbc)
    grind
  have hsum_deg : ∀ k : ℕ, 1 ≤ k → (∑ x : V, (GS.degree x : ℝ) ^ k) = (3 : ℝ) ^ k + 3 :=
    fun k hk ↦ by
      rw [← sum_subset (subset_univ ({u, v₁, v₂, v₃} : Finset V))
        (fun x _ hx ↦ by rw [hdx x hx, Nat.cast_zero, zero_pow (by omega)]),
        sum_insert (by simp [hu1, hu2, hu3]), sum_insert (by simp [h12, h13]),
        sum_insert (by simp [h23]), sum_singleton, hdu, hdv1, hdv2, hdv3]
      push_cast; rw [one_pow]; ring
  rw [markovGraphExponent_def, hmax, triangleHomDensity_apply, hcl, card_empty]
  have hIcc : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, sum_insert (by decide), sum_pair (by decide),
    starHomDensity_apply, starHomDensity_apply, starHomDensity_apply,
    hsum_deg 1 le_rfl, hsum_deg 2 (by decide), hsum_deg 3 (by decide)]; ring

/-- If a finite graph `G` contains a `3`-star and its Markov random graph distribution is strongly
Rayleigh, then `β_3 ≤ 0` (`extensions--ergms.tex`, lines 284–288). -/
theorem beta3_le_zero_of_isStronglyRayleigh_of_hasThreeStar (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (hstar : HasThreeStar G)
    (hSR : IsStronglyRayleigh (markovGraphProb G params)) : params.βStar 3 ≤ 0 := by
  obtain ⟨u, v₁, v₂, v₃, h12, h13, h23, h1, h2, h3⟩ := hstar
  let e₁ := mkEdge h1; let e₂ := mkEdge h2; let e₃ := mkEdge h3
  have he12 : e₁ ≠ e₂ := mkEdge_ne_of_right_ne h1 h2 h12
  have he13 : e₁ ≠ e₃ := mkEdge_ne_of_right_ne h1 h3 h13
  have he23 : e₂ ≠ e₃ := mkEdge_ne_of_right_ne h2 h3 h23
  have hle := markovGraphExponent_add_le_of_isStronglyRayleigh G params hSR (S₀ := {e₁})
    he23 (by simp [he12.symm]) (by simp [he13.symm])
  rw [show (insert e₂ (insert e₃ {e₁}) : Finset G.edgeSet) = {e₁, e₂, e₃} by
        ext; simp [or_left_comm, or_comm],
      show (insert e₂ {e₁} : Finset G.edgeSet) = {e₁, e₂} by ext; simp [or_comm],
      show (insert e₃ {e₁} : Finset G.edgeSet) = {e₁, e₃} by ext; simp [or_comm],
      markovGraphExponent_singleton, markovGraphExponent_threeStar G params h12 h13 h23 h1 h2 h3,
      markovGraphExponent_twoStar G params h1 h2 h12,
      markovGraphExponent_twoStar G params h1 h3 h13] at hle
  exact nonpos_of_div_card_pow_nonpos u (n := 4) (by linarith)

/-- **Proposition 4.4** (`\label{prop:neccondition2}`, `extensions--ergms.tex`, lines 284–288;
`\cite{mthesis}`, Theorem 5.7):
If `P` is a strongly Rayleigh Markov random graph on a finite graph `G` with at least one
`3`-star, then `β_3 ≤ -(1 / 5) |V(G)| β_2`. -/
theorem beta3_le_neg_one_fifth_card_mul_beta2_of_isStronglyRayleigh_of_hasThreeStar
    (G : SimpleGraph V) [DecidableRel G.Adj] (params : MarkovGraphParams)
    (hstar : HasThreeStar G) (hSR : IsStronglyRayleigh (markovGraphProb G params)) :
    params.βStar 3 ≤ -(1 / 5 : ℝ) * (Fintype.card V : ℝ) * params.βStar 2 := by
  have hβ3 := beta3_le_zero_of_isStronglyRayleigh_of_hasThreeStar G params hstar hSR
  obtain ⟨u, v₁, v₂, _, h12, _, _, h1, h2, _⟩ := hstar
  have hβ2 := beta2_le_zero_of_isStronglyRayleigh_of_hasTwoStar G params
    ⟨u, v₁, v₂, h12, h1, h2⟩ hSR
  have hcard : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

end HigherOrderNecessaryConditions

end Papers.arxiv_2404_09680
