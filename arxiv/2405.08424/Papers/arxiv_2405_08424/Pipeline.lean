module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v1), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2405_08424.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Probabilistic Objectives, Greedy Derandomization, Iterative Rounding, and Sampling Guarantees

Foundational pipeline theory for unsupervised learning for combinatorial optimization (UL4CO):

1. **Expectations are all you need & good probabilistic objectives**: differentiability and
   entry-wise concavity of Bernoulli and categorical expectations (`differentiable_bernoulliExp`,
   `bernoulliExp_eq_update_combination`, `isEntrywiseConcave_bernoulliExp`,
   `differentiable_catExp`, `catExp_eq_update_combination`, `isEntrywiseConcaveNonbin_catExp`),
   together with penalized tight upper-bound objectives (`penalizedProbObj`,
   `penalizedProbObjNonbin`) and minimizer preservation (`bernoulliExp_tightUB_min_eq`,
   `penalizedProbObj_min_eq_feasible_min`, `catExp_tightUB_min_eq`,
   `penalizedProbObjNonbin_min_eq_feasible_min`).
2. **Goodness of greedy derandomization**: finite termination of greedy derandomization from any
   continuous initialization to a discrete greedy local minimum with non-increasing objective value
   in both binary (`exists_greedyDer_reach_discrete_localMin`) and non-binary
   (`exists_greedyDerNonbin_reach_discrete_localMin`) settings.
3. **Iterative rounding**: deterministic coordinatewise rounding (`iterRoundCoord`, `iterRoundList`,
   `iterRoundNonbinCoord`, `iterRoundNonbinList`), feasibility and objective quality guarantees
   (`wang_entrywise_concave_quality_guarantee`,
   `wang_entrywise_concave_quality_guarantee_nonbin`), and a counterexample to strict inequality
   (`not_strict_lt_wang_entrywise_concave`).
4. **Random sampling quality guarantees**: counterexamples (`egn_orig_counterexample_binary`,
   `egn_orig_counterexample_nonbin`) and sharp Markov-inequality guarantees
   (`egn_quality_guarantee`, `egn_quality_guarantee_nonbin`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `differentiable_bernoulliExp`,
  `bernoulliExp_eq_update_combination`,
  `isEntrywiseConcave_bernoulliExp`, `penalizedProbObj`,
  `differentiable_penalizedProbObj`,
  `isEntrywiseConcave_penalizedProbObj`,
  `penalizedProbObj_ge_expected_penalized`,
  `bernoulliExp_tightUB_min_eq`,
  `penalizedProbObj_min_eq_feasible_min`,
  `penalizedProbObj_min_eq_feasible_min_of_tightUB`: binary expectations,
  penalized objectives, and minimizer preservation.
- `differentiable_catExp`, `catExp_eq_update_combination`,
  `isEntrywiseConcaveNonbin_catExp`, `penalizedProbObjNonbin`,
  `differentiable_penalizedProbObjNonbin`,
  `isEntrywiseConcaveNonbin_penalizedProbObjNonbin`,
  `penalizedProbObjNonbin_ge_expected_penalized`,
  `catExp_tightUB_min_eq`,
  `penalizedProbObjNonbin_min_eq_feasible_min`,
  `penalizedProbObjNonbin_min_eq_feasible_min_of_tightUB`: non-binary categorical
  counterparts.
- `exists_greedyDer_reach_discrete_localMin`,
  `exists_greedyDerNonbin_reach_discrete_localMin`: termination and optimality of
  binary and non-binary greedy derandomization.
- `iterRoundCoord`, `iterRoundList`,
  `iterRoundNonbinCoord`, `iterRoundNonbinList`,
  `wang_entrywise_concave_quality_guarantee`,
  `wang_entrywise_concave_quality_guarantee_nonbin`,
  `not_strict_lt_wang_entrywise_concave`: deterministic iterative rounding
  algorithms, guarantees, and boundary counterexample.
- `egn_orig_counterexample_binary`,
  `egn_orig_counterexample_nonbin`,
  `egn_quality_guarantee`, `egn_quality_guarantee_nonbin`:
  random sampling counterexamples and repaired Markov-inequality guarantees.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v1`:

- `040anlys.tex`: `differentiable_bernoulliExp`,
  `isEntrywiseConcave_bernoulliExp`, `penalizedProbObj`, `penalizedProbObj_ge_expected_penalized`,
  `bernoulliExp_tightUB_min_eq`, `penalizedProbObj_min_eq_feasible_min`,
  `exists_greedyDer_reach_discrete_localMin`.
- `A01proof.tex`: proofs of `\label{thm:concave_exp_prob}` and
  `\label{thm:greedy_like_der_good}`.
- `A02bkgrd.tex`:
  `egn_orig_counterexample_binary`, `not_strict_lt_wang_entrywise_concave`,
  `wang_entrywise_concave_quality_guarantee`.
- `A07theor.tex`: non-binary expectations, greedy
  derandomization, random sampling, and iterative rounding results.

## Formalization Notes

1. **Strict inequality in iterative rounding (`A02bkgrd.tex`)**: the background statement asserts
   $f(p_{\mathrm{final}}) < \tilde{f}(p_{\mathrm{init}})$, which fails when $p_{\mathrm{init}}$ is
   already a feasible discrete configuration with
   $f(X_{\mathrm{init}}) = \tilde{f}(p_{\mathrm{init}})$ (refuted in
   `not_strict_lt_wang_entrywise_concave` and already written as $\le$ in `A07theor.tex`).
2. **Hypotheses in random sampling quality guarantees (`A02bkgrd.tex`; `A07theor.tex`)**:
   assuming only $\tilde{f}(p) < \beta$ and $(1 - t)\varepsilon < \beta$ does not imply
   $\tilde{f}(p) \le (1 - t)\varepsilon$, and even $\tilde{f}(p) \le (1 - t)\varepsilon$ does not
   suffice when $\varepsilon > \beta$ (refuted in `egn_orig_counterexample_binary` and
   `egn_orig_counterexample_nonbin`); adding $\varepsilon \le \beta$ and
   $\tilde{f}(p) \le (1 - t)\varepsilon$ yields the Markov-inequality bounds
   `egn_quality_guarantee` and `egn_quality_guarantee_nonbin`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

/-! ### Expectations Are All You Need & Good Probabilistic Objectives -/

section ProbabilisticObjectives

private lemma differentiable_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every discrete function $g : (V \to \mathrm{Bool}) \to \mathbb{R}$ has a differentiable
independent Bernoulli expectation $\tilde{g}(p) = \mathbb{E}_{X \sim p}[g(X)]$. -/
theorem differentiable_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) :
    Differentiable ℝ (bernoulliExp g) := by
  have hfun : bernoulliExp g =
      fun p : V → ℝ ↦ ∑ X : V → Bool, (∏ v : V, if X v then p v else 1 - p v) * g X := by
    ext p; simp only [bernoulliExp_def, bernoulliProb_eq_prod]
  rw [hfun]
  refine differentiable_finset_sum Finset.univ _ fun X _ ↦ ?_
  refine (differentiable_finset_prod Finset.univ _ fun v _ ↦ ?_).mul_const (g X)
  have hcoord : Differentiable ℝ (fun p : V → ℝ ↦ p v) := differentiable_pi.mp differentiable_id v
  cases X v
  · simpa using (differentiable_const (1 : ℝ)).sub hcoord
  · simpa using hcoord

/-- Affine decomposition of `bernoulliExp g p` along coordinate $i \in V$:
$\mathbb{E}_{X \sim p}[g(X)] = p_i \mathbb{E}_{X \sim \mathrm{der}(i, \mathrm{true}; p)}[g(X)] +
(1 - p_i) \mathbb{E}_{X \sim \mathrm{der}(i, \mathrm{false}; p)}[g(X)]$. -/
lemma bernoulliExp_eq_update_combination {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) (i : V) :
    bernoulliExp g p =
      p i * bernoulliExp g (localDer i true p) +
        (1 - p i) * bernoulliExp g (localDer i false p) := by
  simp only [bernoulliExp_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [localDer_def, localDer_def, bernoulliProb_update_bool, bernoulliProb_update_bool,
    bernoulliProb_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  cases X i <;> simp <;> ring

/-- Every independent Bernoulli expectation `bernoulliExp g` is entry-wise concave. -/
theorem isEntrywiseConcave_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) :
    IsEntrywiseConcave (bernoulliExp g) := by
  rw [isEntrywiseConcave_def]
  intro p _ i
  rw [bernoulliExp_eq_update_combination g p i]

/-- Penalized binary probabilistic objective
$\tilde{f}(p) := \mathbb{E}_{X \sim p}[\hat{f}_1(X)] + \beta \mathbb{E}_{X \sim p}[\hat{f}_2(X)]$.
-/
def penalizedProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) (β : ℝ) (p : V → ℝ) : ℝ :=
  bernoulliExp hatf1 p + β * bernoulliExp hatf2 p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.penalizedProbObj`. -/
lemma penalizedProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) (β : ℝ) (p : V → ℝ) :
    penalizedProbObj hatf1 hatf2 β p = bernoulliExp hatf1 p + β * bernoulliExp hatf2 p := rfl

/-- Evaluating `penalizedProbObj` on the $\{0, 1\}$-indicator of $Y$ returns
$\hat{f}_1(Y) + \beta \hat{f}_2(Y)$. -/
lemma penalizedProbObj_boolIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) (β : ℝ) (Y : V → Bool) :
    penalizedProbObj hatf1 hatf2 β (fun v ↦ if Y v then 1 else 0) =
      hatf1 Y + β * hatf2 Y := by
  rw [penalizedProbObj_def, bernoulliExp_boolIndicator, bernoulliExp_boolIndicator]

/-- Differentiability of `penalizedProbObj hatf1 hatf2 β` on $V \to \mathbb{R}$. -/
theorem differentiable_penalizedProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) (β : ℝ) :
    Differentiable ℝ (penalizedProbObj hatf1 hatf2 β) := by
  have hfun : penalizedProbObj hatf1 hatf2 β =
      fun p ↦ bernoulliExp hatf1 p + β * bernoulliExp hatf2 p :=
    funext fun p ↦ penalizedProbObj_def hatf1 hatf2 β p
  rw [hfun]
  exact (differentiable_bernoulliExp hatf1).add ((differentiable_bernoulliExp hatf2).const_mul β)

/-- Entry-wise concavity of `penalizedProbObj hatf1 hatf2 β` for any $\beta \ge 0$. -/
theorem isEntrywiseConcave_penalizedProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcave (penalizedProbObj hatf1 hatf2 β) := by
  rw [isEntrywiseConcave_def]
  intro p hp i
  have hcomb := ((isEntrywiseConcave_bernoulliExp hatf1).add
    ((isEntrywiseConcave_bernoulliExp hatf2).smul_nonneg hβ)) p hp i
  simpa only [penalizedProbObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb

/-- For $\beta \ge 0$ and pointwise upper bounds $\hat{f}_1 \ge f$ and
$\hat{f}_2 \ge \mathbb{1}[\cdot \notin \mathcal{C}]$, `penalizedProbObj hatf1 hatf2 β p`
upper-bounds $\mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$
for every $p \in [0, 1]^V$. -/
theorem penalizedProbObj_ge_expected_penalized {V : Type*} [Fintype V] [DecidableEq V]
    {f hatf1 hatf2 : (V → Bool) → ℝ} {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hβ : 0 ≤ β) (hf1 : ∀ X, f X ≤ hatf1 X)
    (hf2 : ∀ X, (if X ∉ C then (1 : ℝ) else 0) ≤ hatf2 X)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliExp f p + β * bernoulliEventProb (fun X ↦ X ∉ C) p ≤
      penalizedProbObj hatf1 hatf2 β p := by
  rw [penalizedProbObj_def, bernoulliEventProb_eq_bernoulliExp]
  exact add_le_add (bernoulliExp_mono hf1 hp)
    (mul_le_mul_of_nonneg_left (bernoulliExp_mono hf2 hp) hβ)

/-- If $\hat{g}$ is a tight upper bound of $g : (V \to \mathrm{Bool}) \to \mathbb{R}$, then
$\mathbb{E}_{X \sim p}[\hat{g}(X)]$ attains its minimum over $p \in [0, 1]^V$ at
$\mathrm{configMinVal}\,g$, and its discrete minimizers coincide with the $\{0, 1\}$-indicators of
$\mathrm{configArgMin}\,g$. -/
theorem bernoulliExp_tightUB_min_eq {V : Type*} [Fintype V] [DecidableEq V]
    {g ghat : (V → Bool) → ℝ} (hg : IsTightUB g ghat) :
    IsLeast (bernoulliExp ghat '' {p | ∀ v, p v ∈ Set.Icc 0 1}) (configMinVal g) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧ bernoulliExp ghat p = configMinVal g) ↔
          ∃ X ∈ configArgMin g, p = fun v ↦ if X v then 1 else 0 := by
  refine ⟨⟨?_, ?_⟩, fun p ↦ ?_⟩
  · obtain ⟨X₀, hX₀⟩ := exists_eq_configMinVal g
    have hX₀_hat : ghat X₀ = configMinVal g := by
      have hmem : X₀ ∈ configArgMin ghat := hg.2.2 ▸ (mem_configArgMin_iff.mpr hX₀)
      rwa [mem_configArgMin_iff, hg.2.1] at hmem
    refine ⟨fun v ↦ if X₀ v then 1 else 0, fun v ↦ by cases hXv : X₀ v <;> simp [hXv], ?_⟩
    rw [bernoulliExp_boolIndicator, hX₀_hat]
  · rintro _ ⟨p, hp, rfl⟩
    exact bernoulliExp_tightUB_ge hg hp
  · constructor
    · rintro ⟨hp_disc, hp_min⟩
      obtain ⟨X, rfl⟩ := (isDiscreteProb_iff_exists_bool p).mp hp_disc
      rw [bernoulliExp_boolIndicator] at hp_min
      exact ⟨X, by rwa [← hg.2.2, mem_configArgMin_iff, hg.2.1], rfl⟩
    · rintro ⟨X, hX, rfl⟩
      rw [← hg.2.2, mem_configArgMin_iff, hg.2.1] at hX
      exact ⟨(isDiscreteProb_iff_exists_bool _).mpr ⟨X, rfl⟩,
        by rw [bernoulliExp_boolIndicator, hX]⟩

private lemma finite_csInf_mem {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) : sInf s ∈ s := by
  classical
  have hF : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  obtain ⟨m, hmF, hm_le⟩ := Finset.exists_min_image hfin.toFinset id hF
  have h_eq : sInf s = m := le_antisymm
    (csInf_le hfin.bddBelow (hfin.mem_toFinset.mp hmF))
    (le_csInf hne fun y hy ↦ hm_le y (hfin.mem_toFinset.mpr hy))
  rw [h_eq]
  exact hfin.mem_toFinset.mp hmF

private lemma penalized_configMinVal_and_argMin {α : Type*} [Fintype α] [Nonempty α]
    {f hatf1 hatf2 : α → ℝ} {C : Set α} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hC : C.Nonempty)
    (hf1_ub : ∀ X, f X ≤ hatf1 X)
    (hf1_min : sInf (hatf1 '' C) = sInf (f '' C))
    (hf1_argmin : {X ∈ C | hatf1 X = sInf (hatf1 '' C)} = {X ∈ C | f X = sInf (f '' C)})
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    configMinVal (fun X ↦ hatf1 X + β * hatf2 X) = sInf (f '' C) ∧
      configArgMin (fun X ↦ hatf1 X + β * hatf2 X) = {X ∈ C | f X = sInf (f '' C)} := by
  set m : ℝ := sInf (f '' C)
  have hfin_f : (f '' C).Finite := Set.toFinite (f '' C)
  have hfin_hat : (hatf1 '' C).Finite := Set.toFinite (hatf1 '' C)
  obtain ⟨X₀, hX₀, hfX₀⟩ := finite_csInf_mem hfin_f (hC.image f)
  change f X₀ = m at hfX₀
  obtain ⟨h2_out, h2_in⟩ := (isTightUB_indicator_iff hC hatf2).mp hf2
  have hm_lt_β : m < β := hfX₀ ▸ hβ X₀ hX₀
  have hβ_nonneg : 0 ≤ β := le_trans (hf_nonneg X₀) (le_of_lt (hβ X₀ hX₀))
  let gpen : α → ℝ := fun X ↦ hatf1 X + β * hatf2 X
  have hgpen_min : configMinVal gpen = m := by
    refine le_antisymm ?_ ?_
    · have hX₀_hat : hatf1 X₀ = m := by
        have hmem : X₀ ∈ {X ∈ C | f X = m} := ⟨hX₀, hfX₀⟩
        rw [← hf1_argmin, Set.mem_ofPred_eq, hf1_min] at hmem
        exact hmem.2
      calc
        configMinVal gpen ≤ gpen X₀ := configMinVal_le gpen X₀
        _ = m := by simp [gpen, hX₀_hat, h2_in X₀ hX₀]
    · rw [le_configMinVal_iff]
      intro X
      by_cases hX : X ∈ C
      · have hm_le : m ≤ hatf1 X :=
          hf1_min ▸ csInf_le hfin_hat.bddBelow (Set.mem_image_of_mem hatf1 hX)
        simpa [gpen, h2_in X hX] using hm_le
      · have h1 : 0 ≤ hatf1 X := le_trans (hf_nonneg X) (hf1_ub X)
        have h2 : β ≤ β * hatf2 X := by
          simpa using mul_le_mul_of_nonneg_left (h2_out X hX) hβ_nonneg
        dsimp [gpen]; linarith
  refine ⟨hgpen_min, ?_⟩
  ext X
  rw [mem_configArgMin_iff, hgpen_min]
  by_cases hX : X ∈ C
  · have hiff : hatf1 X = m ↔ f X = m := by
      simpa [hX, hf1_min] using Set.ext_iff.mp hf1_argmin X
    simpa [gpen, h2_in X hX, hX] using hiff
  · have h1 : 0 ≤ hatf1 X := le_trans (hf_nonneg X) (hf1_ub X)
    have h2 : β ≤ β * hatf2 X := by
      simpa using mul_le_mul_of_nonneg_left (h2_out X hX) hβ_nonneg
    have hne : hatf1 X + β * hatf2 X ≠ m := by linarith
    simp [hX, hne]

private lemma tightUB_on_of_tightUB {α : Type*} [Fintype α] [Nonempty α]
    {f hatf1 : α → ℝ} {C : Set α} (hinter : (configArgMin f ∩ C).Nonempty)
    (hf1 : IsTightUB f hatf1) :
    sInf (hatf1 '' C) = sInf (f '' C) ∧
      {X ∈ C | hatf1 X = sInf (hatf1 '' C)} = {X ∈ C | f X = sInf (f '' C)} := by
  obtain ⟨X₀, hX₀_min, hX₀_C⟩ := hinter
  have hC : C.Nonempty := ⟨X₀, hX₀_C⟩
  have hfin_f : (f '' C).Finite := Set.toFinite (f '' C)
  have hfin_hat : (hatf1 '' C).Finite := Set.toFinite (hatf1 '' C)
  have hmin_f : sInf (f '' C) = configMinVal f := le_antisymm
    (mem_configArgMin_iff.mp hX₀_min ▸ csInf_le hfin_f.bddBelow (Set.mem_image_of_mem f hX₀_C))
    ((le_csInf_iff hfin_f.bddBelow (hC.image f)).mpr fun _ ⟨X, _, hX⟩ ↦ hX ▸ configMinVal_le f X)
  have hmin_hat : sInf (hatf1 '' C) = configMinVal f := by
    have hX₀_hat : hatf1 X₀ = configMinVal f := by
      have hmem : X₀ ∈ configArgMin hatf1 := hf1.2.2 ▸ hX₀_min
      rwa [mem_configArgMin_iff, hf1.2.1] at hmem
    exact le_antisymm
      (hX₀_hat ▸ csInf_le hfin_hat.bddBelow (Set.mem_image_of_mem hatf1 hX₀_C))
      ((le_csInf_iff hfin_hat.bddBelow (hC.image hatf1)).mpr fun _ ⟨X, _, hX⟩ ↦
        hX ▸ hf1.2.1 ▸ configMinVal_le hatf1 X)
  refine ⟨hmin_hat.trans hmin_f.symm, ?_⟩
  ext X
  simp only [Set.mem_ofPred_eq, hmin_hat, hmin_f]
  have harg := Set.ext_iff.mp hf1.2.2 X
  simp only [mem_configArgMin_iff, hf1.2.1] at harg
  exact and_congr_right fun _ ↦ harg

private lemma penalizedProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (hatf1 hatf2 : (V → Bool) → ℝ) (β : ℝ) (p : V → ℝ) :
    penalizedProbObj hatf1 hatf2 β p = bernoulliExp (fun X ↦ hatf1 X + β * hatf2 X) p := by
  rw [penalizedProbObj_def, ← bernoulliExp_smul β hatf2 p, ← bernoulliExp_add]; rfl

/-- If $f \ge 0$, $\mathcal{C}$ is nonempty, $\hat{f}_1$ is a tight upper bound of $f$ on
$\mathcal{C}$ with $\hat{f}_1 \ge f$ everywhere, $\hat{f}_2$ is a tight upper bound of
$\mathbb{1}[\cdot \notin \mathcal{C}]$, and $\beta > f(X)$ for all $X \in \mathcal{C}$, then
`penalizedProbObj hatf1 hatf2 β` attains its minimum over $[0, 1]^V$ at the constrained minimum
$\inf_{X \in \mathcal{C}} f(X)$, and its discrete minimizers are precisely the constrained
minimizers $\{X \in \mathcal{C} \mid f(X) = \inf_{Y \in \mathcal{C}} f(Y)\}$. -/
theorem penalizedProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    {f hatf1 hatf2 : (V → Bool) → ℝ} {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hC : C.Nonempty)
    (hf1_ub : ∀ X, f X ≤ hatf1 X)
    (hf1_min : sInf (hatf1 '' C) = sInf (f '' C))
    (hf1_argmin : {X ∈ C | hatf1 X = sInf (hatf1 '' C)} = {X ∈ C | f X = sInf (f '' C)})
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObj hatf1 hatf2 β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
      (sInf (f '' C)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧ penalizedProbObj hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun v ↦ if X v then 1 else 0 := by
  obtain ⟨hmin, harg⟩ :=
    penalized_configMinVal_and_argMin hf_nonneg hC hf1_ub hf1_min hf1_argmin hf2 hβ
  have hmain := bernoulliExp_tightUB_min_eq (isTightUB_self (fun X ↦ hatf1 X + β * hatf2 X))
  simp_rw [← penalizedProbObj_eq_bernoulliExp, hmin, harg] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  rw [hmain.2 p]
  simp [and_assoc]

/-- Specialization of `penalizedProbObj_min_eq_feasible_min` when $\hat{f}_1$ is a global tight
upper bound of $f$ (`IsTightUB f hatf1`) whose global minimizer set intersects $\mathcal{C}$
(in particular when $\mathcal{C} = \mathrm{Set.univ}$). -/
theorem penalizedProbObj_min_eq_feasible_min_of_tightUB {V : Type*} [Fintype V] [DecidableEq V]
    {f hatf1 hatf2 : (V → Bool) → ℝ} {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hinter : (configArgMin f ∩ C).Nonempty)
    (hf1 : IsTightUB f hatf1)
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObj hatf1 hatf2 β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
      (sInf (f '' C)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧ penalizedProbObj hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun v ↦ if X v then 1 else 0 := by
  obtain ⟨X₀, hX₀_min, hX₀_C⟩ := hinter
  obtain ⟨hmin_on, harg_on⟩ := tightUB_on_of_tightUB ⟨X₀, hX₀_min, hX₀_C⟩ hf1
  exact penalizedProbObj_min_eq_feasible_min hf_nonneg ⟨X₀, hX₀_C⟩ hf1.1 hmin_on harg_on hf2 hβ

/-- Specialization of `penalizedProbObj_min_eq_feasible_min` when $\hat{f}_1$ agrees with $f$
on $\mathcal{C}$ (in particular when $\hat{f}_1 = f$). -/
theorem penalizedProbObj_min_eq_feasible_min_of_eqOn {V : Type*} [Fintype V] [DecidableEq V]
    {f hatf1 hatf2 : (V → Bool) → ℝ} {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hC : C.Nonempty)
    (hf1_ub : ∀ X, f X ≤ hatf1 X) (hf1_eq : ∀ X ∈ C, hatf1 X = f X)
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObj hatf1 hatf2 β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
      (sInf (f '' C)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧ penalizedProbObj hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun v ↦ if X v then 1 else 0 := by
  have himg : hatf1 '' C = f '' C := Set.image_congr hf1_eq
  refine penalizedProbObj_min_eq_feasible_min hf_nonneg hC hf1_ub (congr_arg sInf himg)
    ?_ hf2 hβ
  ext X
  simp only [Set.mem_ofPred_eq, himg]
  exact and_congr_right fun hX ↦ by rw [hf1_eq X hX]

/-! ### Non-Binary Categorical Expectations and Penalized Objectives -/

/-- Every discrete non-binary function $g : (V \to \mathrm{Fin}\,c) \to \mathbb{R}$ has a
differentiable independent categorical expectation $\tilde{g}(p) = \mathbb{E}_{X \sim p}[g(X)]$. -/
theorem differentiable_catExp {V : Type*} [Fintype V] {c : ℕ}
    (g : (V → Fin c) → ℝ) :
    Differentiable ℝ (catExp g) := by
  classical
  have hfun : catExp g =
      fun p : V → Fin c → ℝ ↦ ∑ X : V → Fin c, (∏ v : V, p v (X v)) * g X := by
    ext p; simp only [catExp_eq_sum, catProb_def]
  rw [hfun]
  refine differentiable_finset_sum Finset.univ _ fun X _ ↦ ?_
  refine (differentiable_finset_prod Finset.univ _ fun v _ ↦ ?_).mul_const (g X)
  exact differentiable_pi.mp (differentiable_pi.mp differentiable_id v) (X v)

/-- Coordinatewise decomposition of `catExp g p` along node $i \in V$:
$\mathbb{E}_{X \sim p}[g(X)] = \sum_{r \in \mathrm{Fin}\,c} p_{i, r}
\mathbb{E}_{X \sim \mathrm{der}(i, r; p)}[g(X)]$. -/
lemma catExp_eq_update_combination {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) (i : V) :
    catExp g p = ∑ r : Fin c, p i r * catExp g (localDerNonbin i r p) := by
  simp only [catExp_eq_sum, catProb_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ p v (X v)) (Finset.mem_univ i)]
  have hterm : ∀ r : Fin c,
      p i r * ((∏ v : V, localDerNonbin i r p v (X v)) * g X) =
        (if X i = r then p i r * (∏ v ∈ Finset.univ.erase i, p v (X v)) * g X else 0) := by
    intro r
    rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ localDerNonbin i r p v (X v))
      (Finset.mem_univ i)]
    have hrest : (∏ v ∈ Finset.univ.erase i, localDerNonbin i r p v (X v)) =
        ∏ v ∈ Finset.univ.erase i, p v (X v) :=
      Finset.prod_congr rfl fun v hv ↦
        congr_fun (localDerNonbin_ne i r p (Finset.ne_of_mem_erase hv)) (X v)
    rw [hrest]
    by_cases hXi : X i = r
    · subst hXi; simp [localDerNonbin_self_self]; ring
    · simp [hXi, localDerNonbin_self_ne i r p hXi]
  simp_rw [hterm]
  simp [mul_assoc]

/-- Every independent categorical expectation `catExp g` is entry-wise concave. -/
theorem isEntrywiseConcaveNonbin_catExp {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (g : (V → Fin c) → ℝ) :
    IsEntrywiseConcaveNonbin (catExp g) := by
  rw [isEntrywiseConcaveNonbin_def]
  intro p _ i
  rw [catExp_eq_update_combination g p i]

/-- Penalized non-binary probabilistic objective
$\tilde{f}(p) := \mathbb{E}_{X \sim p}[\hat{f}_1(X)] + \beta \mathbb{E}_{X \sim p}[\hat{f}_2(X)]$.
-/
noncomputable def penalizedProbObjNonbin {V : Type*} [Fintype V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) (β : ℝ) (p : V → Fin c → ℝ) : ℝ :=
  catExp hatf1 p + β * catExp hatf2 p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.penalizedProbObjNonbin`. -/
lemma penalizedProbObjNonbin_def {V : Type*} [Fintype V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) (β : ℝ) (p : V → Fin c → ℝ) :
    penalizedProbObjNonbin hatf1 hatf2 β p = catExp hatf1 p + β * catExp hatf2 p := rfl

/-- Evaluating `penalizedProbObjNonbin` on the one-hot indicator of $Y : V \to \mathrm{Fin}\,c$
returns $\hat{f}_1(Y) + \beta \hat{f}_2(Y)$. -/
lemma penalizedProbObjNonbin_indicator {V : Type*} [Fintype V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) (β : ℝ) (Y : V → Fin c) :
    penalizedProbObjNonbin hatf1 hatf2 β (fun v r ↦ if r = Y v then 1 else 0) =
      hatf1 Y + β * hatf2 Y := by
  rw [penalizedProbObjNonbin_def, catExp_indicator, catExp_indicator]

/-- Differentiability of `penalizedProbObjNonbin hatf1 hatf2 β`. -/
theorem differentiable_penalizedProbObjNonbin {V : Type*} [Fintype V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) (β : ℝ) :
    Differentiable ℝ (penalizedProbObjNonbin hatf1 hatf2 β) := by
  have hfun : penalizedProbObjNonbin hatf1 hatf2 β =
      fun p ↦ catExp hatf1 p + β * catExp hatf2 p :=
    funext fun p ↦ penalizedProbObjNonbin_def hatf1 hatf2 β p
  rw [hfun]
  exact (differentiable_catExp hatf1).add ((differentiable_catExp hatf2).const_mul β)

/-- Entry-wise concavity of `penalizedProbObjNonbin hatf1 hatf2 β` for any $\beta \ge 0$. -/
theorem isEntrywiseConcaveNonbin_penalizedProbObjNonbin
    {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcaveNonbin (penalizedProbObjNonbin hatf1 hatf2 β) := by
  rw [isEntrywiseConcaveNonbin_def]
  intro p hp i
  have hcomb := ((isEntrywiseConcaveNonbin_catExp hatf1).add
    ((isEntrywiseConcaveNonbin_catExp hatf2).smul_nonneg hβ)) p hp i
  simpa only [penalizedProbObjNonbin_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb

/-- For $\beta \ge 0$ and pointwise upper bounds $\hat{f}_1 \ge f$ and
$\hat{f}_2 \ge \mathbb{1}[\cdot \notin \mathcal{C}]$, `penalizedProbObjNonbin hatf1 hatf2 β p`
upper-bounds $\mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$ for
every row-stochastic $p$. -/
theorem penalizedProbObjNonbin_ge_expected_penalized
    {V : Type*} [Fintype V] {c : ℕ}
    {f hatf1 hatf2 : (V → Fin c) → ℝ} {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hβ : 0 ≤ β) (hf1 : ∀ X, f X ≤ hatf1 X)
    (hf2 : ∀ X, (if X ∉ C then (1 : ℝ) else 0) ≤ hatf2 X)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp f p + β * catEventProb (fun X ↦ X ∉ C) p ≤
      penalizedProbObjNonbin hatf1 hatf2 β p := by
  rw [penalizedProbObjNonbin_def, catEventProb_eq_catExp]
  exact add_le_add (catExp_mono hf1 hp) (mul_le_mul_of_nonneg_left (catExp_mono hf2 hp) hβ)

/-- If $\hat{g}$ is a tight upper bound of $g : (V \to \mathrm{Fin}\,c) \to \mathbb{R}$, then
$\mathbb{E}_{X \sim p}[\hat{g}(X)]$ attains its minimum over row-stochastic tables $p$ at
$\mathrm{configMinVal}\,g$, and its discrete minimizers coincide with the one-hot indicators of
$\mathrm{configArgMin}\,g$. -/
theorem catExp_tightUB_min_eq {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    [Nonempty (V → Fin c)]
    {g ghat : (V → Fin c) → ℝ} (hg : IsTightUB g ghat) :
    IsLeast (catExp ghat '' {p | isRowStochastic p}) (configMinVal g) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧ catExp ghat p = configMinVal g) ↔
          ∃ X ∈ configArgMin g, p = fun i r ↦ if r = X i then 1 else 0 := by
  refine ⟨⟨?_, ?_⟩, fun p ↦ ?_⟩
  · obtain ⟨X₀, hX₀⟩ := exists_eq_configMinVal g
    have hX₀_hat : ghat X₀ = configMinVal g := by
      have hmem : X₀ ∈ configArgMin ghat := hg.2.2 ▸ (mem_configArgMin_iff.mpr hX₀)
      rwa [mem_configArgMin_iff, hg.2.1] at hmem
    let p₀ : V → Fin c → ℝ := fun i r ↦ if r = X₀ i then 1 else 0
    have hp₀_disc : IsDiscreteProbNonbin p₀ :=
      (isDiscreteProbNonbin_iff_exists_fun p₀).mpr ⟨X₀, rfl⟩
    refine ⟨p₀, hp₀_disc.isRowStochastic, ?_⟩
    rw [catExp_indicator, hX₀_hat]
  · rintro _ ⟨p, hp, rfl⟩
    exact catExp_tightUB_ge hg hp
  · constructor
    · rintro ⟨hp_disc, hp_min⟩
      obtain ⟨X, rfl⟩ := (isDiscreteProbNonbin_iff_exists_fun p).mp hp_disc
      rw [catExp_indicator] at hp_min
      exact ⟨X, by rwa [← hg.2.2, mem_configArgMin_iff, hg.2.1], rfl⟩
    · rintro ⟨X, hX, rfl⟩
      rw [← hg.2.2, mem_configArgMin_iff, hg.2.1] at hX
      exact ⟨(isDiscreteProbNonbin_iff_exists_fun _).mpr ⟨X, rfl⟩,
        by rw [catExp_indicator, hX]⟩

private lemma penalizedProbObjNonbin_eq_catExp {V : Type*} [Fintype V] {c : ℕ}
    (hatf1 hatf2 : (V → Fin c) → ℝ) (β : ℝ) (p : V → Fin c → ℝ) :
    penalizedProbObjNonbin hatf1 hatf2 β p = catExp (fun X ↦ hatf1 X + β * hatf2 X) p := by
  rw [penalizedProbObjNonbin_def, ← catExp_smul β hatf2 p, ← catExp_add]; rfl

/-- Non-binary counterpart of `penalizedProbObj_min_eq_feasible_min`. -/
theorem penalizedProbObjNonbin_min_eq_feasible_min
    {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} [Nonempty (V → Fin c)]
    {f hatf1 hatf2 : (V → Fin c) → ℝ} {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hC : C.Nonempty)
    (hf1_ub : ∀ X, f X ≤ hatf1 X)
    (hf1_min : sInf (hatf1 '' C) = sInf (f '' C))
    (hf1_argmin : {X ∈ C | hatf1 X = sInf (hatf1 '' C)} = {X ∈ C | f X = sInf (f '' C)})
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObjNonbin hatf1 hatf2 β '' {p | isRowStochastic p})
      (sInf (f '' C)) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧ penalizedProbObjNonbin hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun i r ↦ if r = X i then 1 else 0 := by
  obtain ⟨hmin, harg⟩ :=
    penalized_configMinVal_and_argMin hf_nonneg hC hf1_ub hf1_min hf1_argmin hf2 hβ
  have hmain := catExp_tightUB_min_eq (isTightUB_self (fun X ↦ hatf1 X + β * hatf2 X))
  simp_rw [← penalizedProbObjNonbin_eq_catExp, hmin, harg] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  rw [hmain.2 p]
  simp [and_assoc]

/-- Non-binary counterpart of `penalizedProbObj_min_eq_feasible_min_of_tightUB`. -/
theorem penalizedProbObjNonbin_min_eq_feasible_min_of_tightUB
    {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} [Nonempty (V → Fin c)]
    {f hatf1 hatf2 : (V → Fin c) → ℝ} {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hinter : (configArgMin f ∩ C).Nonempty)
    (hf1 : IsTightUB f hatf1)
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObjNonbin hatf1 hatf2 β '' {p | isRowStochastic p})
      (sInf (f '' C)) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧ penalizedProbObjNonbin hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun i r ↦ if r = X i then 1 else 0 := by
  obtain ⟨X₀, hX₀_min, hX₀_C⟩ := hinter
  obtain ⟨hmin_on, harg_on⟩ := tightUB_on_of_tightUB ⟨X₀, hX₀_min, hX₀_C⟩ hf1
  exact penalizedProbObjNonbin_min_eq_feasible_min
    hf_nonneg ⟨X₀, hX₀_C⟩ hf1.1 hmin_on harg_on hf2 hβ

/-- Non-binary counterpart of `penalizedProbObj_min_eq_feasible_min_of_eqOn`. -/
theorem penalizedProbObjNonbin_min_eq_feasible_min_of_eqOn
    {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} [Nonempty (V → Fin c)]
    {f hatf1 hatf2 : (V → Fin c) → ℝ} {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hC : C.Nonempty)
    (hf1_ub : ∀ X, f X ≤ hatf1 X) (hf1_eq : ∀ X ∈ C, hatf1 X = f X)
    (hf2 : IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) hatf2)
    (hβ : ∀ X ∈ C, f X < β) :
    IsLeast (penalizedProbObjNonbin hatf1 hatf2 β '' {p | isRowStochastic p})
      (sInf (f '' C)) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧ penalizedProbObjNonbin hatf1 hatf2 β p = sInf (f '' C)) ↔
          ∃ X ∈ C, f X = sInf (f '' C) ∧ p = fun i r ↦ if r = X i then 1 else 0 := by
  have himg : hatf1 '' C = f '' C := Set.image_congr hf1_eq
  refine penalizedProbObjNonbin_min_eq_feasible_min hf_nonneg hC hf1_ub (congr_arg sInf himg)
    ?_ hf2 hβ
  ext X
  simp only [Set.mem_ofPred_eq, himg]
  exact and_congr_right fun hX ↦ by rw [hf1_eq X hX]

end ProbabilisticObjectives

/-! ### Goodness of Greedy Derandomization -/

section GreedyDerandomization

private def decodePatch {V α β : Type*} (p₀ : V → α) (atom : β → α)
    (code : V → Option β) (v : V) : α :=
  match code v with | none => p₀ v | some b => atom b

private noncomputable def reachablePatch {V α β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] (p₀ : V → α) (atom : β → α) : Finset (V → α) := by
  classical exact (Finset.univ : Finset (V → Option β)).image (decodePatch p₀ atom)

private lemma mem_reachablePatch_self {V α β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] (p₀ : V → α) (atom : β → α) :
    p₀ ∈ reachablePatch p₀ atom := by
  classical
  rw [reachablePatch, Finset.mem_image]
  exact ⟨fun _ ↦ none, Finset.mem_univ _, rfl⟩

private lemma update_mem_reachablePatch {V α β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] {p₀ p : V → α} {atom : β → α} (hp : p ∈ reachablePatch p₀ atom)
    (i : V) (b : β) :
    Function.update p i (atom b) ∈ reachablePatch p₀ atom := by
  classical
  rw [reachablePatch, Finset.mem_image] at hp ⊢
  obtain ⟨code, _, rfl⟩ := hp
  refine ⟨Function.update code i (some b), Finset.mem_univ _, ?_⟩
  ext v
  by_cases hvi : v = i
  · subst hvi; simp [decodePatch]
  · simp [decodePatch, hvi]

private noncomputable def countNonDisc {V α : Type*} [Fintype V]
    (P : α → Prop) (p : V → α) : ℕ := by
  classical exact (Finset.univ.filter (fun v ↦ ¬ P (p v))).card

private lemma countNonDisc_le {V α : Type*} [Fintype V] (P : α → Prop) (p : V → α) :
    countNonDisc P p ≤ Fintype.card V := by
  classical exact Finset.card_filter_le _ _

private lemma countNonDisc_update_lt {V α : Type*} [Fintype V] [DecidableEq V]
    (P : α → Prop) (p : V → α) {i : V} (hi : ¬ P (p i)) {y : α} (hy : P y) :
    countNonDisc P (Function.update p i y) < countNonDisc P p := by
  classical
  simp only [countNonDisc]
  let S := Finset.univ.filter (fun v ↦ ¬ P (p v))
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hsub : Finset.univ.filter (fun v ↦ ¬ P (Function.update p i y v)) ⊆ S.erase i := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvi : v ≠ i := by rintro rfl; exact hv (by simpa using hy)
    exact Finset.mem_erase.mpr
      ⟨hvi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa [hvi] using hv⟩⟩
  exact (Finset.card_le_card hsub).trans_lt
    ((Finset.card_erase_of_mem hiS).symm ▸ Nat.sub_lt (Finset.card_pos.mpr ⟨i, hiS⟩) Nat.one_pos)

private lemma exists_reflTransGen_done_of_measure {α : Type*}
    (Inv Done : α → Prop) (step : α → α → Prop) (ftilde : α → ℝ)
    (reach : Finset α) (nd : α → ℕ) (n : ℕ) (hnd : ∀ q, nd q ≤ n)
    (hstep : ∀ p, Inv p → p ∈ reach → ¬ Done p →
      ∃ p', step p p' ∧ Inv p' ∧ p' ∈ reach ∧
        (ftilde p' < ftilde p ∨ (ftilde p' = ftilde p ∧ nd p' < nd p))) :
    ∀ (k : ℕ) (p : α),
      (n + 1) * (reach.filter (fun q ↦ ftilde q < ftilde p)).card + nd p = k →
      Inv p → p ∈ reach →
      ∃ p_final : α,
        Relation.ReflTransGen step p p_final ∧ Done p_final ∧ ftilde p_final ≤ ftilde p := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hk hinv hreach
    by_cases hdone : Done p
    · exact ⟨p, Relation.ReflTransGen.refl, hdone, le_rfl⟩
    · obtain ⟨p', hpp', hinv', hreach', hdec⟩ := hstep p hinv hreach hdone
      have hmeas : (n + 1) * (reach.filter (fun q ↦ ftilde q < ftilde p')).card + nd p' < k := by
        rw [← hk]
        rcases hdec with hlt | ⟨heq, hnd_lt⟩
        · let A := reach.filter (fun q ↦ ftilde q < ftilde p')
          let B := reach.filter (fun q ↦ ftilde q < ftilde p)
          have hAB : A ⊂ B := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨p', Finset.mem_filter.mpr ⟨hreach', hlt⟩, by simp [A]⟩
            · intro q hq
              rw [Finset.mem_filter] at hq ⊢
              exact ⟨hq.1, lt_trans hq.2 hlt⟩
          calc
            (n + 1) * A.card + nd p'
              < (n + 1) * A.card + (n + 1) := Nat.add_lt_add_left (Nat.lt_succ_of_le (hnd p')) _
            _ = (n + 1) * (A.card + 1) := by ring
            _ ≤ (n + 1) * B.card := Nat.mul_le_mul_left _ (Finset.card_lt_card hAB)
            _ ≤ (n + 1) * B.card + nd p := Nat.le_add_right _ _
        · rw [heq]
          exact Nat.add_lt_add_left hnd_lt _
      have hle_step : ftilde p' ≤ ftilde p := by
        rcases hdec with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      obtain ⟨p_final, hrt, hdone_final, hle_final⟩ := ih _ hmeas p' rfl hinv' hreach'
      exact ⟨p_final, Relation.ReflTransGen.head hpp' hrt, hdone_final, hle_final.trans hle_step⟩

/-- For any entry-wise concave $\tilde{f}$ and initialization $p_0 \in [0, 1]^V$, greedy
derandomization reaches in finitely many steps a point $p_{\mathrm{final}}$ that is **(G1)**
discrete (`IsDiscreteProb p_final`), **(G2)** no worse than $p_0$
($\tilde{f}(p_{\mathrm{final}}) \le \tilde{f}(p_0)$), and **(G3)** a greedy local minimum
(`IsGreedyLocalMin ftilde p_final`). -/
theorem exists_greedyDer_reach_discrete_localMin {V : Type*} [Finite V] [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (hf : IsEntrywiseConcave ftilde)
    (p₀ : V → ℝ) (hp₀ : ∀ v, p₀ v ∈ Set.Icc 0 1) :
    ∃ p_final : V → ℝ,
      Relation.ReflTransGen (GreedyDerStep ftilde) p₀ p_final ∧
        IsDiscreteProb p_final ∧ ftilde p_final ≤ ftilde p₀ ∧ IsGreedyLocalMin ftilde p_final := by
  cases nonempty_fintype V
  classical
  let atom : Bool → ℝ := fun b ↦ if b then 1 else 0
  let P : ℝ → Prop := fun x ↦ x = 0 ∨ x = 1
  have hres := exists_reflTransGen_done_of_measure
    (fun p : V → ℝ ↦ ∀ v, p v ∈ Set.Icc 0 1)
    (fun p ↦ IsDiscreteProb p ∧ IsGreedyLocalMin ftilde p)
    (GreedyDerStep ftilde) ftilde (reachablePatch p₀ atom) (countNonDisc P)
    (Fintype.card V) (countNonDisc_le P)
    (fun p hp hreach hnot ↦ by
      by_cases hlmin : IsGreedyLocalMin ftilde p
      · have hnot_disc : ¬ IsDiscreteProb p := fun hd ↦ hnot ⟨hd, hlmin⟩
        rw [isDiscreteProb_def] at hnot_disc
        push Not at hnot_disc
        obtain ⟨i₀, hi₀0, hi₀1⟩ := hnot_disc
        have hmin_le := hf.min_localDer_le hp i₀
        obtain ⟨x₀, hx₀⟩ : ∃ x : Bool, ftilde (localDer i₀ x p) = ftilde p := by
          rcases le_total (ftilde (localDer i₀ true p)) (ftilde (localDer i₀ false p)) with h | h
          · exact ⟨true, le_antisymm (min_eq_left h ▸ hmin_le) (hlmin i₀ true)⟩
          · exact ⟨false, le_antisymm (min_eq_right h ▸ hmin_le) (hlmin i₀ false)⟩
        have hy : P (atom x₀) := by cases x₀ <;> simp [P, atom]
        exact ⟨localDer i₀ x₀ p, ⟨i₀, x₀, rfl, fun j y ↦ hx₀ ▸ hlmin j y⟩,
          localDer_mem_Icc i₀ x₀ hp, localDer_def i₀ x₀ p ▸ update_mem_reachablePatch hreach i₀ x₀,
          Or.inr ⟨hx₀, localDer_def i₀ x₀ p ▸
            countNonDisc_update_lt P p (not_or.mpr ⟨hi₀0, hi₀1⟩) hy⟩⟩
      · rw [isGreedyLocalMin_def] at hlmin
        push Not at hlmin
        obtain ⟨i₀, x₀, hlt₀⟩ := hlmin
        obtain ⟨⟨i₁, x₁⟩, _, hmin₁⟩ := Finset.exists_min_image Finset.univ
          (fun ix : V × Bool ↦ ftilde (localDer ix.1 ix.2 p)) ⟨(i₀, x₀), Finset.mem_univ _⟩
        exact ⟨localDer i₁ x₁ p, ⟨i₁, x₁, rfl, fun j y ↦ hmin₁ (j, y) (Finset.mem_univ _)⟩,
          localDer_mem_Icc i₁ x₁ hp, localDer_def i₁ x₁ p ▸ update_mem_reachablePatch hreach i₁ x₁,
          Or.inl (lt_of_le_of_lt (hmin₁ (i₀, x₀) (Finset.mem_univ _)) hlt₀)⟩)
    _ p₀ rfl hp₀ (mem_reachablePatch_self p₀ atom)
  obtain ⟨p_final, hrt, ⟨hdisc, hloc⟩, hle⟩ := hres
  exact ⟨p_final, hrt, hdisc, hle, hloc⟩

/-- Non-binary counterpart of `exists_greedyDer_reach_discrete_localMin`: for any entry-wise
concave $\tilde{f}$ and row-stochastic initialization $p_0$, greedy derandomization reaches in
finitely many steps a point $p_{\mathrm{final}}$ that is **(G1)** discrete
(`IsDiscreteProbNonbin p_final`), **(G2)** no worse than $p_0$
($\tilde{f}(p_{\mathrm{final}}) \le \tilde{f}(p_0)$), and **(G3)** a greedy local minimum
(`IsGreedyLocalMinNonbin ftilde p_final`). -/
theorem exists_greedyDerNonbin_reach_discrete_localMin
    {V : Type*} [Finite V] [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (hf : IsEntrywiseConcaveNonbin ftilde)
    (p₀ : V → Fin c → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin c → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin ftilde) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        ftilde p_final ≤ ftilde p₀ ∧
        IsGreedyLocalMinNonbin ftilde p_final := by
  cases nonempty_fintype V
  classical
  let atom : Fin c → (Fin c → ℝ) := fun x r ↦ if r = x then 1 else 0
  let P : (Fin c → ℝ) → Prop := fun row ↦ ∃ x : Fin c, row = atom x
  have hres := exists_reflTransGen_done_of_measure
    (fun p : V → Fin c → ℝ ↦ isRowStochastic p)
    (fun p ↦ IsDiscreteProbNonbin p ∧ IsGreedyLocalMinNonbin ftilde p)
    (GreedyDerStepNonbin ftilde) ftilde (reachablePatch p₀ atom) (countNonDisc P)
    (Fintype.card V) (countNonDisc_le P)
    (fun p hp hreach hnot ↦ by
      by_cases hlmin : IsGreedyLocalMinNonbin ftilde p
      · have hnot_disc : ¬ IsDiscreteProbNonbin p := fun hd ↦ hnot ⟨hd, hlmin⟩
        rw [isDiscreteProbNonbin_def] at hnot_disc
        push Not at hnot_disc
        obtain ⟨i₀, hi₀⟩ := hnot_disc
        obtain ⟨x₀, hx₀_le⟩ := hf.exists_localDerNonbin_le hp i₀
        have hx₀ : ftilde (localDerNonbin i₀ x₀ p) = ftilde p := le_antisymm hx₀_le (hlmin i₀ x₀)
        exact ⟨localDerNonbin i₀ x₀ p, ⟨i₀, x₀, rfl, fun j y ↦ hx₀ ▸ hlmin j y⟩,
          hp.localDerNonbin i₀ x₀,
          localDerNonbin_def i₀ x₀ p ▸ update_mem_reachablePatch hreach i₀ x₀,
          Or.inr ⟨hx₀, localDerNonbin_def i₀ x₀ p ▸
            countNonDisc_update_lt P p (not_exists.mpr hi₀) ⟨x₀, rfl⟩⟩⟩
      · rw [isGreedyLocalMinNonbin_def] at hlmin
        push Not at hlmin
        obtain ⟨i₀, x₀, hlt₀⟩ := hlmin
        obtain ⟨⟨i₁, x₁⟩, _, hmin₁⟩ := Finset.exists_min_image Finset.univ
          (fun ix : V × Fin c ↦ ftilde (localDerNonbin ix.1 ix.2 p)) ⟨(i₀, x₀), Finset.mem_univ _⟩
        exact ⟨localDerNonbin i₁ x₁ p, ⟨i₁, x₁, rfl, fun j y ↦ hmin₁ (j, y) (Finset.mem_univ _)⟩,
          hp.localDerNonbin i₁ x₁,
          localDerNonbin_def i₁ x₁ p ▸ update_mem_reachablePatch hreach i₁ x₁,
          Or.inl (lt_of_le_of_lt (hmin₁ (i₀, x₀) (Finset.mem_univ _)) hlt₀)⟩)
    _ p₀ rfl hp₀ (mem_reachablePatch_self p₀ atom)
  obtain ⟨p_final, hrt, ⟨hdisc, hloc⟩, hle⟩ := hres
  exact ⟨p_final, hrt, hdisc, hle, hloc⟩

end GreedyDerandomization

/-! ### Iterative Rounding -/

section IterativeRounding

private lemma foldl_coord_mem {V S : Type*} (step : V → S → S) (P : V → S → Prop)
    (hself : ∀ i s, P i (step i s)) (hne : ∀ i j s, j ≠ i → P j s → P j (step i s)) :
    ∀ (vs : List V) (s : S) {v : V}, v ∈ vs → P v (vs.foldl (fun cur u ↦ step u cur) s) := by
  intro vs
  induction vs with
  | nil => intro s v hv; simp at hv
  | cons u us ih =>
    intro s v hv
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hv_us
    · have hpres : ∀ (ws : List V) (q : S), P v q → P v (ws.foldl (fun cur w ↦ step w cur) q) := by
        intro ws
        induction ws with
        | nil => intro q hq; simpa using hq
        | cons w ws' ihw =>
          intro q hq
          rw [List.foldl_cons]
          refine ihw (step w q) ?_
          by_cases hvw : v = w
          · subst hvw; exact hself v q
          · exact hne w v q hvw hq
      exact hpres us (step v s) (hself v s)
    · exact ih (step u s) hv_us

private lemma feasible_and_le_of_penalized_le {α : Type*} {f : α → ℝ} {C : Set α}
    [DecidablePred (· ∈ C)] {β bound : ℝ} (hf_nonneg : ∀ X, 0 ≤ f X) (hβ : bound < β)
    {X : α} (hpen : f X + β * (if X ∉ C then 1 else 0) ≤ bound) :
    X ∈ C ∧ f X ≤ bound := by
  have hC_mem : X ∈ C := by
    by_contra hnot
    have hge : β ≤ f X + β * (if X ∉ C then 1 else 0) := by simp [hnot, hf_nonneg X]
    linarith
  exact ⟨hC_mem, by simpa [hC_mem] using hpen⟩

/-- Deterministic single-coordinate iterative rounding step for binary probabilistic objectives:
sets entry $i$ to `true` ($1$) if $\tilde{f}(\mathrm{der}(i, \mathrm{true}; p)) \le
\tilde{f}(\mathrm{der}(i, \mathrm{false}; p))$, and to `false` ($0$) otherwise. -/
noncomputable def iterRoundCoord {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) (p : V → ℝ) : V → ℝ := by
  classical
  exact if ftilde (localDer i true p) ≤ ftilde (localDer i false p)
    then localDer i true p else localDer i false p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.iterRoundCoord`. -/
lemma iterRoundCoord_def {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) (p : V → ℝ) :
    iterRoundCoord ftilde i p = by
      classical
      exact if ftilde (localDer i true p) ≤ ftilde (localDer i false p)
        then localDer i true p else localDer i false p := rfl

private lemma ftilde_iterRoundCoord_eq_min {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) (p : V → ℝ) :
    ftilde (iterRoundCoord ftilde i p) =
      min (ftilde (localDer i true p)) (ftilde (localDer i false p)) := by
  classical
  rw [iterRoundCoord_def]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private lemma iterRoundCoord_mem_Icc {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) (v : V) :
    iterRoundCoord ftilde i p v ∈ Set.Icc 0 1 := by
  classical
  rw [iterRoundCoord_def]
  split_ifs
  · exact localDer_mem_Icc i true hp v
  · exact localDer_mem_Icc i false hp v

private lemma iterRoundCoord_self_isBool {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) (p : V → ℝ) :
    iterRoundCoord ftilde i p i = 0 ∨ iterRoundCoord ftilde i p i = 1 := by
  classical
  rw [iterRoundCoord_def]
  split_ifs <;> simp

private lemma iterRoundCoord_ne {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (i : V) (p : V → ℝ) {j : V} (hji : j ≠ i) :
    iterRoundCoord ftilde i p j = p j := by
  classical
  rw [iterRoundCoord_def]
  split_ifs <;> exact localDer_ne i _ p hji

/-- Sequential deterministic iterative rounding along a list `vs` of coordinates. -/
noncomputable def iterRoundList {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (vs : List V) (p : V → ℝ) : V → ℝ :=
  vs.foldl (fun cur v ↦ iterRoundCoord ftilde v cur) p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.iterRoundList`. -/
lemma iterRoundList_def {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (vs : List V) (p : V → ℝ) :
    iterRoundList ftilde vs p = vs.foldl (fun cur v ↦ iterRoundCoord ftilde v cur) p := rfl

/-- Evaluating `iterRoundList` on the empty coordinate list returns `p`. -/
@[simp, grind =]
lemma iterRoundList_nil {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (p : V → ℝ) :
    iterRoundList ftilde [] p = p := rfl

/-- Evaluating `iterRoundList` on `v :: vs` rounds coordinate `v` first and then recurses on `vs`.
-/
@[simp, grind =]
lemma iterRoundList_cons {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (v : V) (vs : List V) (p : V → ℝ) :
    iterRoundList ftilde (v :: vs) p = iterRoundList ftilde vs (iterRoundCoord ftilde v p) := rfl

private lemma ftilde_iterRoundList_le {V : Type*} [DecidableEq V]
    {ftilde : (V → ℝ) → ℝ} (hf : IsEntrywiseConcave ftilde) (vs : List V) :
    ∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc 0 1) →
      ftilde (iterRoundList ftilde vs p) ≤ ftilde p := by
  induction vs with
  | nil => intro p _; simp
  | cons u us ih =>
    intro p hp
    rw [iterRoundList_cons]
    calc
      ftilde (iterRoundList ftilde us (iterRoundCoord ftilde u p))
        ≤ ftilde (iterRoundCoord ftilde u p) :=
          ih (iterRoundCoord ftilde u p) (iterRoundCoord_mem_Icc ftilde u hp)
      _ = min (ftilde (localDer u true p)) (ftilde (localDer u false p)) :=
          ftilde_iterRoundCoord_eq_min ftilde u p
      _ ≤ ftilde p := hf.min_localDer_le hp u

/-- Deterministic iterative rounding along any enumeration $\pi : \mathrm{Fin}\,|V| \simeq V$ of an
entry-wise concave upper bound $\tilde{f}$ of $f + \beta \mathbb{1}[\cdot \notin \mathcal{C}]$
with $f \ge 0$ and $\tilde{f}(p_{\mathrm{init}}) < \beta$ produces a feasible discrete
configuration $X_{\mathrm{final}} \in \mathcal{C}$ satisfying
$f(X_{\mathrm{final}}) \le \tilde{f}(p_{\mathrm{init}})$. -/
theorem wang_entrywise_concave_quality_guarantee
    {V : Type*} [Fintype V] [DecidableEq V]
    {f : (V → Bool) → ℝ} {ftilde : (V → ℝ) → ℝ}
    {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β : ℝ} (π : Fin (Fintype.card V) ≃ V) (p_init : V → ℝ)
    (hp_init : ∀ v, p_init v ∈ Set.Icc 0 1)
    (hconcave : IsEntrywiseConcave ftilde)
    (hub : ∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc 0 1) →
      bernoulliExp f p + β * bernoulliEventProb (fun X ↦ X ∉ C) p ≤ ftilde p)
    (hf_nonneg : ∀ X, 0 ≤ f X)
    (hβ : ftilde p_init < β) :
    ∃ X_final : V → Bool,
      (iterRoundList ftilde (List.ofFn π) p_init = fun v ↦ if X_final v then 1 else 0) ∧
        X_final ∈ C ∧ f X_final ≤ ftilde p_init := by
  let p_final := iterRoundList ftilde (List.ofFn π) p_init
  have hp_final_disc : IsDiscreteProb p_final := fun v ↦
    foldl_coord_mem (iterRoundCoord ftilde) (fun u q ↦ q u = 0 ∨ q u = 1)
      (iterRoundCoord_self_isBool ftilde)
      (fun i j q hji hq ↦ by rwa [iterRoundCoord_ne ftilde i q hji])
      (List.ofFn π) p_init (List.mem_ofFn.mpr ⟨π.symm v, π.apply_symm_apply v⟩)
  obtain ⟨X_final, hX_final⟩ := (isDiscreteProb_iff_exists_bool p_final).mp hp_final_disc
  have h1 : f X_final + β * (if X_final ∉ C then 1 else 0) ≤ ftilde p_final := by
    simpa [hX_final, bernoulliExp_boolIndicator, bernoulliEventProb_eq_bernoulliExp] using
      hub p_final (isDiscreteProb_mem_Icc hp_final_disc)
  obtain ⟨hC_mem, hle⟩ := feasible_and_le_of_penalized_le hf_nonneg hβ
    (h1.trans (ftilde_iterRoundList_le hconcave (List.ofFn π) p_init hp_init))
  exact ⟨X_final, hX_final, hC_mem, hle⟩

/-- Deterministic single-coordinate iterative rounding step for non-binary categorical
probabilistic objectives. -/
noncomputable def iterRoundNonbinCoord {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (i : V) (p : V → Fin c → ℝ) : V → Fin c → ℝ := by
  classical
  exact if h : (Finset.univ : Finset (Fin c)).Nonempty then
    let x := Classical.choose (Finset.exists_min_image Finset.univ
      (fun r : Fin c ↦ ftilde (localDerNonbin i r p)) h)
    localDerNonbin i x p
  else p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.iterRoundNonbinCoord`. -/
lemma iterRoundNonbinCoord_def {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (i : V) (p : V → Fin c → ℝ) :
    iterRoundNonbinCoord ftilde i p = by
      classical
      exact if h : (Finset.univ : Finset (Fin c)).Nonempty then
        let x := Classical.choose (Finset.exists_min_image Finset.univ
          (fun r : Fin c ↦ ftilde (localDerNonbin i r p)) h)
        localDerNonbin i x p
      else p := rfl

private lemma finset_univ_fin_nonempty_of_rowStochastic {V : Type*} {c : ℕ}
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) (i : V) :
    (Finset.univ : Finset (Fin c)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := hp.2 i
  rw [h, Finset.sum_empty] at hsum
  norm_num at hsum

private lemma ftilde_iterRoundNonbinCoord_le {V : Type*} [DecidableEq V] {c : ℕ}
    {ftilde : (V → Fin c → ℝ) → ℝ} (hf : IsEntrywiseConcaveNonbin ftilde)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) (i : V) :
    ftilde (iterRoundNonbinCoord ftilde i p) ≤ ftilde p := by
  classical
  have huniv := finset_univ_fin_nonempty_of_rowStochastic hp i
  rw [iterRoundNonbinCoord_def]
  split_ifs
  obtain ⟨r, hr⟩ := hf.exists_localDerNonbin_le hp i
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun s : Fin c ↦ ftilde (localDerNonbin i s p)) huniv)).2 r (Finset.mem_univ r) |>.trans hr

private lemma iterRoundNonbinCoord_isRowStochastic {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) (i : V) :
    isRowStochastic (iterRoundNonbinCoord ftilde i p) := by
  classical
  rw [iterRoundNonbinCoord_def]
  split_ifs
  · exact hp.localDerNonbin i _
  · exact hp

private lemma iterRoundNonbinCoord_self_isOneHot_of_nonempty {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p : V → Fin c → ℝ) (i : V)
    (hc : (Finset.univ : Finset (Fin c)).Nonempty) :
    ∃ x : Fin c, iterRoundNonbinCoord ftilde i p i = fun r ↦ if r = x then 1 else 0 := by
  classical
  rw [iterRoundNonbinCoord_def]
  split_ifs
  set x := Classical.choose (Finset.exists_min_image Finset.univ
    (fun s : Fin c ↦ ftilde (localDerNonbin i s p)) hc)
  refine ⟨x, funext fun r ↦ ?_⟩
  by_cases hr : r = x
  · rw [hr, localDerNonbin_self_self]; simp
  · rw [localDerNonbin_self_ne i x p hr]; simp [hr]

private lemma iterRoundNonbinCoord_ne {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (i : V) (p : V → Fin c → ℝ) {j : V} (hji : j ≠ i) :
    iterRoundNonbinCoord ftilde i p j = p j := by
  classical
  rw [iterRoundNonbinCoord_def]
  split_ifs
  · exact localDerNonbin_ne i _ p hji
  · rfl

/-- Sequential deterministic non-binary iterative rounding along a list `vs` of nodes. -/
noncomputable def iterRoundNonbinList {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (vs : List V) (p : V → Fin c → ℝ) : V → Fin c → ℝ :=
  vs.foldl (fun cur v ↦ iterRoundNonbinCoord ftilde v cur) p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.iterRoundNonbinList`. -/
lemma iterRoundNonbinList_def {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (vs : List V) (p : V → Fin c → ℝ) :
    iterRoundNonbinList ftilde vs p =
      vs.foldl (fun cur v ↦ iterRoundNonbinCoord ftilde v cur) p := rfl

/-- Evaluating `iterRoundNonbinList` on the empty node list returns `p`. -/
@[simp, grind =]
lemma iterRoundNonbinList_nil {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p : V → Fin c → ℝ) :
    iterRoundNonbinList ftilde [] p = p := rfl

/-- Evaluating `iterRoundNonbinList` on `v :: vs` rounds node `v` first and then recurses on `vs`.
-/
@[simp, grind =]
lemma iterRoundNonbinList_cons {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (v : V) (vs : List V) (p : V → Fin c → ℝ) :
    iterRoundNonbinList ftilde (v :: vs) p =
      iterRoundNonbinList ftilde vs (iterRoundNonbinCoord ftilde v p) := rfl

private lemma ftilde_iterRoundNonbinList_le {V : Type*} [DecidableEq V] {c : ℕ}
    {ftilde : (V → Fin c → ℝ) → ℝ} (hf : IsEntrywiseConcaveNonbin ftilde) (vs : List V) :
    ∀ p : V → Fin c → ℝ, isRowStochastic p →
      ftilde (iterRoundNonbinList ftilde vs p) ≤ ftilde p := by
  induction vs with
  | nil => intro p _; simp
  | cons u us ih =>
    intro p hp
    rw [iterRoundNonbinList_cons]
    exact (ih (iterRoundNonbinCoord ftilde u p)
      (iterRoundNonbinCoord_isRowStochastic ftilde hp u)).trans
      (ftilde_iterRoundNonbinCoord_le hf hp u)

/-- Non-binary counterpart of `wang_entrywise_concave_quality_guarantee`: deterministic iterative
rounding along any enumeration $\pi : \mathrm{Fin}\,|V| \simeq V$ of a non-binary entry-wise
concave upper bound $\tilde{f}$ of $f + \beta \mathbb{1}[\cdot \notin \mathcal{C}]$ with
$f \ge 0$ and $\tilde{f}(p_{\mathrm{init}}) < \beta$ produces a feasible discrete
configuration $X_{\mathrm{final}} \in \mathcal{C}$ satisfying
$f(X_{\mathrm{final}}) \le \tilde{f}(p_{\mathrm{init}})$. -/
theorem wang_entrywise_concave_quality_guarantee_nonbin
    {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    {f : (V → Fin c) → ℝ} {ftilde : (V → Fin c → ℝ) → ℝ}
    {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β : ℝ} (π : Fin (Fintype.card V) ≃ V) (p_init : V → Fin c → ℝ)
    (hp_init : isRowStochastic p_init)
    (hconcave : IsEntrywiseConcaveNonbin ftilde)
    (hub : ∀ p : V → Fin c → ℝ, isRowStochastic p →
      catExp f p + β * catEventProb (fun X ↦ X ∉ C) p ≤ ftilde p)
    (hf_nonneg : ∀ X, 0 ≤ f X)
    (hβ : ftilde p_init < β) :
    ∃ X_final : V → Fin c,
      (iterRoundNonbinList ftilde (List.ofFn π) p_init =
        fun i r ↦ if r = X_final i then 1 else 0) ∧
        X_final ∈ C ∧ f X_final ≤ ftilde p_init := by
  let p_final := iterRoundNonbinList ftilde (List.ofFn π) p_init
  have hp_final_disc : IsDiscreteProbNonbin p_final := by
    intro v
    rcases (Finset.univ : Finset V).eq_empty_or_nonempty with hempty | _
    · exact False.elim (Finset.notMem_empty v (hempty ▸ Finset.mem_univ v))
    · have hc : (Finset.univ : Finset (Fin c)).Nonempty :=
        finset_univ_fin_nonempty_of_rowStochastic hp_init v
      exact foldl_coord_mem (iterRoundNonbinCoord ftilde)
        (fun u q ↦ ∃ x : Fin c, q u = fun r ↦ if r = x then 1 else 0)
        (fun i q ↦ iterRoundNonbinCoord_self_isOneHot_of_nonempty ftilde q i hc)
        (fun i j q hji hq ↦ by rwa [iterRoundNonbinCoord_ne ftilde i q hji])
        (List.ofFn π) p_init (List.mem_ofFn.mpr ⟨π.symm v, π.apply_symm_apply v⟩)
  obtain ⟨X_final, hX_final⟩ := (isDiscreteProbNonbin_iff_exists_fun p_final).mp hp_final_disc
  have h1 : f X_final + β * (if X_final ∉ C then 1 else 0) ≤ ftilde p_final := by
    simpa [hX_final, catExp_indicator, catEventProb_eq_catExp] using
      hub p_final hp_final_disc.isRowStochastic
  obtain ⟨hC_mem, hle⟩ := feasible_and_le_of_penalized_le hf_nonneg hβ
    (h1.trans (ftilde_iterRoundNonbinList_le hconcave (List.ofFn π) p_init hp_init))
  exact ⟨X_final, hX_final, hC_mem, hle⟩

/-- Counterexample showing that the strict inequality
$f(X_{\mathrm{final}}) < \tilde{f}(p_{\mathrm{init}})$ in `A02bkgrd.tex` fails when
$p_{\mathrm{init}}$ is already a
feasible discrete configuration with $f(X_{\mathrm{init}}) = \tilde{f}(p_{\mathrm{init}})$. -/
theorem not_strict_lt_wang_entrywise_concave :
    ∃ (f : (Fin 1 → Bool) → ℝ) (ftilde : (Fin 1 → ℝ) → ℝ)
      (C : Set (Fin 1 → Bool)) (_ : DecidablePred (· ∈ C))
      (β : ℝ) (π : Fin (Fintype.card (Fin 1)) ≃ Fin 1) (p_init : Fin 1 → ℝ),
      (∀ v, p_init v ∈ Set.Icc 0 1) ∧
        IsEntrywiseConcave ftilde ∧
        (∀ p : Fin 1 → ℝ, (∀ v, p v ∈ Set.Icc 0 1) → 0 ≤ ftilde p) ∧
        (∀ p : Fin 1 → ℝ, (∀ v, p v ∈ Set.Icc 0 1) →
          bernoulliExp f p + β * bernoulliEventProb (fun X ↦ X ∉ C) p ≤ ftilde p) ∧
        (∀ X, 0 ≤ f X) ∧
        ftilde p_init < β ∧
        (∀ X ∈ C, f X < β) ∧
        ∃ X_final : Fin 1 → Bool,
          (iterRoundList ftilde (List.ofFn π) p_init = fun v ↦ if X_final v then 1 else 0) ∧
            X_final ∈ C ∧ ¬ (f X_final < ftilde p_init) := by
  let f : (Fin 1 → Bool) → ℝ := fun X ↦ if X 0 then 1 else 2
  let C : Set (Fin 1 → Bool) := {X | X 0 = true}
  let hdec : DecidablePred (· ∈ C) := fun X ↦ inferInstanceAs (Decidable (X 0 = true))
  let β : ℝ := 3
  let ftilde : (Fin 1 → ℝ) → ℝ := penalizedProbObj f (fun X ↦ if X ∉ C then 1 else 0) β
  let π : Fin (Fintype.card (Fin 1)) ≃ Fin 1 := finCongr (Fintype.card_fin 1)
  let p_init : Fin 1 → ℝ := fun _ ↦ 1
  have hf_nonneg : ∀ X, 0 ≤ f X := fun X ↦ by dsimp [f]; split_ifs <;> norm_num
  have hp_init_ind : p_init = fun v ↦ if (fun _ : Fin 1 ↦ true) v then 1 else 0 := by
    ext v; fin_cases v; simp [p_init]
  have hftilde_init : ftilde p_init = 1 := by
    dsimp [ftilde]; rw [hp_init_ind, penalizedProbObj_boolIndicator]; simp [f, C]
  refine ⟨f, ftilde, C, hdec, β, π, p_init, fun _ ↦ by norm_num [p_init],
    isEntrywiseConcave_penalizedProbObj _ _ (by norm_num [β]), ?_, ?_, hf_nonneg,
    by linarith, fun X (hX : X ∈ C) ↦ by have hX0 : X 0 = true := hX; simp [f, hX0, β], ?_⟩
  · intro p hp
    dsimp [ftilde]; rw [penalizedProbObj_def]
    exact add_nonneg (bernoulliExp_nonneg hf_nonneg hp)
      (mul_nonneg (by norm_num [β]) (bernoulliExp_nonneg (fun X ↦ by split_ifs <;> norm_num) hp))
  · exact fun p hp ↦ penalizedProbObj_ge_expected_penalized (by norm_num [β])
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hp
  · have hstep0 : iterRoundCoord ftilde 0 p_init = p_init := by
      have htrue : localDer 0 true p_init = p_init := by ext v; fin_cases v; simp [p_init]
      let X_false : Fin 1 → Bool := fun _ ↦ false
      have hfalse : localDer 0 false p_init = fun v ↦ if X_false v then 1 else 0 := by
        ext v; fin_cases v; simp [X_false]
      have hle : ftilde (localDer 0 true p_init) ≤ ftilde (localDer 0 false p_init) := by
        have hval_false : ftilde (localDer 0 false p_init) = 5 := by
          rw [hfalse]
          exact (penalizedProbObj_boolIndicator f (fun X ↦ if X ∉ C then 1 else 0) β
            X_false).trans (by simp [f, C, β, X_false]; norm_num)
        rw [htrue, hftilde_init, hval_false]; norm_num
      classical
      rw [iterRoundCoord_def]; split_ifs; exact htrue
    refine ⟨fun _ ↦ true, ?_, by simp [C], by rw [hftilde_init]; simp [f]⟩
    rw [show List.ofFn π = [0] by simp [π], iterRoundList_def, List.foldl_cons,
      List.foldl_nil, hstep0, hp_init_ind]

end IterativeRounding

/-! ### Random Sampling Quality Guarantees -/

section RandomSampling

private lemma markov_indicator_le {α : Type*} (f : α → ℝ) (C : Set α)
    [DecidablePred (· ∈ C)] {β ε : ℝ} (hf : ∀ X, 0 ≤ f X) (hε : 0 < ε) (hεβ : ε ≤ β)
    (X : α) :
    (if ¬ (f X < ε ∧ X ∈ C) then ε else 0) ≤ f X + β * (if X ∉ C then 1 else 0) := by
  by_cases hP : f X < ε ∧ X ∈ C
  · simp only [hP, not_true_eq_false, ↓reduceIte]
    exact add_nonneg (hf X) (mul_nonneg (le_trans (le_of_lt hε) hεβ) (by simp))
  · simp only [hP, not_false_eq_true, ↓reduceIte]
    by_cases hC : X ∈ C
    · have hfε : ε ≤ f X := le_of_not_gt fun hlt ↦ hP ⟨hlt, hC⟩
      simp [hC, hfε]
    · have hf0 : 0 ≤ f X := hf X
      simp only [hC, not_false_eq_true, ↓reduceIte, mul_one]
      linarith

/-- Sharp repaired random-sampling quality guarantee (binary case): if $f \ge 0$,
$0 < \varepsilon \le \beta$, $\tilde{f}(p) \ge \mathbb{E}_{X \sim p}[f(X)] +
\beta \Pr_{X \sim p}[X \notin \mathcal{C}]$, and $\tilde{f}(p) \le (1 - t)\varepsilon$, then
$\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] \ge t$. -/
theorem egn_quality_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    {f : (V → Bool) → ℝ} {ftilde : (V → ℝ) → ℝ}
    {C : Set (V → Bool)} [DecidablePred (· ∈ C)]
    {β ε t : ℝ} (p : V → ℝ)
    (hp : ∀ v, p v ∈ Set.Icc 0 1)
    (hf_nonneg : ∀ X, 0 ≤ f X)
    (hε_pos : 0 < ε)
    (hε_le_β : ε ≤ β)
    (htilde_ub : bernoulliExp f p + β * bernoulliEventProb (fun X ↦ X ∉ C) p ≤ ftilde p)
    (htilde_le : ftilde p ≤ (1 - t) * ε) :
    t ≤ bernoulliEventProb (fun X ↦ f X < ε ∧ X ∈ C) p := by
  let P : (V → Bool) → Prop := fun X ↦ f X < ε ∧ X ∈ C
  have hmarkov : ε * bernoulliEventProb (fun X ↦ ¬ P X) p ≤ (1 - t) * ε := by
    calc
      ε * bernoulliEventProb (fun X ↦ ¬ P X) p
        = bernoulliExp (fun X ↦ if ¬ P X then ε else 0) p := by
          rw [bernoulliEventProb_eq_bernoulliExp, ← bernoulliExp_smul]
          refine congr_arg (bernoulliExp · p) (funext fun X ↦ ?_)
          by_cases hX : ¬ P X <;> simp [hX]
      _ ≤ bernoulliExp (fun X ↦ f X + β * (if X ∉ C then 1 else 0)) p :=
          bernoulliExp_mono (markov_indicator_le f C hf_nonneg hε_pos hε_le_β) hp
      _ = bernoulliExp f p + β * bernoulliEventProb (fun X ↦ X ∉ C) p := by
          have hfn : (fun X ↦ f X + β * (if X ∉ C then 1 else 0)) =
              f + β • (fun X ↦ if X ∉ C then (1 : ℝ) else 0) := by ext X; simp
          rw [hfn, bernoulliExp_add, bernoulliExp_smul, bernoulliEventProb_eq_bernoulliExp]
      _ ≤ (1 - t) * ε := htilde_ub.trans htilde_le
  have hcompl_le : bernoulliEventProb (fun X ↦ ¬ P X) p ≤ 1 - t := by nlinarith
  rw [bernoulliEventProb_compl P p] at hcompl_le
  linarith

/-- Sharp repaired random-sampling quality guarantee (non-binary categorical case): if $f \ge 0$,
$0 < \varepsilon \le \beta$, $p$ is row-stochastic,
$\tilde{f}(p) \ge \mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$, and
$\tilde{f}(p) \le (1 - t)\varepsilon$, then
$\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] \ge t$. -/
theorem egn_quality_guarantee_nonbin {V : Type*} [Fintype V] {c : ℕ}
    {f : (V → Fin c) → ℝ} {ftilde : (V → Fin c → ℝ) → ℝ}
    {C : Set (V → Fin c)} [DecidablePred (· ∈ C)]
    {β ε t : ℝ} (p : V → Fin c → ℝ)
    (hp : isRowStochastic p)
    (hf_nonneg : ∀ X, 0 ≤ f X)
    (hε_pos : 0 < ε)
    (hε_le_β : ε ≤ β)
    (htilde_ub : catExp f p + β * catEventProb (fun X ↦ X ∉ C) p ≤ ftilde p)
    (htilde_le : ftilde p ≤ (1 - t) * ε) :
    t ≤ catEventProb (fun X ↦ f X < ε ∧ X ∈ C) p := by
  let P : (V → Fin c) → Prop := fun X ↦ f X < ε ∧ X ∈ C
  have hmarkov : ε * catEventProb (fun X ↦ ¬ P X) p ≤ (1 - t) * ε := by
    calc
      ε * catEventProb (fun X ↦ ¬ P X) p
        = catExp (fun X ↦ if ¬ P X then ε else 0) p := by
          rw [catEventProb_eq_catExp, ← catExp_smul]
          refine congr_arg (catExp · p) (funext fun X ↦ ?_)
          by_cases hX : ¬ P X <;> simp [hX]
      _ ≤ catExp (fun X ↦ f X + β * (if X ∉ C then 1 else 0)) p :=
          catExp_mono (markov_indicator_le f C hf_nonneg hε_pos hε_le_β) hp
      _ = catExp f p + β * catEventProb (fun X ↦ X ∉ C) p := by
          have hfn : (fun X ↦ f X + β * (if X ∉ C then 1 else 0)) =
              f + β • (fun X ↦ if X ∉ C then (1 : ℝ) else 0) := by ext X; simp
          rw [hfn, catExp_add, catExp_smul, catEventProb_eq_catExp]
      _ ≤ (1 - t) * ε := htilde_ub.trans htilde_le
  have hcompl_le : catEventProb (fun X ↦ ¬ P X) p ≤ 1 - t := by nlinarith
  rw [catEventProb_compl P hp] at hcompl_le
  linarith

private lemma fin1_bool_eventProb_eq {C : Set (Fin 1 → Bool)} [DecidablePred (· ∈ C)]
    (hC : ∀ X : Fin 1 → Bool, X ∈ C ↔ X 0 = true) (q : Fin 1 → ℝ) :
    bernoulliEventProb (fun X ↦ X ∈ C) q = q 0 ∧
      bernoulliEventProb (fun X ↦ X ∉ C) q = 1 - q 0 := by
  have h1 : bernoulliEventProb (fun X ↦ X ∈ C) q = q 0 := by
    rw [bernoulliEventProb_eq_bernoulliExp, bernoulliExp_def]
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : X 0
      · right; ext v; fin_cases v; exact h0
      · left; ext v; fin_cases v; exact h0
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) :=
      fun h ↦ absurd (congr_fun h 0) (by decide)
    rw [huniv, Finset.sum_pair hne]
    have ht : (fun _ : Fin 1 ↦ true) ∈ C := (hC _).mpr rfl
    have hf : (fun _ : Fin 1 ↦ false) ∉ C := by simp [hC]
    simp [bernoulliProb_eq_prod, ht, hf]
  exact ⟨h1, by rw [bernoulliEventProb_compl (fun X ↦ X ∈ C) q, h1]⟩

/-- Counterexamples refuting the literal binary random-sampling quality guarantee
(`A02bkgrd.tex`):
1. With $\beta = 1$, $\varepsilon = 1$, $t = 1/2$, and $p_0 = 1/4$, both $\tilde{f}(p) < \beta$
   ($3/4 < 1$) and $(1 - t)\varepsilon < \beta$ ($1/2 < 1$) hold, yet
   $\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] = 1/4 < 1/2 = t$.
2. Even assuming $\tilde{f}(p) \le (1 - t)\varepsilon$, when $\varepsilon > \beta$ ($\beta = 1$,
   $\varepsilon = 2$, $t = 3/4$, $p_0 = 3/5$),
   $\tilde{f}(p) = 2/5 \le 1/2 = (1 - t)\varepsilon < \beta$,
   yet $\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] = 3/5 < 3/4 = t$. -/
theorem egn_orig_counterexample_binary :
    (∃ (f : (Fin 1 → Bool) → ℝ) (ftilde : (Fin 1 → ℝ) → ℝ)
        (C : Set (Fin 1 → Bool)) (_ : DecidablePred (· ∈ C))
        (β ε t : ℝ) (p : Fin 1 → ℝ),
        (∀ X, 0 ≤ f X) ∧
        (∀ X ∈ C, f X < β) ∧
        0 < ε ∧ t ∈ Set.Ioc 0 1 ∧ (1 - t) * ε < β ∧
        (∀ v, p v ∈ Set.Icc 0 1) ∧
        (∀ q : Fin 1 → ℝ, (∀ v, q v ∈ Set.Icc 0 1) →
          bernoulliExp f q + β * bernoulliEventProb (fun X ↦ X ∉ C) q ≤ ftilde q) ∧
        ftilde p < β ∧
        ¬ (t ≤ bernoulliEventProb (fun X ↦ f X < ε ∧ X ∈ C) p)) ∧
    (∃ (f : (Fin 1 → Bool) → ℝ) (ftilde : (Fin 1 → ℝ) → ℝ)
        (C : Set (Fin 1 → Bool)) (_ : DecidablePred (· ∈ C))
        (β ε t : ℝ) (p : Fin 1 → ℝ),
        (∀ X, 0 ≤ f X) ∧
        (∀ X ∈ C, f X < β) ∧
        0 < ε ∧ t ∈ Set.Ioc 0 1 ∧ (1 - t) * ε < β ∧
        (∀ v, p v ∈ Set.Icc 0 1) ∧
        (∀ q : Fin 1 → ℝ, (∀ v, q v ∈ Set.Icc 0 1) →
          bernoulliExp f q + β * bernoulliEventProb (fun X ↦ X ∉ C) q ≤ ftilde q) ∧
        ftilde p ≤ (1 - t) * ε ∧
        ¬ (t ≤ bernoulliEventProb (fun X ↦ f X < ε ∧ X ∈ C) p)) := by
  let f : (Fin 1 → Bool) → ℝ := fun _ ↦ 0
  let C : Set (Fin 1 → Bool) := {X | X 0 = true}
  let hdec : DecidablePred (· ∈ C) := fun X ↦ inferInstanceAs (Decidable (X 0 = true))
  let ftilde : (Fin 1 → ℝ) → ℝ := fun q ↦ 1 - q 0
  have hC_iff : ∀ X : Fin 1 → Bool, X ∈ C ↔ X 0 = true := fun _ ↦ Iff.rfl
  have hub1 : ∀ q : Fin 1 → ℝ, (∀ v, q v ∈ Set.Icc 0 1) →
      bernoulliExp f q + 1 * bernoulliEventProb (fun X ↦ X ∉ C) q ≤ ftilde q := by
    intro q _
    rw [show f = 0 from rfl, bernoulliExp_zero, (fin1_bool_eventProb_eq hC_iff q).2]
    simp [ftilde]
  constructor
  · refine ⟨f, ftilde, C, hdec, 1, 1, 1 / 2, fun _ ↦ 1 / 4,
      fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [f], by norm_num, ⟨by norm_num, by norm_num⟩,
      by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, hub1, by norm_num [ftilde], ?_⟩
    have hev : bernoulliEventProb (fun X ↦ f X < 1 ∧ X ∈ C) (fun _ ↦ 1 / 4) =
        bernoulliEventProb (fun X ↦ X ∈ C) (fun _ ↦ 1 / 4) := by
      simp only [bernoulliEventProb_eq_bernoulliExp, bernoulliExp_def, f]; norm_num
    rw [hev, (fin1_bool_eventProb_eq hC_iff _).1]
    norm_num
  · refine ⟨f, ftilde, C, hdec, 1, 2, 3 / 4, fun _ ↦ 3 / 5,
      fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [f], by norm_num, ⟨by norm_num, by norm_num⟩,
      by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, hub1, by norm_num [ftilde], ?_⟩
    have hev : bernoulliEventProb (fun X ↦ f X < 2 ∧ X ∈ C) (fun _ ↦ 3 / 5) =
        bernoulliEventProb (fun X ↦ X ∈ C) (fun _ ↦ 3 / 5) := by
      simp only [bernoulliEventProb_eq_bernoulliExp, bernoulliExp_def, f]; norm_num
    rw [hev, (fin1_bool_eventProb_eq hC_iff _).1]
    norm_num

private lemma fin1_fin2_eventProb_eq {C : Set (Fin 1 → Fin 2)} [DecidablePred (· ∈ C)]
    (hC : ∀ X : Fin 1 → Fin 2, X ∈ C ↔ X 0 = 0)
    {q : Fin 1 → Fin 2 → ℝ} (hq : isRowStochastic q) :
    catEventProb (fun X ↦ X ∈ C) q = q 0 0 ∧
      catEventProb (fun X ↦ X ∉ C) q = 1 - q 0 0 := by
  have h1 : catEventProb (fun X ↦ X ∈ C) q = q 0 0 := by
    rw [catEventProb_eq_catExp, catExp_eq_sum]
    have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by omega : X 0 = 0 ∨ X 0 = 1) with h0 | h0
      · left; ext v; fin_cases v; simp [h0]
      · right; ext v; fin_cases v; simp [h0]
    have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ 1) :=
      fun h ↦ absurd (congr_fun h 0) (by decide)
    rw [huniv, Finset.sum_pair hne]
    have h0mem : (fun _ : Fin 1 ↦ (0 : Fin 2)) ∈ C := (hC _).mpr rfl
    have h1mem : (fun _ : Fin 1 ↦ (1 : Fin 2)) ∉ C := by simp [hC]
    simp [catProb_def, h0mem, h1mem]
  exact ⟨h1, by rw [catEventProb_compl (fun X ↦ X ∈ C) hq, h1]⟩

/-- Counterexamples refuting the literal non-binary random-sampling quality guarantee
(`A07theor.tex`):
1. With $c = 2$, $\beta = 1$, $\varepsilon = 1$, $t = 1/2$, and $p_{0, 0} = 1/4$, both
   $\tilde{f}(p) < \beta$ ($3/4 < 1$) and $(1 - t)\varepsilon < \beta$ ($1/2 < 1$) hold, yet
   $\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] = 1/4 < 1/2 = t$.
2. Even assuming $\tilde{f}(p) \le (1 - t)\varepsilon$, when $\varepsilon > \beta$ ($\beta = 1$,
   $\varepsilon = 2$, $t = 3/4$, $p_{0, 0} = 3/5$),
   $\tilde{f}(p) = 2/5 \le 1/2 = (1 - t)\varepsilon < \beta$,
   yet $\Pr_{X \sim p}[f(X) < \varepsilon \land X \in \mathcal{C}] = 3/5 < 3/4 = t$. -/
theorem egn_orig_counterexample_nonbin :
    (∃ (f : (Fin 1 → Fin 2) → ℝ) (ftilde : (Fin 1 → Fin 2 → ℝ) → ℝ)
        (C : Set (Fin 1 → Fin 2)) (_ : DecidablePred (· ∈ C))
        (β ε t : ℝ) (p : Fin 1 → Fin 2 → ℝ),
        (∀ X, 0 ≤ f X) ∧
        (∀ X ∈ C, f X < β) ∧
        0 < ε ∧ t ∈ Set.Ioc 0 1 ∧ (1 - t) * ε < β ∧
        isRowStochastic p ∧
        (∀ q : Fin 1 → Fin 2 → ℝ, isRowStochastic q →
          catExp f q + β * catEventProb (fun X ↦ X ∉ C) q ≤ ftilde q) ∧
        ftilde p < β ∧
        ¬ (t ≤ catEventProb (fun X ↦ f X < ε ∧ X ∈ C) p)) ∧
    (∃ (f : (Fin 1 → Fin 2) → ℝ) (ftilde : (Fin 1 → Fin 2 → ℝ) → ℝ)
        (C : Set (Fin 1 → Fin 2)) (_ : DecidablePred (· ∈ C))
        (β ε t : ℝ) (p : Fin 1 → Fin 2 → ℝ),
        (∀ X, 0 ≤ f X) ∧
        (∀ X ∈ C, f X < β) ∧
        0 < ε ∧ t ∈ Set.Ioc 0 1 ∧ (1 - t) * ε < β ∧
        isRowStochastic p ∧
        (∀ q : Fin 1 → Fin 2 → ℝ, isRowStochastic q →
          catExp f q + β * catEventProb (fun X ↦ X ∉ C) q ≤ ftilde q) ∧
        ftilde p ≤ (1 - t) * ε ∧
        ¬ (t ≤ catEventProb (fun X ↦ f X < ε ∧ X ∈ C) p)) := by
  let f : (Fin 1 → Fin 2) → ℝ := fun _ ↦ 0
  let C : Set (Fin 1 → Fin 2) := {X | X 0 = 0}
  let hdec : DecidablePred (· ∈ C) := fun X ↦ inferInstanceAs (Decidable (X 0 = 0))
  let ftilde : (Fin 1 → Fin 2 → ℝ) → ℝ := fun q ↦ 1 - q 0 0
  have hC_iff : ∀ X : Fin 1 → Fin 2, X ∈ C ↔ X 0 = 0 := fun _ ↦ Iff.rfl
  have hub1 : ∀ q : Fin 1 → Fin 2 → ℝ, isRowStochastic q →
      catExp f q + 1 * catEventProb (fun X ↦ X ∉ C) q ≤ ftilde q := by
    intro q hq
    rw [show f = 0 from rfl, catExp_zero, (fin1_fin2_eventProb_eq hC_iff hq).2]
    simp [ftilde]
  let p1 : Fin 1 → Fin 2 → ℝ := fun _ r ↦ if r = 0 then 1 / 4 else 3 / 4
  have hp1 : isRowStochastic p1 := ⟨fun _ r ↦ by fin_cases r <;> norm_num [p1],
    fun _ ↦ by simp [p1, Fin.sum_univ_two]; norm_num⟩
  let p2 : Fin 1 → Fin 2 → ℝ := fun _ r ↦ if r = 0 then 3 / 5 else 2 / 5
  have hp2 : isRowStochastic p2 := ⟨fun _ r ↦ by fin_cases r <;> norm_num [p2],
    fun _ ↦ by simp [p2, Fin.sum_univ_two]; norm_num⟩
  constructor
  · refine ⟨f, ftilde, C, hdec, 1, 1, 1 / 2, p1,
      fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [f], by norm_num, ⟨by norm_num, by norm_num⟩,
      by norm_num, hp1, hub1, by norm_num [ftilde, p1], ?_⟩
    have hev : catEventProb (fun X ↦ f X < 1 ∧ X ∈ C) p1 =
        catEventProb (fun X ↦ X ∈ C) p1 := by
      simp only [catEventProb_eq_catExp, catExp_eq_sum, f]; norm_num
    rw [hev, (fin1_fin2_eventProb_eq hC_iff hp1).1]
    norm_num [p1]
  · refine ⟨f, ftilde, C, hdec, 1, 2, 3 / 4, p2,
      fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [f], by norm_num, ⟨by norm_num, by norm_num⟩,
      by norm_num, hp2, hub1, by norm_num [ftilde, p2], ?_⟩
    have hev : catEventProb (fun X ↦ f X < 2 ∧ X ∈ C) p2 =
        catEventProb (fun X ↦ X ∈ C) p2 := by
      simp only [catEventProb_eq_catExp, catExp_eq_sum, f]; norm_num
    rw [hev, (fin1_fin2_eventProb_eq hC_iff hp2).1]
    norm_num [p2]

end RandomSampling

end Papers.arxiv_2405_08424
