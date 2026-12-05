module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v1), https://arxiv.org/abs/2404.07079v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07079.GreedyBackbone

/-!
# Backbone Weights and Random-Current Factorization Properties

Backbone weights $\rho_U(\omega)$, the hyperbolic product identity, the
consistent-path expansion $\langle \sigma_x \sigma_y \rangle_U = \sum_{\omega \in C_{xy}(U)}
\rho_U(\omega)$, the $\tanh$ product upper bound,
monotonicity under edge-set restriction $\rho_{E_N}(\omega) \le \rho_U(\omega)$,
and path-concatenation factorization $\rho_{E_N}(\omega_1 \circ \omega_2) =
\rho_{E_N}(\omega_1) \rho_{E_N \setminus \omega_1^*}(\omega_2)$.

## Main declarations
- `Papers.arxiv_2404_07079.usedEdges`,
  `Papers.arxiv_2404_07079.canceledEdges`,
  `Papers.arxiv_2404_07079.EvenOnEdges`,
  `Papers.arxiv_2404_07079.backboneWeight`,
  `Papers.arxiv_2404_07079.backboneWeight_nonneg`,
  `Papers.arxiv_2404_07079.backboneWeight_le_prod_tanh`,
  `Papers.arxiv_2404_07079.backboneWeight_eq_prod_tanh_cosh_mul_div`,
  `Papers.arxiv_2404_07079.subTwoPointCorr_eq_sum_backboneWeight`,
  `Papers.arxiv_2404_07079.backboneWeight_le_of_subset`,
  `Papers.arxiv_2404_07079.backboneWeight_append`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v1`):
- Section 3: backbone expansion, weight formula, and $\tanh$ product bound.
- Section 4: edge-restriction inequality and path-concatenation identity.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

section BackboneWeights

/-- Edges in $U \subseteq E_N$ traversed by the path `ω`. -/
noncomputable def usedEdges {d s N : ℕ} (U : Finset (Edge d s N))
    (ω : List (BoxSite d s N)) : Finset (Edge d s N) :=
  U.filter fun e ↦ e.ends ∈ pathEdges ω

/-- Definitional unfolding of `usedEdges`. -/
lemma usedEdges_def {d s N : ℕ} (U : Finset (Edge d s N)) (ω : List (BoxSite d s N)) :
    usedEdges U ω = U.filter fun e ↦ e.ends ∈ pathEdges ω := rfl

/-- Edges in $U \subseteq E_N$ canceled by the path `ω` ($\omega^* \cap U$). -/
noncomputable def canceledEdges {d s N : ℕ} (U : Finset (Edge d s N))
    (ω : List (BoxSite d s N)) : Finset (Edge d s N) :=
  U.filter fun e ↦ e.ends ∈ pathCanceled ω

/-- Definitional unfolding of `canceledEdges`. -/
lemma canceledEdges_def {d s N : ℕ} (U : Finset (Edge d s N)) (ω : List (BoxSite d s N)) :
    canceledEdges U ω = U.filter fun e ↦ e.ends ∈ pathCanceled ω := rfl

/-- Every edge used by `ω` is canceled by `ω`. -/
lemma usedEdges_subset_canceledEdges {d s N : ℕ} (U : Finset (Edge d s N))
    (ω : List (BoxSite d s N)) : usedEdges U ω ⊆ canceledEdges U ω := by
  intro e he
  obtain ⟨heU, hep⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heU, mem_pathCanceled_of_mem_pathEdges hep⟩

/-- `usedEdges U ω` is a subset of `U`. -/
lemma usedEdges_subset {d s N : ℕ} (U : Finset (Edge d s N)) (ω : List (BoxSite d s N)) :
    usedEdges U ω ⊆ U :=
  Finset.filter_subset _ U

/-- `canceledEdges U ω` is a subset of `U`. -/
lemma canceledEdges_subset {d s N : ℕ} (U : Finset (Edge d s N)) (ω : List (BoxSite d s N)) :
    canceledEdges U ω ⊆ U :=
  Finset.filter_subset _ U

/-- For a consistent path `ω` in $W \subseteq U$, `usedEdges U ω = usedEdges W ω`. -/
lemma usedEdges_eq_of_subset {d s N : ℕ} {W U : Finset (Edge d s N)} (hWU : W ⊆ U)
    {x y : BoxSite d s N} {ω : List (BoxSite d s N)} (hω : ω ∈ consistentPaths W x y) :
    usedEdges U ω = usedEdges W ω := by
  rw [mem_consistentPaths] at hω
  ext e
  simp only [usedEdges_def, Finset.mem_filter]
  refine ⟨fun ⟨_, hep⟩ ↦ ?_, fun ⟨heW, hep⟩ ↦ ⟨hWU heW, hep⟩⟩
  obtain ⟨i, hi, heq⟩ := (mem_pathEdges_iff ω _).mp hep
  obtain ⟨e', he'W, he'eq⟩ := mem_edgePairSet.mp (heq ▸ (hω.2.2.2 i hi).1)
  have he_eq : e = e' := edgeEnds_injective he'eq.symm
  exact ⟨he_eq ▸ he'W, hep⟩

/-- Predicate asserting that a current $\eta$ takes even values on every edge in $S$. -/
def EvenOnEdges {d s N : ℕ} (S : Finset (Edge d s N)) (η : Edge d s N → ℕ) : Prop :=
  ∀ e ∈ S, Even (η e)

/-- Backbone weight $\rho_U(\omega)$ defined in equation `\eqref{eq:rho}`:
$$\rho_U(\omega) = \left(\prod_{b \in \omega} \tanh(J_b)\right)
  \frac{\sum_{\partial\eta = \emptyset,\, \eta \text{ even on } \omega^*} W_U(\eta)}
       {Z_U^\emptyset(J_d, J_s)}.$$ -/
noncomputable def backboneWeight {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (ω : List (BoxSite d s N)) : ℝ :=
  (∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e)) *
    (∑' η : Edge d s N → ℕ,
      Set.indicator {η | subCurrentSources η = ∅ ∧ EvenOnEdges (canceledEdges U ω) η}
        (subCurrentWeight U J_d J_s) η) /
    subCurrentPartition U J_d J_s ∅

/-- Definitional unfolding of `backboneWeight`. -/
lemma backboneWeight_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (ω : List (BoxSite d s N)) :
    backboneWeight U J_d J_s ω =
      (∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e)) *
        (∑' η : Edge d s N → ℕ,
          Set.indicator {η | subCurrentSources η = ∅ ∧ EvenOnEdges (canceledEdges U ω) η}
            (subCurrentWeight U J_d J_s) η) /
        subCurrentPartition U J_d J_s ∅ := rfl

private lemma norm_ite_zero_le (P : Prop) [Decidable P] (x : ℝ) :
    ‖if P then x else 0‖ ≤ ‖x‖ := by
  split_ifs <;> simp

private lemma summable_pow_div_factorial_norm (x : ℝ) :
    Summable fun k : ℕ ↦ ‖x ^ k / (Nat.factorial k : ℝ)‖ :=
  (Real.summable_pow_div_factorial |x|).congr fun n ↦ by
    simp [norm_div, norm_pow]

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_of_nonneg hx) (Real.cosh_pos x).le

private lemma summable_subCurrentWeight_indicator {d s N : ℕ} (U : Finset (Edge d s N))
    (J_d J_s : ℝ) (P : (Edge d s N → ℕ) → Prop) [DecidablePred P] :
    Summable fun η : Edge d s N → ℕ ↦ if P η then subCurrentWeight U J_d J_s η else 0 :=
  Summable.of_norm_bounded
    (summable_currentWeight_norm (restrictCoupling (anisoCoupling J_d J_s) U))
    fun _ ↦ norm_ite_zero_le _ _

/-- Nonnegativity of `backboneWeight U J_d J_s ω` for $0 \le J_d, J_s$. -/
lemma backboneWeight_nonneg {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (ω : List (BoxSite d s N)) :
    0 ≤ backboneWeight U J_d J_s ω := by
  rw [backboneWeight_def]
  refine div_nonneg (mul_nonneg ?_ ?_) (subCurrentPartition_empty_pos U hJd hJs).le
  · exact Finset.prod_nonneg fun e _ ↦
      tanh_nonneg_of_nonneg (anisoCoupling_nonneg hJd hJs e)
  · exact tsum_nonneg fun η ↦
      Set.indicator_nonneg (fun x _ ↦ subCurrentWeight_nonneg U hJd hJs x) η

/-- Upper bound `\eqref{prot}`: $\rho_U(\omega) \le \prod_{b \in \omega} \tanh(J_b)$ for
$0 \le J_d, J_s$. -/
theorem backboneWeight_le_prod_tanh {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (ω : List (BoxSite d s N)) :
    backboneWeight U J_d J_s ω ≤ ∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e) := by
  classical
  rw [backboneWeight_def, div_le_iff₀ (subCurrentPartition_empty_pos U hJd hJs)]
  have hprod_nn : 0 ≤ ∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e) :=
    Finset.prod_nonneg fun e _ ↦ tanh_nonneg_of_nonneg (anisoCoupling_nonneg hJd hJs e)
  refine mul_le_mul_of_nonneg_left ?_ hprod_nn
  rw [subCurrentPartition_def, currentPartition_def]
  refine Summable.tsum_le_tsum (fun η ↦ ?_)
    (Summable.of_norm_bounded
      (summable_currentWeight_norm (restrictCoupling (anisoCoupling J_d J_s) U))
      fun _ ↦ by simp only [Set.indicator_apply]; exact norm_ite_zero_le _ _)
    (summable_subCurrentWeight_indicator U J_d J_s _)
  by_cases h1 : subCurrentSources η = ∅ ∧ EvenOnEdges (canceledEdges U ω) η
  · rw [Set.indicator_of_mem h1, ← subCurrentSources_def, ← subCurrentWeight_def]
    simp [h1.1]
  · rw [Set.indicator_of_notMem h1, ← subCurrentSources_def, ← subCurrentWeight_def]
    split_ifs
    · exact subCurrentWeight_nonneg U hJd hJs η
    · exact le_rfl

private def edgeSplitEquiv {d s N : ℕ} (W : Finset (Edge d s N)) :
    (Edge d s N → ℕ) ≃ (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ) where
  toFun η := (fun e ↦ η e.1, fun e ↦ η e.1)
  invFun p e := if he : e ∈ W then p.1 ⟨e, he⟩ else p.2 ⟨e, he⟩
  left_inv η := funext fun e ↦ by dsimp only; split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun ⟨e, he⟩ ↦ by dsimp only; simp [he])
    (funext fun ⟨e, he⟩ ↦ by dsimp only; simp [he])

private lemma subCurrentWeight_split {d s N : ℕ} {W U : Finset (Edge d s N)} (hWU : W ⊆ U)
    (J_d J_s : ℝ) (p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ)) :
    subCurrentWeight U J_d J_s ((edgeSplitEquiv W).symm p) =
      currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) p.1 *
        currentWeight (fun e : {e : Edge d s N // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2 := by
  rw [subCurrentWeight_def, currentWeight_def, currentWeight_def, currentWeight_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Edge d s N ↦ e ∈ W)]
  congr 1
  · refine Finset.prod_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : W))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
      (fun e he ↦ ?_)
    have heW : e ∈ W := (Finset.mem_filter.mp he).2
    simp [edgeSplitEquiv, restrictCoupling_def, heW, hWU heW]
  · refine Finset.prod_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : {e // e ∉ W}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
      (fun e he ↦ ?_)
    have heW : e ∉ W := (Finset.mem_filter.mp he).2
    simp [edgeSplitEquiv, heW]

private lemma subCurrentSources_split {d s N : ℕ} (W : Finset (Edge d s N))
    (p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ)) :
    subCurrentSources ((edgeSplitEquiv W).symm p) =
      symmDiff (currentSources (fun e : W ↦ Edge.ends e.1) p.1)
        (currentSources (fun e : {e : Edge d s N // e ∉ W} ↦ Edge.ends e.1) p.2) := by
  ext v
  rw [subCurrentSources_def, mem_currentSources_iff, Finset.mem_symmDiff,
    mem_currentSources_iff, mem_currentSources_iff, currentDegree_def, currentDegree_def,
    currentDegree_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Edge d s N ↦ e ∈ W)]
  have hs1 : (∑ e ∈ Finset.univ.filter (fun e : Edge d s N ↦ e ∈ W),
        (edgeSplitEquiv W).symm p e * edgeIncidence v e.ends) =
      ∑ e : W, p.1 e * edgeIncidence v e.1.ends := by
    refine Finset.sum_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : W))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
      (fun e he ↦ ?_)
    simp [edgeSplitEquiv, (Finset.mem_filter.mp he).2]
  have hs2 : (∑ e ∈ Finset.univ.filter (fun e : Edge d s N ↦ e ∉ W),
        (edgeSplitEquiv W).symm p e * edgeIncidence v e.ends) =
      ∑ e : {e : Edge d s N // e ∉ W}, p.2 e * edgeIncidence v e.1.ends := by
    refine Finset.sum_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : {e // e ∉ W}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
      (fun e he ↦ ?_)
    simp [edgeSplitEquiv, (Finset.mem_filter.mp he).2]
  rw [hs1, hs2, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
  omega

private lemma summable_split_prod_norm {d s N : ℕ} (W U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    Summable fun p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ) ↦
      ‖currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) p.1 *
        currentWeight (fun e : {e : Edge d s N // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2‖ :=
  (summable_mul_of_summable_norm
    ((summable_currentWeight_norm (fun e : W ↦ anisoCoupling J_d J_s e.1)).congr fun _ ↦
      (Real.norm_of_nonneg (norm_nonneg _)).symm)
    ((summable_currentWeight_norm (fun e : {e : Edge d s N // e ∉ W} ↦
      restrictCoupling (anisoCoupling J_d J_s) U e.1)).congr fun _ ↦
      (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun _ ↦ (norm_mul _ _).symm

private lemma subCurrentPartition_sdiff_eq {d s N : ℕ} (W U : Finset (Edge d s N))
    (J_d J_s : ℝ) (B : Finset (BoxSite d s N)) :
    subCurrentPartition (U \ W) J_d J_s B =
      currentPartition (fun e : {e : Edge d s N // e ∉ W} ↦ Edge.ends e.1)
        (fun e : {e : Edge d s N // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) B := by
  classical
  rw [subCurrentPartition_def, currentPartition_def, ← (edgeSplitEquiv W).symm.tsum_eq]
  have hterm : ∀ p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ),
      (if currentSources Edge.ends ((edgeSplitEquiv W).symm p) = B
       then currentWeight (restrictCoupling (anisoCoupling J_d J_s) (U \ W))
         ((edgeSplitEquiv W).symm p) else 0) =
      if p.1 = 0 ∧ currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) p.2 = B
      then currentWeight (fun e : {e // e ∉ W} ↦
        restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2 else 0 := by
    rintro ⟨η₁, η₂⟩
    have hw : currentWeight (restrictCoupling (anisoCoupling J_d J_s) (U \ W))
        ((edgeSplitEquiv W).symm (η₁, η₂)) =
        (if η₁ = 0 then 1 else 0) *
          currentWeight (fun e : {e // e ∉ W} ↦
            restrictCoupling (anisoCoupling J_d J_s) U e.1) η₂ := by
      rw [currentWeight_def, currentWeight_def,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Edge d s N ↦ e ∈ W)]
      congr 1
      · by_cases h0 : η₁ = 0
        · simp only [h0, ↓reduceIte]
          refine Finset.prod_eq_one fun e he ↦ ?_
          simp [edgeSplitEquiv, (Finset.mem_filter.mp he).2]
        · simp only [h0, ↓reduceIte]
          have hex : ∃ e₀ : W, η₁ e₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 (funext hall)
          obtain ⟨⟨e₀, he₀W⟩, hne0⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀W⟩) ?_
          simp [edgeSplitEquiv, restrictCoupling_def, he₀W, hne0]
      · refine Finset.prod_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : {e // e ∉ W}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.mk.inj h)
          (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
          (fun e he ↦ ?_)
        have heW : e ∉ W := (Finset.mem_filter.mp he).2
        simp [edgeSplitEquiv, restrictCoupling_def, heW]
    rw [hw, ← subCurrentSources_def, subCurrentSources_split]
    by_cases h0 : η₁ = 0
    · subst h0
      simp only [currentSources_zero, ← Finset.bot_eq_empty, bot_symmDiff, ↓reduceIte, one_mul,
        true_and]
    · simp [h0]
  simp_rw [hterm]
  have hsumm_p : Summable fun p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ) ↦
      if p.1 = 0 ∧ currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) p.2 = B
      then currentWeight (fun e : {e // e ∉ W} ↦
        restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2 else 0 := by
    refine Summable.of_norm_bounded (summable_split_prod_norm W U J_d J_s) fun p ↦ ?_
    split_ifs with hp
    · simp [hp.1, currentWeight_zero]
    · simp only [norm_zero]; positivity
  rw [hsumm_p.tsum_prod,
    tsum_eq_single (0 : W → ℕ) (fun η₁ hne ↦ by simp only [hne, false_and, ↓reduceIte, tsum_zero]),
    currentPartition_def]
  refine tsum_congr fun η₂ ↦ ?_
  simp

private lemma tsum_subCurrentWeight_split {d s N : ℕ} {W U : Finset (Edge d s N)} (hWU : W ⊆ U)
    (J_d J_s : ℝ) (A : Finset (BoxSite d s N)) (P : (W → ℕ) → Prop) [DecidablePred P] :
    (∑' η : Edge d s N → ℕ,
      if subCurrentSources η = A ∧ P (fun e : W ↦ η e.1)
      then subCurrentWeight U J_d J_s η else 0) =
    ∑' η₁ : W → ℕ,
      if P η₁ then
        currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) η₁ *
          subCurrentPartition (U \ W) J_d J_s
            (symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) η₁))
      else 0 := by
  classical
  rw [← (edgeSplitEquiv W).symm.tsum_eq]
  have hterm : ∀ p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ),
      (if subCurrentSources ((edgeSplitEquiv W).symm p) = A ∧
          P (fun e : W ↦ (edgeSplitEquiv W).symm p e.1)
       then subCurrentWeight U J_d J_s ((edgeSplitEquiv W).symm p) else 0) =
      if P p.1 ∧ currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) p.2 =
          symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) p.1)
      then currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) p.1 *
        currentWeight (fun e : {e // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2 else 0 := by
    rintro ⟨η₁, η₂⟩
    have hp1 : (fun e : W ↦ (edgeSplitEquiv W).symm (η₁, η₂) e.1) = η₁ :=
      funext fun ⟨e, he⟩ ↦ by simp [edgeSplitEquiv, he]
    rw [hp1, subCurrentSources_split, subCurrentWeight_split hWU]
    have hiff : symmDiff (currentSources (fun e : W ↦ Edge.ends e.1) η₁)
          (currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) η₂) = A ↔
        currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) η₂ =
          symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) η₁) := by
      set S₁ := currentSources (fun e : W ↦ Edge.ends e.1) η₁
      set S₂ := currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) η₂
      constructor
      · intro h
        rw [← h, symmDiff_comm, symmDiff_symmDiff_cancel_left]
      · intro h
        rw [h, symmDiff_comm A S₁, symmDiff_symmDiff_cancel_left]
    by_cases hP : P η₁
    · simp only [hP, true_and, and_true, hiff]
    · simp only [hP, false_and, and_false, ↓reduceIte]
  simp_rw [hterm]
  have hprod_sum : (∑' p : (W → ℕ) × ({e : Edge d s N // e ∉ W} → ℕ),
      if P p.1 ∧ currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) p.2 =
          symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) p.1)
      then currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) p.1 *
        currentWeight (fun e : {e // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) p.2 else 0) =
    ∑' (η₁ : W → ℕ) (η₂ : {e : Edge d s N // e ∉ W} → ℕ),
      if P η₁ ∧ currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) η₂ =
          symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) η₁)
      then currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) η₁ *
        currentWeight (fun e : {e // e ∉ W} ↦
          restrictCoupling (anisoCoupling J_d J_s) U e.1) η₂ else 0 :=
    (Summable.of_norm_bounded (summable_split_prod_norm W U J_d J_s) fun _ ↦
      norm_ite_zero_le _ _).tsum_prod
  rw [hprod_sum]
  refine tsum_congr fun η₁ ↦ ?_
  by_cases hP : P η₁
  · simp only [hP, true_and, ↓reduceIte]
    rw [subCurrentPartition_sdiff_eq W U J_d J_s
      (symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) η₁)),
      currentPartition_def, ← tsum_mul_left]
    refine tsum_congr fun η₂ ↦ ?_
    by_cases hsrc₂ : currentSources (fun e : {e // e ∉ W} ↦ Edge.ends e.1) η₂ =
        symmDiff A (currentSources (fun e : W ↦ Edge.ends e.1) η₁)
    · simp only [hsrc₂, ↓reduceIte]
    · simp only [hsrc₂, ↓reduceIte, mul_zero]
  · simp only [hP, false_and, ↓reduceIte, tsum_zero]

private def finSuccEquiv (d : ℕ) : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
  ⟨fun n ↦ (n 0, fun i ↦ n i.succ), fun p ↦ Fin.cons p.1 p.2,
   fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ Prod.ext rfl rfl⟩

private lemma summable_fin_prod_norm :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℝ), (∀ i, Summable fun k : ℕ ↦ ‖f i k‖) →
      Summable fun n : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (n i)‖
  | 0, _, _ => (hasSum_fintype _).summable
  | d + 1, f, hf =>
    ((finSuccEquiv d).summable_iff.mpr (summable_mul_of_summable_norm
      ((hf 0).congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      ((summable_fin_prod_norm (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).congr fun _ ↦
        (Real.norm_of_nonneg (norm_nonneg _)).symm))).congr fun n ↦ by
      change ‖f 0 (n 0)‖ * ‖∏ i : Fin d, f i.succ (n i.succ)‖ = _
      rw [← norm_mul, Fin.prod_univ_succ]

private lemma tsum_fin_prod :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℝ), (∀ i, Summable fun k : ℕ ↦ ‖f i k‖) →
      ∑' n : Fin d → ℕ, ∏ i : Fin d, f i (n i) = ∏ i : Fin d, ∑' k : ℕ, f i k
  | 0, _, _ => by rw [tsum_fintype]; simp
  | d + 1, f, hf => by
    rw [show (fun n : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (n i)) =
        fun n ↦ (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
          (finSuccEquiv d n) from funext fun _ ↦ Fin.prod_univ_succ _,
      (finSuccEquiv d).tsum_eq (fun p ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)),
      ← tsum_mul_tsum_of_summable_norm (hf 0)
        (summable_fin_prod_norm (fun i ↦ f i.succ) (fun i ↦ hf i.succ)),
      tsum_fin_prod (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

private lemma tsum_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable fun k : ℕ ↦ ‖f i k‖) :
    ∑' n : ι → ℕ, ∏ i : ι, f i (n i) = ∏ i : ι, ∑' k : ℕ, f i k := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let eA : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have h1 : (∑' n : ι → ℕ, ∏ i : ι, f i (n i)) =
      ∑' n : ι → ℕ, (fun m : Fin (Fintype.card ι) → ℕ ↦ ∏ i, f (e.symm i) (m i)) (eA n) :=
    tsum_congr fun n ↦ (e.symm.prod_comp (fun i ↦ f i (n i))).symm
  rw [h1, eA.tsum_eq (fun m : Fin (Fintype.card ι) → ℕ ↦ ∏ i, f (e.symm i) (m i)),
    tsum_fin_prod _ (fun i ↦ hf (e.symm i))]
  exact e.symm.prod_comp (fun i ↦ ∑' k : ℕ, f i k)

private lemma tsum_evenOnEdges_eq {d s N : ℕ} {W U : Finset (Edge d s N)} (hWU : W ⊆ U)
    (J_d J_s : ℝ) :
    (∑' η : Edge d s N → ℕ,
      Set.indicator {η | subCurrentSources η = ∅ ∧ EvenOnEdges W η}
        (subCurrentWeight U J_d J_s) η) =
    (∏ e ∈ W, Real.cosh (anisoCoupling J_d J_s e)) *
      subCurrentPartition (U \ W) J_d J_s ∅ := by
  classical
  have h1 := tsum_subCurrentWeight_split hWU J_d J_s ∅ (fun η₁ : W → ℕ ↦ ∀ e : W, Even (η₁ e))
  dsimp only at h1
  have hp_iff : ∀ η : Edge d s N → ℕ,
      EvenOnEdges W η ↔ ∀ e : W, Even (η e.1) :=
    fun η ↦ ⟨fun h ⟨e, he⟩ ↦ h e he, fun h e he ↦ h ⟨e, he⟩⟩
  have hrew1 : (∑' η : Edge d s N → ℕ,
      Set.indicator {η | subCurrentSources η = ∅ ∧ EvenOnEdges W η}
        (subCurrentWeight U J_d J_s) η) =
    ∑' η : Edge d s N → ℕ,
      if subCurrentSources η = ∅ ∧ ∀ e : W, Even (η e.1)
      then subCurrentWeight U J_d J_s η else 0 := by
    refine tsum_congr fun η ↦ ?_
    simp [Set.indicator_apply, hp_iff η]
  rw [hrew1, h1]
  have hterm : ∀ η₁ : W → ℕ,
      (if ∀ e : W, Even (η₁ e)
       then currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) η₁ *
         subCurrentPartition (U \ W) J_d J_s
           (symmDiff ∅ (currentSources (fun e : W ↦ Edge.ends e.1) η₁))
       else 0) =
      (∏ e : W, if Even (η₁ e)
        then (anisoCoupling J_d J_s e.1) ^ (η₁ e) / (Nat.factorial (η₁ e) : ℝ) else 0) *
        subCurrentPartition (U \ W) J_d J_s ∅ := by
    intro η₁
    by_cases hev : ∀ e : W, Even (η₁ e)
    · have hsrc0 : currentSources (fun e : W ↦ Edge.ends e.1) η₁ = ∅ := by
        ext v; simp only [mem_currentSources_iff, Finset.notMem_empty, iff_false,
          Nat.not_odd_iff_even, currentDegree_def]
        exact Finset.even_sum _ fun e _ ↦ (hev e).mul_right _
      simp only [hev, implies_true, hsrc0, symmDiff_self, Finset.bot_eq_empty, ↓reduceIte,
        currentWeight_def]
    · simp only [hev, ↓reduceIte]
      have hex : ∃ e₀ : W, ¬ Even (η₁ e₀) := by
        by_contra hall; push Not at hall; exact hev hall
      obtain ⟨e₀, he₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀]), zero_mul]
  simp_rw [hterm, tsum_mul_right,
    tsum_pi_prod (fun (e : W) (k : ℕ) ↦ if Even k
      then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0)
      (fun e ↦ Summable.of_norm_bounded (summable_pow_div_factorial_norm _) fun _ ↦ by
        rw [norm_norm]; exact norm_ite_zero_le _ _)]
  congr 1
  rw [← Finset.prod_coe_sort W fun e ↦ Real.cosh (anisoCoupling J_d J_s e)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact tsum_even_pow_div_factorial_eq_cosh _

/-- Exact hyperbolic formula `\eqref{eq:rho}` for the backbone weight $\rho_U(\omega)$. -/
theorem backboneWeight_eq_prod_tanh_cosh_mul_div {d s N : ℕ} (U : Finset (Edge d s N))
    (J_d J_s : ℝ) (ω : List (BoxSite d s N)) :
    backboneWeight U J_d J_s ω =
      (∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e)) *
        (∏ e ∈ canceledEdges U ω, Real.cosh (anisoCoupling J_d J_s e)) *
        (subCurrentPartition (U \ canceledEdges U ω) J_d J_s ∅ /
          subCurrentPartition U J_d J_s ∅) := by
  rw [backboneWeight_def, tsum_evenOnEdges_eq (canceledEdges_subset U ω) J_d J_s]
  ring

private lemma pathEdges_append_singleton {d s N : ℕ} (p : List (BoxSite d s N)) (hp : p ≠ [])
    (w : BoxSite d s N) :
    pathEdges (p ++ [w]) = pathEdges p ++ [s(p.getLast hp, w)] := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp [pathEdges_def]
    | cons b tl' =>
      have hne : b :: tl' ≠ [] := List.cons_ne_nil b tl'
      simp only [pathEdges_def, List.cons_append, List.tail_cons, List.zipWith_cons_cons,
        List.getLast_cons hne]
      exact congrArg (s(a, b) :: ·) (ih hne)

private lemma odd_edgeSetDegree_pathEdges_iff {d s N : ℕ} (U : Finset (Edge d s N))
    {x y : BoxSite d s N} {ω : List (BoxSite d s N)} (hω : ω ∈ consistentPaths U x y)
    (v : BoxSite d s N) :
    Odd ((Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
        b ∈ (pathEdges ω).toFinset ∧ v ∈ b).card) ↔
      v ∈ symmDiff ({x} : Finset (BoxSite d s N)) {y} := by
  rw [mem_consistentPaths] at hω
  have hnodup := nodup_pathEdges_of_isConsistentPath hω
  have hsub : (pathEdges ω).toFinset ⊆ edgePairSet U := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff ω b).mp (List.mem_toFinset.mp hb)
    exact (hω.2.2.2 i hi).1
  suffices h : ∀ (p : List (BoxSite d s N)) (z : BoxSite d s N),
      p.head? = some x → p.getLast? = some z →
      (pathEdges p).Nodup → (pathEdges p).toFinset ⊆ edgePairSet U →
      (Odd ((Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
          b ∈ (pathEdges p).toFinset ∧ v ∈ b).card) ↔
        v ∈ symmDiff ({x} : Finset (BoxSite d s N)) {z}) from
    h ω y hω.1 hω.2.1 hnodup hsub
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ hh; simp at hh
  | append_singleton q w ih =>
    intro z hh hlast hnd hs
    cases q with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq, List.getLast?_singleton]
        at hh hlast
      subst hh; subst hlast
      simp [pathEdges_def]
    | cons a tl =>
      have hw : w = z := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w [])] at hlast
        exact Option.some.inj hlast
      subst hw
      let q' := a :: tl
      have hq_ne : q' ≠ [] := List.cons_ne_nil a tl
      have hq_head : q'.head? = some x := by simpa [q'] using hh
      have hq_last : q'.getLast? = some (q'.getLast hq_ne) := List.getLast?_eq_some_getLast hq_ne
      let u := q'.getLast hq_ne
      have hpe : pathEdges (q' ++ [w]) = pathEdges q' ++ [s(u, w)] :=
        pathEdges_append_singleton q' hq_ne w
      have hnd_q : (pathEdges q').Nodup := by
        rw [hpe] at hnd; exact (List.nodup_append.mp hnd).1
      have hnot_q : s(u, w) ∉ (pathEdges q').toFinset := by
        rw [hpe, List.nodup_append] at hnd
        intro hm
        exact hnd.2.2 s(u, w) (List.mem_toFinset.mp hm) s(u, w)
          (List.mem_singleton.mpr rfl) rfl
      have hs_q : (pathEdges q').toFinset ⊆ edgePairSet U := by
        intro b hb; apply hs; rw [hpe]; simp [List.mem_toFinset.mp hb]
      have huw_in_U : s(u, w) ∈ edgePairSet U := by
        apply hs; rw [hpe]; simp
      obtain ⟨e_uw, _, he_uw⟩ := mem_edgePairSet.mp huw_in_U
      have huw_ne : u ≠ w := fun h ↦
        not_isDiag_edgeEnds e_uw (he_uw ▸ Sym2.mk_isDiag_iff.mpr h)
      have hfilt_eq : (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
            b ∈ (pathEdges (q' ++ [w])).toFinset ∧ v ∈ b) =
          insert s(u, w) (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
            b ∈ (pathEdges q').toFinset ∧ v ∈ b) ∨
          (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
            b ∈ (pathEdges (q' ++ [w])).toFinset ∧ v ∈ b) =
            (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges q').toFinset ∧ v ∈ b) := by
        by_cases hv : v ∈ s(u, w)
        · left; ext b; rw [hpe]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_insert]
          exact ⟨fun ⟨hb, hvb⟩ ↦ hb.elim (fun h ↦ Or.inr ⟨h, hvb⟩) (fun h ↦ Or.inl h),
            fun h ↦ h.elim (fun h ↦ ⟨Or.inr h, h ▸ hv⟩) (fun ⟨h, hvb⟩ ↦ ⟨Or.inl h, hvb⟩)⟩
        · right; ext b; rw [hpe]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
            Finset.mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ ↦ ⟨hb.elim id (fun h ↦ (hv (h ▸ hvb)).elim), hvb⟩,
            fun ⟨hb, hvb⟩ ↦ ⟨Or.inl hb, hvb⟩⟩
      have hih := ih u hq_head hq_last hnd_q hs_q
      by_cases hv : v ∈ s(u, w)
      · have hleft : (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges (q' ++ [w])).toFinset ∧ v ∈ b) =
            insert s(u, w) (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges q').toFinset ∧ v ∈ b) := by
          rcases hfilt_eq with h | h
          · exact h
          · exfalso
            have hm : s(u, w) ∈ Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
                b ∈ (pathEdges (q' ++ [w])).toFinset ∧ v ∈ b := by
              rw [hpe]; simp [hv]
            rw [h, Finset.mem_filter] at hm
            exact hnot_q hm.2.1
        rw [hleft, Finset.card_insert_of_notMem (fun hm ↦ hnot_q (Finset.mem_filter.mp hm).2.1),
          Nat.odd_add_one, hih]
        simp only [Sym2.mem_iff] at hv
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hvx : v = x <;> by_cases hvu : v = u <;> by_cases hvw : v = w <;> simp_all
      · have hright : (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges (q' ++ [w])).toFinset ∧ v ∈ b) =
            (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges q').toFinset ∧ v ∈ b) := by
          rcases hfilt_eq with h | h
          · exfalso
            have hm : s(u, w) ∈ insert s(u, w)
                (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
                  b ∈ (pathEdges q').toFinset ∧ v ∈ b) :=
              Finset.mem_insert_self _ _
            rw [← h, Finset.mem_filter] at hm
            exact hv hm.2.2
          · exact h
        rw [hright, hih]
        simp only [Sym2.mem_iff] at hv
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hvx : v = x <;> by_cases hvu : v = u <;> by_cases hvw : v = w <;> simp_all

private lemma edgeIncidence_edgeEnds_eq {d s N : ℕ} (v : BoxSite d s N) (e : Edge d s N) :
    edgeIncidence v e.ends = if v ∈ e.ends then 1 else 0 := by
  obtain ⟨ends, hadj⟩ := e
  induction ends using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ by
      subst h; exact not_isDiag_edgeEnds ⟨s(a, a), hadj⟩ (Sym2.mk_isDiag_iff.mpr rfl)
    simp only [edgeIncidence_mk, Sym2.mem_iff]
    by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all [eq_comm]

private lemma tsum_backbone_fiber_eq {d s N : ℕ} {U : Finset (Edge d s N)} {J_d J_s : ℝ}
    {x y : BoxSite d s N} {ω : List (BoxSite d s N)} (hω : ω ∈ consistentPaths U x y) :
    (∑' η : Edge d s N → ℕ,
      if subCurrentSources η = symmDiff {x} {y} ∧
          (∀ e ∉ U, η e = 0) ∧
          backbone U x y η = ω
      then subCurrentWeight U J_d J_s η else 0) =
    (∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e)) *
      (∏ e ∈ canceledEdges U ω, Real.cosh (anisoCoupling J_d J_s e)) *
      subCurrentPartition (U \ canceledEdges U ω) J_d J_s ∅ := by
  classical
  let W := canceledEdges U ω
  let P_W : (W → ℕ) → Prop := fun η₁ ↦
    (∀ e : W, e.1 ∈ usedEdges U ω → Odd (η₁ e)) ∧
    (∀ e : W, e.1 ∉ usedEdges U ω → Even (η₁ e))
  have h1 := tsum_subCurrentWeight_split (canceledEdges_subset U ω) J_d J_s (symmDiff {x} {y}) P_W
  have hrew : (∑' η : Edge d s N → ℕ,
      if subCurrentSources η = symmDiff {x} {y} ∧
          (∀ e ∉ U, η e = 0) ∧
          backbone U x y η = ω
      then subCurrentWeight U J_d J_s η else 0) =
    ∑' η : Edge d s N → ℕ,
      if subCurrentSources η = symmDiff {x} {y} ∧ P_W (fun e : W ↦ η e.1)
      then subCurrentWeight U J_d J_s η else 0 := by
    refine tsum_congr fun η ↦ ?_
    by_cases hsrc : subCurrentSources η = symmDiff {x} {y}
    · simp only [hsrc, true_and]
      by_cases hsupp : ∀ e ∉ U, η e = 0
      · have hpiff : ((∀ b ∈ pathEdges ω, Odd (pairCurrent U η b)) ∧
            (∀ b ∈ pathCanceled ω \ (pathEdges ω).toFinset, Even (pairCurrent U η b))) ↔
            P_W (fun e : W ↦ η e.1) := by
          refine ⟨fun ⟨hodd, heven⟩ ↦ ⟨fun ⟨e, heW⟩ heu ↦ ?_, fun ⟨e, heW⟩ heu ↦ ?_⟩,
            fun ⟨hodd, heven⟩ ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
          · have heU : e ∈ U := (Finset.mem_filter.mp heW).1
            have hep : e.ends ∈ pathEdges ω := (Finset.mem_filter.mp heu).2
            simpa [pairCurrent_edgeEnds heU] using hodd e.ends hep
          · have heU : e ∈ U := (Finset.mem_filter.mp heW).1
            have hec : e.ends ∈ pathCanceled ω := (Finset.mem_filter.mp heW).2
            have hnotp : e.ends ∉ (pathEdges ω).toFinset :=
              fun hm ↦ heu (Finset.mem_filter.mpr ⟨heU, List.mem_toFinset.mp hm⟩)
            simpa [pairCurrent_edgeEnds heU] using
              heven e.ends (Finset.mem_sdiff.mpr ⟨hec, hnotp⟩)
          · obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff ω b).mp hb
            obtain ⟨e, heU, heeq⟩ := mem_edgePairSet.mp ((mem_consistentPaths.mp hω).2.2.2 i hi).1
            have heb : e.ends ∈ pathEdges ω := heeq.symm ▸ hb
            rw [← heeq, pairCurrent_edgeEnds heU]
            exact hodd ⟨e, Finset.mem_filter.mpr ⟨heU, mem_pathCanceled_of_mem_pathEdges heb⟩⟩
              (Finset.mem_filter.mpr ⟨heU, heb⟩)
          · obtain ⟨hbc, hbne⟩ := Finset.mem_sdiff.mp hb
            by_cases hbU : b ∈ edgePairSet U
            · obtain ⟨e, heU, rfl⟩ := mem_edgePairSet.mp hbU
              rw [pairCurrent_edgeEnds heU]
              exact heven ⟨e, Finset.mem_filter.mpr ⟨heU, hbc⟩⟩
                (fun hm ↦ hbne (List.mem_toFinset.mpr (Finset.mem_filter.mp hm).2))
            · rw [pairCurrent_eq_zero_of_notMem hbU]
              exact Even.zero
        have hcond : ((∀ e ∉ U, η e = 0) ∧ backbone U x y η = ω) ↔ P_W (fun e : W ↦ η e.1) :=
          (and_iff_right hsupp).trans ((backbone_eq_iff hω hsupp hsrc).trans hpiff)
        exact if_congr hcond rfl rfl
      · simp only [hsupp, false_and, ↓reduceIte]
        have hw0 : subCurrentWeight U J_d J_s η = 0 := by
          by_contra hne; exact hsupp fun e he ↦ eq_zero_of_notMem_of_subCurrentWeight_ne_zero hne he
        split_ifs
        · exact hw0.symm
        · rfl
    · simp [hsrc]
  rw [hrew, h1]
  change (∑' η₁ : W → ℕ, _) = _
  have hterm : ∀ η₁ : W → ℕ,
      (if P_W η₁
       then currentWeight (fun e : W ↦ anisoCoupling J_d J_s e.1) η₁ *
         subCurrentPartition (U \ W) J_d J_s
           (symmDiff (symmDiff {x} {y}) (currentSources (fun e : W ↦ Edge.ends e.1) η₁))
       else 0) =
      (∏ e : W, if e.1 ∈ usedEdges U ω
        then if Odd (η₁ e) then (anisoCoupling J_d J_s e.1) ^ (η₁ e) / (Nat.factorial (η₁ e) : ℝ)
          else 0
        else if Even (η₁ e) then (anisoCoupling J_d J_s e.1) ^ (η₁ e) / (Nat.factorial (η₁ e) : ℝ)
          else 0) *
        subCurrentPartition (U \ W) J_d J_s ∅ := by
    intro η₁
    by_cases hP : P_W η₁
    · have hsrc_eq : currentSources (fun e : W ↦ Edge.ends e.1) η₁ = symmDiff {x} {y} := by
        ext v
        rw [mem_currentSources_iff, ← odd_edgeSetDegree_pathEdges_iff U hω v, currentDegree_def,
          Nat.odd_iff]
        have hmod : (∑ e : W, η₁ e * edgeIncidence v e.1.ends) % 2 =
            ((Finset.univ.filter fun e : W ↦
              e.1 ∈ usedEdges U ω ∧ v ∈ e.1.ends).card) % 2 := by
          rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
          congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [edgeIncidence_edgeEnds_eq]
          by_cases heu : e.1 ∈ usedEdges U ω
          · have hodd := hP.1 e heu
            by_cases hv : v ∈ e.1.ends
            · simp [heu, hv, Nat.odd_iff.mp hodd]
            · simp [heu, hv]
          · have hev := hP.2 e heu
            by_cases hv : v ∈ e.1.ends
            · simp [heu, hv, Nat.even_iff.mp hev]
            · simp [heu, hv]
        have hcard_eq : (Finset.univ.filter fun e : W ↦
              e.1 ∈ usedEdges U ω ∧ v ∈ e.1.ends).card =
            (Finset.univ.filter fun b : Sym2 (BoxSite d s N) ↦
              b ∈ (pathEdges ω).toFinset ∧ v ∈ b).card := by
          refine Finset.card_bij (fun (e : W) _ ↦ e.1.ends)
            (fun e he ↦ ?_)
            (fun e₁ _ e₂ _ heq ↦ Subtype.ext (edgeEnds_injective (d := d) (s := s) (N := N) heq))
            (fun b hb ↦ ?_)
          · obtain ⟨heu, hv⟩ := (Finset.mem_filter.mp he).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              List.mem_toFinset.mpr (Finset.mem_filter.mp heu).2, hv⟩
          · obtain ⟨hbp, hvb⟩ := (Finset.mem_filter.mp hb).2
            obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff ω b).mp (List.mem_toFinset.mp hbp)
            obtain ⟨e, heU, heeq⟩ := mem_edgePairSet.mp ((mem_consistentPaths.mp hω).2.2.2 i hi).1
            have hbp' : e.ends ∈ pathEdges ω := heeq.symm ▸ List.mem_toFinset.mp hbp
            refine ⟨⟨e, Finset.mem_filter.mpr ⟨heU, mem_pathCanceled_of_mem_pathEdges hbp'⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨heU, hbp'⟩, heeq.symm ▸ hvb⟩, heeq⟩
        rw [hmod, hcard_eq, ← Nat.odd_iff]
      simp only [hP, hsrc_eq, symmDiff_self, Finset.bot_eq_empty, ↓reduceIte, currentWeight_def]
      congr 1
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases heu : e.1 ∈ usedEdges U ω
      · simp [heu, hP.1 e heu]
      · simp [heu, hP.2 e heu]
    · simp only [hP, ↓reduceIte]
      have hex : ∃ e₀ : W, ¬ (if e₀.1 ∈ usedEdges U ω then Odd (η₁ e₀) else Even (η₁ e₀)) := by
        by_contra hall; push Not at hall
        exact hP ⟨fun e heu ↦ by simpa [heu] using hall e, fun e heu ↦ by simpa [heu] using hall e⟩
      obtain ⟨e₀, he₀⟩ := hex
      have hzero : (if e₀.1 ∈ usedEdges U ω
          then if Odd (η₁ e₀) then (anisoCoupling J_d J_s e₀.1) ^ (η₁ e₀) /
            (Nat.factorial (η₁ e₀) : ℝ) else 0
          else if Even (η₁ e₀) then (anisoCoupling J_d J_s e₀.1) ^ (η₁ e₀) /
            (Nat.factorial (η₁ e₀) : ℝ) else 0) = 0 := by
        by_cases heu : e₀.1 ∈ usedEdges U ω
        · simp only [heu, ↓reduceIte] at he₀ ⊢
          simp [he₀]
        · simp only [heu, ↓reduceIte] at he₀ ⊢
          simp [he₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ e₀) hzero, zero_mul]
  have hpi := tsum_pi_prod (fun (e : W) (k : ℕ) ↦ if e.1 ∈ usedEdges U ω
      then if Odd k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0
      else if Even k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0)
    (fun e ↦ Summable.of_norm_bounded (summable_pow_div_factorial_norm _) fun k ↦ by
      rw [norm_norm]
      by_cases heu : e.1 ∈ usedEdges U ω <;> simp only [heu, ↓reduceIte] <;>
        exact norm_ite_zero_le _ _)
  rw [tsum_congr hterm, tsum_mul_right, hpi]
  have hprod : (∏ e : W, ∑' k : ℕ, if e.1 ∈ usedEdges U ω
        then if Odd k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0
        else if Even k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0) =
      (∏ e ∈ usedEdges U ω, Real.tanh (anisoCoupling J_d J_s e)) *
        ∏ e ∈ W, Real.cosh (anisoCoupling J_d J_s e) := by
    have hsplit : (∏ e : W, ∑' k : ℕ, if e.1 ∈ usedEdges U ω
          then if Odd k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0
          else if Even k then (anisoCoupling J_d J_s e.1) ^ k / (Nat.factorial k : ℝ) else 0) =
        (∏ e ∈ usedEdges U ω, Real.sinh (anisoCoupling J_d J_s e)) *
          ∏ e ∈ W \ usedEdges U ω, Real.cosh (anisoCoupling J_d J_s e) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : W ↦ e.1 ∈ usedEdges U ω)]
      congr 1
      · refine Finset.prod_bij (fun e _ ↦ e.1)
          (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, usedEdges_subset_canceledEdges U ω he⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
          (fun e he ↦ ?_)
        have heu : e.1 ∈ usedEdges U ω := (Finset.mem_filter.mp he).2
        simp [heu, tsum_odd_pow_div_factorial_eq_sinh]
      · refine Finset.prod_bij (fun e _ ↦ e.1)
          (fun e he ↦ Finset.mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (Finset.mem_sdiff.mp he).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩, rfl⟩)
          (fun e he ↦ ?_)
        have heu : e.1 ∉ usedEdges U ω := (Finset.mem_filter.mp he).2
        simp [heu, tsum_even_pow_div_factorial_eq_cosh]
    rw [hsplit, ← Finset.prod_sdiff (usedEdges_subset_canceledEdges U ω), mul_left_comm,
      mul_comm (∏ x ∈ canceledEdges U ω \ usedEdges U ω, _), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  rw [hprod]

/-- **Backbone expansion**: for $0 \le J_d, J_s$,
$$\langle \sigma_x \sigma_y \rangle_U = \sum_{\omega \in C_{xy}(U)} \rho_U(\omega).$$ -/
theorem subTwoPointCorr_eq_sum_backboneWeight {d s N : ℕ} (U : Finset (Edge d s N))
    {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (x y : BoxSite d s N) :
    subTwoPointCorr U J_d J_s x y =
      ∑ ω ∈ consistentPaths U x y, backboneWeight U J_d J_s ω := by
  classical
  have _ := subCurrentPartition_empty_pos U hJd hJs
  rw [subTwoPointCorr_eq_div_subCurrentPartition, subCurrentPartition_def, currentPartition_def]
  have hpart : ∀ η : Edge d s N → ℕ,
      (if currentSources Edge.ends η = symmDiff {x} {y}
       then currentWeight (restrictCoupling (anisoCoupling J_d J_s) U) η else 0) =
      ∑ ω ∈ consistentPaths U x y,
        if subCurrentSources η = symmDiff {x} {y} ∧
            (∀ e ∉ U, η e = 0) ∧
            backbone U x y η = ω
        then subCurrentWeight U J_d J_s η else 0 := by
    intro η
    by_cases hsrc : subCurrentSources η = symmDiff {x} {y}
    · by_cases hsupp : ∀ e ∉ U, η e = 0
      · have hbb := backbone_mem_consistentPaths hsupp hsrc
        rw [Finset.sum_eq_single (backbone U x y η)
          (fun ω _ hne ↦ by simp [hne.symm])
          (fun hnot ↦ (hnot hbb).elim)]
        rw [subCurrentSources_def] at hsrc
        rw [subCurrentSources_def, subCurrentWeight_def]
        simp only [hsrc, iff_true_intro hsupp, and_true, ↓reduceIte]
      · have hw0 : subCurrentWeight U J_d J_s η = 0 := by
          by_contra hne; exact hsupp fun e he ↦ eq_zero_of_notMem_of_subCurrentWeight_ne_zero hne he
        rw [subCurrentSources_def] at hsrc
        rw [subCurrentWeight_def] at hw0
        rw [subCurrentSources_def, subCurrentWeight_def]
        simp only [hsrc, hsupp, hw0, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]
    · rw [subCurrentSources_def] at hsrc ⊢
      simp only [hsrc, ↓reduceIte, false_and, Finset.sum_const_zero]
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum (fun ω _ ↦ summable_subCurrentWeight_indicator U J_d J_s _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [tsum_backbone_fiber_eq hω, backboneWeight_eq_prod_tanh_cosh_mul_div, mul_div_assoc]

private lemma pathEdges_append_tail {d s N : ℕ} :
    ∀ (ω₁ ω₂ : List (BoxSite d s N)), ω₁ ≠ [] → ω₂ ≠ [] →
      ω₁.getLast? = ω₂.head? →
      pathEdges (ω₁ ++ ω₂.tail) = pathEdges ω₁ ++ pathEdges ω₂
  | [], _, h1, _, _ => (h1 rfl).elim
  | _, [], _, h2, _ => (h2 rfl).elim
  | [a], b :: tl, _, _, hlink => by
    simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hlink
    subst hlink
    simp [pathEdges_def]
  | a :: c :: tl₁, b :: tl₂, _, _, hlink => by
    have ih := pathEdges_append_tail (c :: tl₁) (b :: tl₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (by simpa using hlink)
    simpa [pathEdges_def] using ih

private lemma pathCanceled_append_tail {d s N : ℕ} :
    ∀ (ω₁ ω₂ : List (BoxSite d s N)), ω₁ ≠ [] → ω₂ ≠ [] →
      ω₁.getLast? = ω₂.head? →
      pathCanceled (ω₁ ++ ω₂.tail) = pathCanceled ω₁ ∪ pathCanceled ω₂
  | [], _, h1, _, _ => (h1 rfl).elim
  | _, [], _, h2, _ => (h2 rfl).elim
  | [a], b :: tl, _, _, hlink => by
    simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hlink
    subst hlink
    simp [pathCanceled_def]
  | a :: c :: tl₁, b :: tl₂, _, _, hlink => by
    have ih := pathCanceled_append_tail (c :: tl₁) (b :: tl₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (by simpa using hlink)
    simpa [pathCanceled_def, Finset.union_assoc] using congrArg (canceledBy a c ∪ ·) ih

/-- **Path concatenation identity** (Property b):
$$\rho_U(\omega_1 \circ \omega_2) = \rho_U(\omega_1)\, \rho_{U \setminus \omega_1^*}(\omega_2).$$ -/
theorem backboneWeight_append {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) {ω₁ ω₂ : List (BoxSite d s N)}
    (h1 : ω₁ ≠ []) (h2 : ω₂ ≠ []) (hlink : ω₁.getLast? = ω₂.head?)
    (hdisj : Disjoint (pathCanceled ω₁) (pathEdges ω₂).toFinset) :
    backboneWeight U J_d J_s (ω₁ ++ ω₂.tail) =
      backboneWeight U J_d J_s ω₁ *
        backboneWeight (U \ canceledEdges U ω₁) J_d J_s ω₂ := by
  have hpe := pathEdges_append_tail ω₁ ω₂ h1 h2 hlink
  have hpc := pathCanceled_append_tail ω₁ ω₂ h1 h2 hlink
  have hused_eq : usedEdges U (ω₁ ++ ω₂.tail) =
      usedEdges U ω₁ ∪ usedEdges (U \ canceledEdges U ω₁) ω₂ := by
    ext e
    simp only [usedEdges_def, canceledEdges_def, hpe, List.mem_append, Finset.mem_filter,
      Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨heU, hp1 | hp2⟩
      · exact Or.inl ⟨heU, hp1⟩
      · refine Or.inr ⟨⟨heU, fun hc ↦ ?_⟩, hp2⟩
        exact Finset.disjoint_left.mp hdisj hc.2 (List.mem_toFinset.mpr hp2)
    · rintro (⟨heU, hp1⟩ | ⟨⟨heU, _⟩, hp2⟩)
      · exact ⟨heU, Or.inl hp1⟩
      · exact ⟨heU, Or.inr hp2⟩
  have hused_disj : Disjoint (usedEdges U ω₁) (usedEdges (U \ canceledEdges U ω₁) ω₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hc1 : e ∈ canceledEdges U ω₁ := usedEdges_subset_canceledEdges U ω₁ he1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 hc1
  have hcanc_eq : canceledEdges U (ω₁ ++ ω₂.tail) =
      canceledEdges U ω₁ ∪ canceledEdges (U \ canceledEdges U ω₁) ω₂ := by
    ext e
    simp only [canceledEdges_def, hpc, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hcanc_disj : Disjoint (canceledEdges U ω₁)
      (canceledEdges (U \ canceledEdges U ω₁) ω₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 he1
  have hsdiff_eq : (U \ canceledEdges U ω₁) \ canceledEdges (U \ canceledEdges U ω₁) ω₂ =
      U \ canceledEdges U (ω₁ ++ ω₂.tail) := by
    ext e
    simp only [hcanc_eq, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hZ_ne : subCurrentPartition (U \ canceledEdges U ω₁) J_d J_s ∅ ≠ 0 :=
    (subCurrentPartition_empty_pos _ hJd hJs).ne'
  rw [backboneWeight_eq_prod_tanh_cosh_mul_div, backboneWeight_eq_prod_tanh_cosh_mul_div,
    backboneWeight_eq_prod_tanh_cosh_mul_div, hused_eq, Finset.prod_union hused_disj,
    hsdiff_eq, hcanc_eq, Finset.prod_union hcanc_disj]
  field_simp [hZ_ne]

private lemma subCurrentPartition_insert_empty {d s N : ℕ} {S : Finset (Edge d s N)}
    {e₀ : Edge d s N} (he₀ : e₀ ∉ S) (J_d J_s : ℝ) :
    subCurrentPartition (insert e₀ S) J_d J_s ∅ =
      Real.cosh (anisoCoupling J_d J_s e₀) * subCurrentPartition S J_d J_s ∅ +
        Real.sinh (anisoCoupling J_d J_s e₀) *
          subCurrentPartition S J_d J_s e₀.ends.toFinset := by
  have h1 := tsum_subCurrentWeight_split
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e₀ S)) J_d J_s ∅ (fun _ ↦ True)
  have hsdiff : insert e₀ S \ {e₀} = S := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, fun heq ↦ he₀ (heq ▸ h)⟩⟩
  rw [hsdiff] at h1
  have h1' : subCurrentPartition (insert e₀ S) J_d J_s ∅ =
      ∑' η₁ : ({e₀} : Finset (Edge d s N)) → ℕ,
        currentWeight (fun e : ({e₀} : Finset (Edge d s N)) ↦ anisoCoupling J_d J_s e.1) η₁ *
          subCurrentPartition S J_d J_s
            (symmDiff ∅
              (currentSources (fun e : ({e₀} : Finset (Edge d s N)) ↦ Edge.ends e.1) η₁)) := by
    simp only [subCurrentPartition_def, currentPartition_def, and_true, ↓reduceIte] at h1
    exact h1
  rw [h1']
  let eSingle : (({e₀} : Finset (Edge d s N)) → ℕ) ≃ ℕ :=
    ⟨fun f ↦ f ⟨e₀, Finset.mem_singleton_self e₀⟩, fun k _ ↦ k,
     fun f ↦ funext fun ⟨e, he⟩ ↦ by
       have heq : e = e₀ := Finset.mem_singleton.mp he
       subst heq; rfl,
     fun _ ↦ rfl⟩
  rw [← eSingle.symm.tsum_eq]
  have huniv : (Finset.univ : Finset ({e₀} : Finset (Edge d s N))) =
      {⟨e₀, Finset.mem_singleton_self e₀⟩} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp he
  have hsrc_k : ∀ k : ℕ,
      symmDiff ∅ (currentSources (fun e : ({e₀} : Finset (Edge d s N)) ↦ Edge.ends e.1)
        (eSingle.symm k)) =
      if Even k then ∅ else e₀.ends.toFinset := by
    intro k
    ext v
    simp only [← Finset.bot_eq_empty, bot_symmDiff, mem_currentSources_iff, currentDegree_def,
      huniv, Finset.sum_singleton, eSingle, Equiv.coe_fn_symm_mk]
    obtain ⟨ends₀, hadj₀⟩ := e₀
    induction ends₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h ↦ by
        subst h; exact not_isDiag_edgeEnds ⟨s(a, a), hadj₀⟩ (Sym2.mk_isDiag_iff.mpr rfl)
      simp only [edgeIncidence_mk, Sym2.toFinset_mk_eq]
      rcases Nat.even_or_odd k with hk | hk
      · simp [hk]
      · have hneven : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        simp only [hneven, ↓reduceIte]
        by_cases hva : v = a
        · subst hva; simp [hab, hab.symm, hk]
        · by_cases hvb : v = b
          · subst hvb; simp [hab, hab.symm, hk]
          · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]
  have hterm_k : ∀ k : ℕ,
      currentWeight (fun e : ({e₀} : Finset (Edge d s N)) ↦ anisoCoupling J_d J_s e.1)
          (eSingle.symm k) *
        subCurrentPartition S J_d J_s
          (symmDiff ∅ (currentSources (fun e : ({e₀} : Finset (Edge d s N)) ↦ Edge.ends e.1)
            (eSingle.symm k))) =
      (if Even k then (anisoCoupling J_d J_s e₀) ^ k / (Nat.factorial k : ℝ) else 0) *
          subCurrentPartition S J_d J_s ∅ +
        (if Odd k then (anisoCoupling J_d J_s e₀) ^ k / (Nat.factorial k : ℝ) else 0) *
          subCurrentPartition S J_d J_s e₀.ends.toFinset := by
    intro k
    rw [hsrc_k k, currentWeight_def, huniv, Finset.prod_singleton]
    by_cases hev : Even k
    · have hnodd : ¬ Odd k := Nat.not_odd_iff_even.mpr hev
      simp [eSingle, hev, hnodd]
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      simp [eSingle, hev, hodd]
  simp_rw [hterm_k]
  have hsumm_base : Summable fun k : ℕ ↦
      ‖(anisoCoupling J_d J_s e₀) ^ k / (Nat.factorial k : ℝ)‖ :=
    (Real.summable_pow_div_factorial |anisoCoupling J_d J_s e₀|).congr fun n ↦ by
      simp [norm_div, norm_pow]
  have hsumm_ev : Summable fun k : ℕ ↦
      (if Even k then (anisoCoupling J_d J_s e₀) ^ k / (Nat.factorial k : ℝ) else 0) *
        subCurrentPartition S J_d J_s ∅ :=
    (Summable.of_norm_bounded hsumm_base fun _ ↦ norm_ite_zero_le _ _).mul_right _
  have hsumm_od : Summable fun k : ℕ ↦
      (if Odd k then (anisoCoupling J_d J_s e₀) ^ k / (Nat.factorial k : ℝ) else 0) *
        subCurrentPartition S J_d J_s e₀.ends.toFinset :=
    (Summable.of_norm_bounded hsumm_base fun _ ↦ norm_ite_zero_le _ _).mul_right _
  rw [Summable.tsum_add hsumm_ev hsumm_od, tsum_mul_right, tsum_mul_right,
    tsum_even_pow_div_factorial_eq_cosh, tsum_odd_pow_div_factorial_eq_sinh]

private lemma backboneRatio_insert_le {d s N : ℕ} (W : Finset (Edge d s N)) {e₀ : Edge d s N}
    (he₀ : e₀ ∉ W) {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s)
    (ω : List (BoxSite d s N)) :
    (∏ e ∈ canceledEdges (insert e₀ W) ω, Real.cosh (anisoCoupling J_d J_s e)) *
        (subCurrentPartition (insert e₀ W \ canceledEdges (insert e₀ W) ω) J_d J_s ∅ /
          subCurrentPartition (insert e₀ W) J_d J_s ∅) ≤
      (∏ e ∈ canceledEdges W ω, Real.cosh (anisoCoupling J_d J_s e)) *
        (subCurrentPartition (W \ canceledEdges W ω) J_d J_s ∅ /
          subCurrentPartition W J_d J_s ∅) := by
  have hZW : 0 < subCurrentPartition W J_d J_s ∅ := subCurrentPartition_empty_pos W hJd hJs
  have hZins : 0 < subCurrentPartition (insert e₀ W) J_d J_s ∅ :=
    subCurrentPartition_empty_pos (insert e₀ W) hJd hJs
  have hcosh_prod_pos : 0 < ∏ e ∈ canceledEdges W ω, Real.cosh (anisoCoupling J_d J_s e) :=
    Finset.prod_pos fun e _ ↦ Real.cosh_pos _
  by_cases hcanc : e₀.ends ∈ pathCanceled ω
  · have hcanc_eq : canceledEdges (insert e₀ W) ω = insert e₀ (canceledEdges W ω) := by
      ext e
      simp only [canceledEdges_def, Finset.mem_filter, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | heW, hp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨heW, hp⟩
      · rintro (rfl | ⟨heW, hp⟩)
        · exact ⟨Or.inl rfl, hcanc⟩
        · exact ⟨Or.inr heW, hp⟩
    have hnotmem_c : e₀ ∉ canceledEdges W ω := fun hm ↦ he₀ (Finset.mem_filter.mp hm).1
    have hsdiff_eq : insert e₀ W \ canceledEdges (insert e₀ W) ω = W \ canceledEdges W ω := by
      rw [hcanc_eq]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun h ↦ h2 (Or.inl h), fun h ↦ h2 (Or.inr h)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h' ↦ h'.elim (fun heq ↦ he₀ (heq ▸ h1)) h2⟩⟩
    rw [hsdiff_eq, hcanc_eq, Finset.prod_insert hnotmem_c, mul_comm (Real.cosh _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcosh_prod_pos.le
    rw [mul_div_assoc', div_le_div_iff₀ hZins hZW]
    have hzero_le := currentPartition_zero_edge_le_div_cosh Edge.ends
      (restrictCoupling_nonneg (anisoCoupling_nonneg hJd hJs) (insert e₀ W)) ∅ e₀
    have hzeq : (∑' n : Edge d s N → ℕ,
          if currentSources Edge.ends n = ∅ ∧ n e₀ = 0
          then currentWeight (restrictCoupling (anisoCoupling J_d J_s) (insert e₀ W)) n else 0) =
        subCurrentPartition W J_d J_s ∅ := by
      rw [subCurrentPartition_def, currentPartition_def]
      refine tsum_congr fun n ↦ ?_
      by_cases h0 : n e₀ = 0
      · simp only [h0, and_true]
        split_ifs with hsrc
        · rw [currentWeight_def, currentWeight_def]
          refine Finset.prod_congr rfl fun e _ ↦ ?_
          by_cases he : e = e₀
          · subst he; simp [h0]
          · simp [restrictCoupling_def, he]
        · rfl
      · simp only [h0, and_false, ↓reduceIte]
        split_ifs with hsrc
        · rw [currentWeight_def]
          exact (Finset.prod_eq_zero (Finset.mem_univ e₀)
            (by simp [restrictCoupling_def, he₀, h0])).symm
        · rfl
    have hcoup : restrictCoupling (anisoCoupling J_d J_s) (insert e₀ W) e₀ =
        anisoCoupling J_d J_s e₀ := by
      simp [restrictCoupling_def]
    rw [hzeq, ← subCurrentPartition_def, hcoup] at hzero_le
    have hmul := (le_div_iff₀ (Real.cosh_pos (anisoCoupling J_d J_s e₀))).mp hzero_le
    rw [mul_comm] at hmul
    calc Real.cosh (anisoCoupling J_d J_s e₀) *
          subCurrentPartition (W \ canceledEdges W ω) J_d J_s ∅ *
          subCurrentPartition W J_d J_s ∅
        = subCurrentPartition (W \ canceledEdges W ω) J_d J_s ∅ *
            (Real.cosh (anisoCoupling J_d J_s e₀) * subCurrentPartition W J_d J_s ∅) := by ring
      _ ≤ subCurrentPartition (W \ canceledEdges W ω) J_d J_s ∅ *
            subCurrentPartition (insert e₀ W) J_d J_s ∅ :=
          mul_le_mul_of_nonneg_left hmul (subCurrentPartition_empty_pos _ hJd hJs).le
  · have hcanc_eq : canceledEdges (insert e₀ W) ω = canceledEdges W ω := by
      ext e
      simp only [canceledEdges_def, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, hp⟩ ↦ ⟨h1.resolve_left fun h ↦ hcanc (h ▸ hp), hp⟩,
        fun ⟨h1, hp⟩ ↦ ⟨Or.inr h1, hp⟩⟩
    have hsdiff_eq : insert e₀ W \ canceledEdges (insert e₀ W) ω =
        insert e₀ (W \ canceledEdges W ω) := by
      rw [hcanc_eq]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, fun hm ↦ he₀ (heq ▸ (Finset.mem_filter.mp hm).1)⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
    rw [hsdiff_eq, hcanc_eq]
    refine mul_le_mul_of_nonneg_left ?_ hcosh_prod_pos.le
    let A := W \ canceledEdges W ω
    have he₀A : e₀ ∉ A := fun hm ↦ he₀ (Finset.mem_sdiff.mp hm).1
    have hZA : 0 < subCurrentPartition A J_d J_s ∅ := subCurrentPartition_empty_pos A hJd hJs
    rw [div_le_div_iff₀ hZins hZW, subCurrentPartition_insert_empty he₀A,
      subCurrentPartition_insert_empty he₀]
    obtain ⟨ends₀, hadj₀⟩ := e₀
    induction ends₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h ↦ by
        subst h; exact not_isDiag_edgeEnds ⟨s(a, a), hadj₀⟩ (Sym2.mk_isDiag_iff.mpr rfl)
      have hfin : (s(a, b) : Sym2 (BoxSite d s N)).toFinset = symmDiff {a} {b} := by
        ext v
        simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_symmDiff]
        by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
      have hcorrA : subCurrentPartition A J_d J_s (s(a, b) : Sym2 (BoxSite d s N)).toFinset =
          subTwoPointCorr A J_d J_s a b * subCurrentPartition A J_d J_s ∅ := by
        rw [hfin, subTwoPointCorr_eq_div_subCurrentPartition, div_mul_cancel₀ _ hZA.ne']
      have hcorrW : subCurrentPartition W J_d J_s (s(a, b) : Sym2 (BoxSite d s N)).toFinset =
          subTwoPointCorr W J_d J_s a b * subCurrentPartition W J_d J_s ∅ := by
        rw [hfin, subTwoPointCorr_eq_div_subCurrentPartition, div_mul_cancel₀ _ hZW.ne']
      rw [hcorrA, hcorrW]
      have hmono := subTwoPointCorr_mono (Finset.sdiff_subset : A ⊆ W) hJd hJs a b
      have hsinh_nn : 0 ≤ Real.sinh (anisoCoupling J_d J_s ⟨s(a, b), hadj₀⟩) :=
        sinh_nonneg_of_nonneg (anisoCoupling_nonneg hJd hJs _)
      have h1 : Real.sinh (anisoCoupling J_d J_s ⟨s(a, b), hadj₀⟩) *
          subTwoPointCorr A J_d J_s a b ≤
          Real.sinh (anisoCoupling J_d J_s ⟨s(a, b), hadj₀⟩) *
          subTwoPointCorr W J_d J_s a b :=
        mul_le_mul_of_nonneg_left hmono hsinh_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hZA hZW).le
      dsimp only [A] at h2 ⊢
      linarith

/-- **Edge-restriction monotonicity** (Property a):
if $W \subseteq U \subseteq E_N$, $0 \le J_d, J_s$, and $\omega$ uses only edges of $W$, then
$$\rho_U(\omega) \le \rho_W(\omega).$$ -/
theorem backboneWeight_le_of_subset {d s N : ℕ} {W U : Finset (Edge d s N)} (hWU : W ⊆ U)
    {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) {ω : List (BoxSite d s N)}
    (hω : usedEdges U ω = usedEdges W ω) :
    backboneWeight U J_d J_s ω ≤ backboneWeight W J_d J_s ω := by
  rw [backboneWeight_eq_prod_tanh_cosh_mul_div, backboneWeight_eq_prod_tanh_cosh_mul_div,
    hω, mul_assoc, mul_assoc]
  have hprod_nn : 0 ≤ ∏ e ∈ usedEdges W ω, Real.tanh (anisoCoupling J_d J_s e) :=
    Finset.prod_nonneg fun e _ ↦ tanh_nonneg_of_nonneg (anisoCoupling_nonneg hJd hJs e)
  refine mul_le_mul_of_nonneg_left ?_ hprod_nn
  obtain ⟨D, hdisj, rfl⟩ : ∃ D : Finset (Edge d s N), Disjoint D W ∧ U = D ∪ W :=
    ⟨U \ W, Finset.disjoint_sdiff.symm, (Finset.sdiff_union_of_subset hWU).symm⟩
  revert hdisj
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e₀ D' he₀ ih =>
    intro hdisj
    have he₀W : e₀ ∉ W := fun hm ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e₀ D') hm
    have he₀DW : e₀ ∉ D' ∪ W := by
      simp [he₀, he₀W]
    have hω' : usedEdges (D' ∪ W) ω = usedEdges W ω := by
      ext e
      have he := Finset.ext_iff.mp hω e
      simp only [usedEdges_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_union] at he ⊢
      tauto
    rw [Finset.insert_union]
    exact (backboneRatio_insert_le (D' ∪ W) he₀DW hJd hJs ω).trans
      (ih Finset.subset_union_right hω'
        (Finset.disjoint_of_subset_left (Finset.subset_insert e₀ D') hdisj))

end BackboneWeights

end Papers.arxiv_2404_07079
