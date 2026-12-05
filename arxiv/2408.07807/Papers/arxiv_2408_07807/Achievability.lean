module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Simultaneous Information and Energy Transmission with Short
   Packets and Finite Constellations", arXiv:2408.07807 (v1), https://arxiv.org/abs/2408.07807.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07807.Impossibility
public import Papers.arxiv_2408_07807.LayeredConstellation

/-!
# Achievable SIET Regions, Trade-Off Monotonicities, and Joint Non-Vacuity

Achievable performance bounds for multi-ring PSK layered codes, exact characterization of
$(n, M, \mathcal{X}, \epsilon, B, \delta)$-codes in the layered family, analytic trade-off
monotonicities, and a concrete two-ring PSK constant-composition witness jointly instantiating the
converse and achievability theorems (`arXiv:2408.07807v1`).

## Main declarations

- `Papers.arxiv_2408_07807.avgDEP_le_of_layeredDepBound`,
  `Papers.arxiv_2408_07807.constComp_layeredCode_avgDEP_eq`,
  `Papers.arxiv_2408_07807.cor_radius_homogeneous`,
  `Papers.arxiv_2408_07807.infoRate_le_logb_sum_layerCard`,
  `Papers.arxiv_2408_07807.lemma_achievable_rate_packing`,
  `Papers.arxiv_2408_07807.lemma_achievable_rate_constComp`.
- `Papers.arxiv_2408_07807.layeredCode_codewordEnergy_eq`,
  `Papers.arxiv_2408_07807.layeredCode_eop_eq`,
  `Papers.arxiv_2408_07807.eop_le_of_layeredEopBound`,
  `Papers.arxiv_2408_07807.lemma_achievable_eop`,
  `Papers.arxiv_2408_07807.layeredCode_constCompEnergy_eq`,
  `Papers.arxiv_2408_07807.layeredCode_eop_constComp_eq`,
  `Papers.arxiv_2408_07807.lemma_amplitude_c_ineq`,
  `Papers.arxiv_2408_07807.lemma_b_achievable`.
- `Papers.arxiv_2408_07807.isNMEDCode_layeredCode_iff`,
  `Papers.arxiv_2408_07807.achievable_region_sufficient`,
  `Papers.arxiv_2408_07807.achievable_region_bounds`.
- `Papers.arxiv_2408_07807.dep_antitone_radius`,
  `Papers.arxiv_2408_07807.packingBound_antitone_radius`,
  `Papers.arxiv_2408_07807.packingBound_mono_amp`,
  `Papers.arxiv_2408_07807.gaussianQ_sqrt_strictAnti`,
  `Papers.arxiv_2408_07807.twoRingEnergy`, `Papers.arxiv_2408_07807.twoRingSymEntropyBits`,
  `Papers.arxiv_2408_07807.twoRingEnergy_strictMono_prob`,
  `Papers.arxiv_2408_07807.twoRingEnergy_strictMono_A₂`,
  `Papers.arxiv_2408_07807.twoRingSymEntropyBits_max`.
- `Papers.arxiv_2408_07807.witnessParams`, `Papers.arxiv_2408_07807.witnessLayeredCode`,
  `Papers.arxiv_2408_07807.exists_joint_siet_witness`.

## Source correspondence

- `achievability.tex`: Section 4, Theorem 4.1.
- `lemmas_achievability.tex`, `discussion.tex`: Appendix Lemma 0.4, Corollary 0.5, Lemma 0.6,
  Lemma 0.7, Lemma 0.8, Lemma 0.9, Lemma 0.10, and Section 5 Discussion.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_07807

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

/-! ### Layered-Code Decoding Error, Rate, and Energy Bounds -/

/-- Sufficiency of the closed-form layered-code DEP bound for `avgDEP σ C ≤ ε` ($n, M, \sigma > 0$).
-/
theorem avgDEP_le_of_layeredDepBound {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ ε : ℝ} (hσ : 0 < σ) (LCode : LayeredCode n M C P)
    (hε : 1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
      ((n : ℝ) * ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) ≤ ε) :
    avgDEP σ LCode.toNMXCode ≤ ε :=
  (layeredCode_avgDEP_eq hn hM hσ LCode).trans_le hε

/-- Exact average DEP $1 - \prod_c (1 - \exp(-r_c^2 / \sigma^2))^{n p_c}$ of a constant-composition
layered code ($n, M > 0$, $\sigma > 0$). -/
theorem constComp_layeredCode_avgDEP_eq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ) (LCode : LayeredCode n M C P)
    (hcc : IsConstantComposition LCode.toNMXCode) :
    avgDEP σ LCode.toNMXCode =
      1 - ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^ ((n : ℝ) * P.p c) := by
  rw [layeredCode_avgDEP_eq hn hM hσ LCode]
  have hsum : ∀ (i : Fin M) (c : Fin C), ∑ ℓ : Fin (P.L c),
      codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) = P.p c := fun i c ↦ by
    simp_rw [codewordType_eq_of_isConstantComposition LCode hcc i c]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (P.layerCard_pos c).ne')]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Target DEP lower bound $1 - \prod_c (1 - \exp(-r_c^2 / \sigma^2))^{n p_c} \le \epsilon$ for any
constant-composition layered $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code ($n, M, \sigma > 0$).
-/
theorem cor_radius_homogeneous {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ)
    (LCode : LayeredCode n M C P) (hcc : IsConstantComposition LCode.toNMXCode)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    1 - ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^ ((n : ℝ) * P.p c) ≤ ε :=
  (constComp_layeredCode_avgDEP_eq hn hM hσ LCode hcc) ▸
    ((isNMEDCode_iff _ _ _ _ _ _ _).mp hNMED).1

/-- Alphabet-cardinality upper bound $R(\mathscr{C}) \le \log_2(\sum_c L_c)$ on `infoRate`
($n, M > 0$). -/
theorem infoRate_le_logb_sum_layerCard {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) (LCode : LayeredCode n M C P) :
    infoRate LCode.toNMXCode ≤ Real.logb 2 (∑ c : Fin C, (P.L c : ℝ)) := by
  let f : Fin M → Fin n → P.constellation :=
    fun i m ↦ ⟨LCode.toNMXCode.codeword i m, LCode.toNMXCode.codeword_mem i m⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    LCode.toNMXCode.codeword_injective (funext fun m ↦ congrArg Subtype.val (congrFun hij m))
  have hM_le : (M : ℝ) ≤ ((P.constellation.card ^ n : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_pi, Fintype.card_coe] using
      Fintype.card_le_of_injective f hf_inj : M ≤ P.constellation.card ^ n)
  have hcard : (P.constellation.card : ℝ) = ∑ c : Fin C, (P.L c : ℝ) := by
    rw [LayeredFamilyParams.constellation_def,
      card_multiRingConstellation P.amp_pos P.amp_strictAnti P.L P.α, Nat.cast_sum]
  rw [infoRate_def, ← hcard]
  exact (div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hM) hM_le) (Nat.cast_nonneg n)).trans_eq
    (by rw [Nat.cast_pow, Real.logb_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')])

/-- Disk-packing upper bound
$R(\mathscr{C}) \le \log_2(\sum_c \lfloor \pi / (2 \arcsin(r_c / (2 A_c))) \rfloor)$ under
`HasDisjointLayerDisks P` and $r_c \le 2 A_c$ ($n, M > 0$). -/
theorem lemma_achievable_rate_packing {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) (LCode : LayeredCode n M C P) (hDisj : HasDisjointLayerDisks P)
    (hr : ∀ c : Fin C, P.r c ≤ 2 * P.A c) :
    infoRate LCode.toNMXCode ≤
      Real.logb 2 (∑ c : Fin C, (⌊Real.pi / (2 * Real.arcsin (P.r c / (2 * P.A c)))⌋₊ : ℝ)) :=
  (infoRate_le_logb_sum_layerCard hn hM LCode).trans
    (Real.logb_le_logb_of_le one_lt_two
      (Finset.sum_pos (fun c _ ↦ Nat.cast_pos.mpr (P.layerCard_pos c))
        ⟨⟨0, P.layers_pos⟩, Finset.mem_univ _⟩)
      (Finset.sum_le_sum fun c _ ↦ by exact_mod_cast layer_symbol_count_le hDisj c (hr c)))

/-- Multinomial upper bound
$R(\mathscr{C}) \le \frac{1}{n} \log_2(n! / \prod_c (\lfloor n p_c / L_c \rfloor!)^{L_c})$ for a
constant-composition layered code ($n, M > 0$). -/
theorem lemma_achievable_rate_constComp {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) (LCode : LayeredCode n M C P)
    (hcc : IsConstantComposition LCode.toNMXCode) :
    infoRate LCode.toNMXCode ≤
      (1 / (n : ℝ)) * Real.logb 2 ((n.factorial : ℝ) /
        ∏ c : Fin C, ((⌊(n : ℝ) * (P.p c / (P.L c : ℝ))⌋₊).factorial : ℝ) ^ (P.L c)) := by
  let g : ℂ → ℝ := fun x ↦ ((⌊(n : ℝ) * codeType LCode.toNMXCode x⌋₊).factorial : ℝ)
  have hprod : ∏ x ∈ P.constellation, g x =
      ∏ c : Fin C, ((⌊(n : ℝ) * (P.p c / (P.L c : ℝ))⌋₊).factorial : ℝ) ^ (P.L c) := by
    rw [LayeredFamilyParams.constellation_def, multiRingConstellation_def,
      Finset.prod_biUnion (fun c₁ _ c₂ _ hne ↦
        disjoint_layerSet_of_ne P.amp_pos P.amp_strictAnti P.L P.α hne)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [layerSet_def, Finset.prod_image fun ℓ₁ _ ℓ₂ _ h ↦
      layerSymbol_injective (P.amp_pos c) (P.α c) h]
    dsimp only [g]; simp_rw [LCode.layer_type_uniform c]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (infoRate_le_multinomial_logb hn hM hcc).trans_eq (by rw [← hprod])

/-- Per-codeword harvested energy of a layered code ($n > 0$) across rings and phase indices. -/
theorem layeredCode_codewordEnergy_eq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (k₁ k₂ : ℝ) (LCode : LayeredCode n M C P) (i : Fin M) :
    codewordEnergy k₁ k₂ LCode.toNMXCode i =
      ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        (n : ℝ) * codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) := by
  rw [codewordEnergy_eq_sum_type hn, P.sum_constellation, P.sum_constellation, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [norm_layerSymbol (P.amp_pos c).le]; ring

/-- Exact energy outage probability of a layered code ($n > 0$) normalized by $B / n$. -/
theorem layeredCode_eop_eq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (k₁ k₂ : ℝ) (LCode : LayeredCode n M C P) (B : ℝ) :
    eop k₁ k₂ LCode.toNMXCode B =
      (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
            (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
        (M : ℝ) := by
  rw [eop_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : codewordEnergy k₁ k₂ LCode.toNMXCode i =
      (n : ℝ) * ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) := by
    rw [layeredCode_codewordEnergy_eq hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hiff : codewordEnergy k₁ k₂ LCode.toNMXCode i < B ↔
      ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) := by
    rw [heq, lt_div_iff₀' (Nat.cast_pos.mpr hn)]
  by_cases h : codewordEnergy k₁ k₂ LCode.toNMXCode i < B
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Sufficiency of the layered-code indicator-sum bound for `eop k₁ k₂ C B ≤ δ` ($n > 0$). -/
theorem eop_le_of_layeredEopBound {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) {k₁ k₂ B δ : ℝ} (LCode : LayeredCode n M C P)
    (hδ : (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
      (M : ℝ) ≤ δ) :
    eop k₁ k₂ LCode.toNMXCode B ≤ δ :=
  (layeredCode_eop_eq hn k₁ k₂ LCode B).trans_le hδ

/-- Target EOP lower bound for any layered $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code
($n > 0$). -/
theorem lemma_achievable_eop {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) {σ k₁ k₂ ε B δ : ℝ} (LCode : LayeredCode n M C P)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
      (M : ℝ) ≤ δ :=
  (layeredCode_eop_eq hn k₁ k₂ LCode B) ▸ ((isNMEDCode_iff _ _ _ _ _ _ _).mp hNMED).2

/-- Closed-form invariant energy $e_{\mathscr{C}} = k_1 \sum_c n p_c A_c^2 + k_2 \sum_c n p_c A_c^4$
of a constant-composition layered code ($n, M > 0$). -/
theorem layeredCode_constCompEnergy_eq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) (k₁ k₂ : ℝ) (LCode : LayeredCode n M C P)
    (hcc : IsConstantComposition LCode.toNMXCode) :
    constCompEnergy k₁ k₂ LCode.toNMXCode =
      k₁ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 2) +
        k₂ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 4) := by
  let i₀ : Fin M := ⟨0, hM⟩
  rw [← codewordEnergy_eq_constCompEnergy hn k₁ k₂ hcc i₀,
    layeredCode_codewordEnergy_eq hn k₁ k₂ LCode i₀]
  simp_rw [codewordType_eq_of_isConstantComposition LCode hcc i₀, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlayer : ∀ c : Fin C, (P.L c : ℝ) * ((n : ℝ) * (P.p c / (P.L c : ℝ)) *
      (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4)) =
      k₁ * ((n : ℝ) * P.p c * (P.A c) ^ 2) + k₂ * ((n : ℝ) * P.p c * (P.A c) ^ 4) := fun c ↦ by
    have hLc : (P.L c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.layerCard_pos c).ne'
    field_simp [hLc]
  simp_rw [hlayer, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact binary outage probability $\mathbf{1}_{\{k_1 \sum_c n p_c A_c^2 + k_2 \sum_c n p_c A_c^4
< B\}}$ of a constant-composition layered code ($n, M > 0$). -/
theorem layeredCode_eop_constComp_eq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) (k₁ k₂ : ℝ) (LCode : LayeredCode n M C P)
    (hcc : IsConstantComposition LCode.toNMXCode) (B : ℝ) :
    eop k₁ k₂ LCode.toNMXCode B =
      if k₁ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 2) +
          k₂ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 4) < B then 1 else 0 := by
  rw [eop_eq_ite_of_isConstantComposition hn hM k₁ k₂ hcc B,
    layeredCode_constCompEnergy_eq hn hM k₁ k₂ LCode hcc]

/-- Target EOP bound $\mathbf{1}_{\{k_1 \sum_c n p_c A_c^2 + k_2 \sum_c n p_c A_c^4 < B\}} \le
\delta$ for constant-composition layered codes ($n, M > 0$). -/
theorem lemma_amplitude_c_ineq {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ k₁ k₂ ε B δ : ℝ} (LCode : LayeredCode n M C P)
    (hcc : IsConstantComposition LCode.toNMXCode)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    (if k₁ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 2) +
        k₂ * (∑ c : Fin C, (n : ℝ) * P.p c * (P.A c) ^ 4) < B then (1 : ℝ) else 0) ≤ δ :=
  (layeredCode_eop_constComp_eq hn hM k₁ k₂ LCode hcc B) ▸
    ((isNMEDCode_iff _ _ _ _ _ _ _).mp hNMED).2

/-- Quantile energy upper bound $B \le \bar{e}_{j^+}$ for layered codes ($M > 0$, $\delta < 1$). -/
theorem lemma_b_achievable {n M C : ℕ} {P : LayeredFamilyParams C} (hM : 0 < M)
    {σ k₁ k₂ ε B δ : ℝ} (LCode : LayeredCode n M C P)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) (hδ : δ < 1) :
    B ≤ sortedEnergy k₁ k₂ LCode.toNMXCode
      (strictEnergyQuantileIdx k₁ k₂ LCode.toNMXCode hM hδ) :=
  energy_le_sortedEnergy_strictQuantile hM hNMED hδ

/-! ### Characterization of Achievable Tuples for Layered Codes -/

/-- Equivalence between `IsNMEDCode` for a layered code ($n, M, \sigma > 0$) and the closed-form
DEP and EOP bounds. -/
theorem isNMEDCode_layeredCode_iff {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ)
    (LCode : LayeredCode n M C P) :
    IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ ↔
      1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
        ((n : ℝ) * ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) ≤
        ε ∧
      (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
            (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
        (M : ℝ) ≤ δ := by
  rw [isNMEDCode_iff, layeredCode_avgDEP_eq hn hM hσ LCode, layeredCode_eop_eq hn k₁ k₂ LCode B]

/-- Minimal sufficient conditions for a layered code ($n, M, \sigma > 0$) to satisfy
`IsNMEDCode`. -/
theorem achievable_region_sufficient {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ)
    (LCode : LayeredCode n M C P)
    (hε : 1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
      ((n : ℝ) * ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) ≤ ε)
    (hδ : (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
          (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
      (M : ℝ) ≤ δ) :
    IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ :=
  (isNMEDCode_layeredCode_iff hn hM hσ LCode).mpr ⟨hε, hδ⟩

/-- Every layered $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code with disjoint intra-layer disks,
$r_c \le 2 A_c$, $n, M, \sigma > 0$, and $\delta < 1$ satisfies the achievable-region bounds. -/
theorem achievable_region_bounds {n M C : ℕ} {P : LayeredFamilyParams C}
    (hn : 0 < n) (hM : 0 < M) {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ) (hδ : δ < 1)
    (LCode : LayeredCode n M C P) (hDisj : HasDisjointLayerDisks P)
    (hr : ∀ c : Fin C, P.r c ≤ 2 * P.A c)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
        ((n : ℝ) * ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) ≤
        ε ∧
      infoRate LCode.toNMXCode ≤
        Real.logb 2 (∑ c : Fin C, (⌊Real.pi / (2 * Real.arcsin (P.r c / (2 * P.A c)))⌋₊ : ℝ)) ∧
      (∑ i : Fin M, if ∑ c : Fin C, ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) *
            (k₁ * (P.A c) ^ 2 + k₂ * (P.A c) ^ 4) < B / (n : ℝ) then (1 : ℝ) else 0) /
        (M : ℝ) ≤ δ ∧
      B ≤ sortedEnergy k₁ k₂ LCode.toNMXCode
        (strictEnergyQuantileIdx k₁ k₂ LCode.toNMXCode hM hδ) :=
  ⟨layeredCode_dep_bound hn hM hσ LCode hNMED, lemma_achievable_rate_packing hn hM LCode hDisj hr,
    lemma_achievable_eop hn LCode hNMED, lemma_b_achievable hM LCode hNMED hδ⟩

/-! ### Analytic Trade-Off Monotonicities -/

/-- Increasing the decoding disk radius from $r_1 > 0$ to $r_2 \ge r_1$ increases the per-layer
correct-decoding factor $(1 - \exp(-r^2 / \sigma^2))^e$ ($\sigma > 0$, $e \ge 0$). -/
theorem dep_antitone_radius {σ r₁ r₂ e : ℝ} (hσ : 0 < σ) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (he : 0 ≤ e) :
    (1 - Real.exp (-r₁ ^ 2 / σ ^ 2)) ^ e ≤ (1 - Real.exp (-r₂ ^ 2 / σ ^ 2)) ^ e := by
  have hexp_lt : Real.exp (-r₁ ^ 2 / σ ^ 2) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr₁)) (sq_pos_of_pos hσ))
  have hexp_le : Real.exp (-r₂ ^ 2 / σ ^ 2) ≤ Real.exp (-r₁ ^ 2 / σ ^ 2) := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hr₁.le hr 2)) (sq_nonneg σ))
  exact Real.rpow_le_rpow (sub_nonneg.mpr hexp_lt.le) (by linarith) he

/-- Increasing the decoding disk radius from $r_1 > 0$ to $r_2 \in [r_1, 2 A]$ ($A > 0$) decreases
(weakly) the intra-layer PSK symbol packing bound $\lfloor \pi / (2 \arcsin(r / (2 A))) \rfloor$. -/
theorem packingBound_antitone_radius {r₁ r₂ A : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ 2 * A) (hA : 0 < A) :
    ⌊Real.pi / (2 * Real.arcsin (r₂ / (2 * A)))⌋₊ ≤
      ⌊Real.pi / (2 * Real.arcsin (r₁ / (2 * A)))⌋₊ := by
  have h2A : 0 < 2 * A := by positivity
  have ha₁ : 0 < Real.arcsin (r₁ / (2 * A)) := Real.arcsin_pos.mpr (div_pos hr₁ h2A)
  have ha_le : Real.arcsin (r₁ / (2 * A)) ≤ Real.arcsin (r₂ / (2 * A)) :=
    Real.strictMonoOn_arcsin.monotoneOn
      ⟨by linarith [div_pos hr₁ h2A], (div_le_one h2A).mpr (hr.trans hr₂)⟩
      ⟨by linarith [div_pos (hr₁.trans_le hr) h2A], (div_le_one h2A).mpr hr₂⟩
      (div_le_div_of_nonneg_right hr h2A.le)
  exact Nat.floor_mono (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))

/-- Increasing the ring amplitude from $A_1$ to $A_2 \ge A_1$ (with $0 < r \le 2 A_1$) increases
(weakly) the intra-layer PSK symbol packing bound $\lfloor \pi / (2 \arcsin(r / (2 A))) \rfloor$. -/
theorem packingBound_mono_amp {r A₁ A₂ : ℝ} (hr : 0 < r) (hrA₁ : r ≤ 2 * A₁) (hA : A₁ ≤ A₂) :
    ⌊Real.pi / (2 * Real.arcsin (r / (2 * A₁)))⌋₊ ≤
      ⌊Real.pi / (2 * Real.arcsin (r / (2 * A₂)))⌋₊ := by
  have h2A₁ : 0 < 2 * A₁ := lt_of_lt_of_le hr hrA₁
  have h2A₂ : 0 < 2 * A₂ := h2A₁.trans_le (by linarith)
  have ha₂ : 0 < Real.arcsin (r / (2 * A₂)) := Real.arcsin_pos.mpr (div_pos hr h2A₂)
  have ha_le : Real.arcsin (r / (2 * A₂)) ≤ Real.arcsin (r / (2 * A₁)) :=
    Real.monotone_arcsin (div_le_div_of_nonneg_left hr.le h2A₁ (by linarith))
  exact Nat.floor_mono (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))

/-- Strictly increasing the squared Euclidean codeword distance from $D_1 \ge 0$ to $D_2 > D_1$
strictly decreases the converse Gaussian tail bound $Q(\sqrt{D / (2 \sigma^2)})$ ($\sigma > 0$). -/
theorem gaussianQ_sqrt_strictAnti {D₁ D₂ σ : ℝ} (hD₁ : 0 ≤ D₁) (hD : D₁ < D₂) (hσ : 0 < σ) :
    gaussianQ (Real.sqrt (D₂ / (2 * σ ^ 2))) < gaussianQ (Real.sqrt (D₁ / (2 * σ ^ 2))) := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  exact strictAnti_gaussianQ
    (Real.sqrt_lt_sqrt (div_nonneg hD₁ hden.le) ((div_lt_div_iff_of_pos_right hden).mpr hD))

/-- Harvested energy $n (p (k_1 A_1^2 + k_2 A_1^4) + (1 - p) (k_1 A_2^2 + k_2 A_2^4))$ of a
two-ring constant-composition code with outer-ring probability $p$ and inner-ring probability
$1 - p$. -/
def twoRingEnergy (n : ℕ) (k₁ k₂ A₁ A₂ p : ℝ) : ℝ :=
  (n : ℝ) * (p * (k₁ * A₁ ^ 2 + k₂ * A₁ ^ 4) + (1 - p) * (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4))

/-- Unfolding formula for `twoRingEnergy`. -/
lemma twoRingEnergy_def (n : ℕ) (k₁ k₂ A₁ A₂ p : ℝ) : twoRingEnergy n k₁ k₂ A₁ A₂ p =
    (n : ℝ) * (p * (k₁ * A₁ ^ 2 + k₂ * A₁ ^ 4) + (1 - p) * (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4)) := by rfl

/-- Strictly increasing the outer-ring probability $p$ strictly increases `twoRingEnergy` when
$n > 0$, $k_1 > 0$, $k_2 \ge 0$, and $0 \le A_2 < A_1$. -/
theorem twoRingEnergy_strictMono_prob {n : ℕ} {k₁ k₂ A₁ A₂ : ℝ} (hn : 0 < n) (hk₁ : 0 < k₁)
    (hk₂ : 0 ≤ k₂) (hA₂ : 0 ≤ A₂) (hA : A₂ < A₁) :
    StrictMono (twoRingEnergy n k₁ k₂ A₁ A₂) := fun p₁ p₂ hp ↦ by
  have hsq : A₂ ^ 2 < A₁ ^ 2 := sq_lt_sq' (by linarith) hA
  have hpow4 : A₂ ^ 4 ≤ A₁ ^ 4 := pow_le_pow_left₀ hA₂ hA.le 4
  have heq : twoRingEnergy n k₁ k₂ A₁ A₂ p₂ - twoRingEnergy n k₁ k₂ A₁ A₂ p₁ =
      (n : ℝ) * (p₂ - p₁) * ((k₁ * A₁ ^ 2 + k₂ * A₁ ^ 4) - (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4)) := by
    rw [twoRingEnergy_def, twoRingEnergy_def]; ring
  linarith [mul_pos (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hp))
    (show 0 < (k₁ * A₁ ^ 2 + k₂ * A₁ ^ 4) - (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4) by nlinarith)]

/-- Strictly increasing the inner-ring amplitude $A_2 \ge 0$ strictly increases `twoRingEnergy`
when $n > 0$, $k_1 > 0$, $k_2 \ge 0$, and $p < 1$. -/
theorem twoRingEnergy_strictMono_A₂ {n : ℕ} {k₁ k₂ A₁ p A₂ A₂' : ℝ} (hn : 0 < n)
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (hp : p < 1) (hA₂ : 0 ≤ A₂) (hA : A₂ < A₂') :
    twoRingEnergy n k₁ k₂ A₁ A₂ p < twoRingEnergy n k₁ k₂ A₁ A₂' p := by
  have hsq : A₂ ^ 2 < A₂' ^ 2 := sq_lt_sq' (by linarith) hA
  have hpow4 : A₂ ^ 4 ≤ A₂' ^ 4 := pow_le_pow_left₀ hA₂ hA.le 4
  have heq : twoRingEnergy n k₁ k₂ A₁ A₂' p - twoRingEnergy n k₁ k₂ A₁ A₂ p =
      (n : ℝ) * (1 - p) * ((k₁ * A₂' ^ 2 + k₂ * A₂' ^ 4) - (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4)) := by
    rw [twoRingEnergy_def, twoRingEnergy_def]; ring
  linarith [mul_pos (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hp))
    (show 0 < (k₁ * A₂' ^ 2 + k₂ * A₂' ^ 4) - (k₁ * A₂ ^ 2 + k₂ * A₂ ^ 4) by nlinarith)]

/-- Base-$2$ symbol entropy (in bits) of a two-ring 5-PSK constellation ($C = 2$, $L_1 = L_2 = 5$)
with ring probability vector $(p, 1 - p)$ and uniform intra-ring frequencies $p / 5$ and
$(1 - p) / 5$. -/
def twoRingSymEntropyBits (p : ℝ) : ℝ :=
  (Real.negMulLog (p / 5) * 5 + Real.negMulLog ((1 - p) / 5) * 5) / Real.log 2

/-- Unfolding formula for `twoRingSymEntropyBits`. -/
lemma twoRingSymEntropyBits_def (p : ℝ) : twoRingSymEntropyBits p =
    (Real.negMulLog (p / 5) * 5 + Real.negMulLog ((1 - p) / 5) * 5) / Real.log 2 := by rfl

/-- For every $p \in [0, 1]$, `twoRingSymEntropyBits p ≤ log_2 10`, with equality if and only if
$p = 1 / 2$ (the uniform constellation distribution). -/
theorem twoRingSymEntropyBits_max :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, twoRingSymEntropyBits p ≤ Real.logb 2 10) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, twoRingSymEntropyBits p = Real.logb 2 10 ↔ p = 1 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ x : ℝ, Real.negMulLog (x / 5) * 5 = Real.negMulLog x + x * Real.log 5 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · simp
    rw [Real.negMulLog, Real.negMulLog, Real.log_div hx (by positivity : (5 : ℝ) ≠ 0)]; ring
  have hid : ∀ p : ℝ,
      twoRingSymEntropyBits p = (Real.binEntropy p + Real.log 5) / Real.log 2 := fun p ↦ by
    rw [twoRingSymEntropyBits_def, hterm p, hterm (1 - p),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; congr 1; ring
  have hlog10 : (Real.log 2 + Real.log 5) / Real.log 2 = Real.logb 2 10 := by
    rw [Real.logb, show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  refine ⟨fun p _hp ↦ ?_, fun p _hp ↦ ?_⟩
  · rw [hid p, ← hlog10]
    exact div_le_div_of_nonneg_right (by linarith [Real.binEntropy_le_log_two (p := p)]) hlog2.le
  · rw [hid p, ← hlog10, div_left_inj₀ hlog2.ne', add_left_inj, Real.binEntropy_eq_log_two]
    norm_num

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Concrete two-ring 2-PSK parameter tuple (`C = 2`, `A = ![4, 1]`, `L = fun _ ↦ 2`,
`α = fun _ ↦ 0`, `p = fun _ ↦ 1 / 2`, `r = ![1, 1 / 2]`) with symbols $\{4, -4, 1, -1\}$. -/
def witnessParams : LayeredFamilyParams 2 :=
  { A := ![4, 1], L := fun _ ↦ 2, α := fun _ ↦ 0, p := fun _ ↦ 1 / 2, r := ![1, 1 / 2]
    layers_pos := by decide, amp_pos := fun c ↦ by fin_cases c <;> norm_num
    amp_strictAnti := fun c₁ c₂ hlt ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all
    layerCard_pos := fun _ ↦ by decide, phase_mem := fun _ ↦ ⟨le_rfl, by positivity⟩
    radius_pos := fun c ↦ by fin_cases c <;> norm_num, prob_nonneg := fun _ ↦ by norm_num
    radial_sep := fun c₁ c₂ hlt _ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all; norm_num
    sum_prob := by norm_num [Fin.sum_univ_two] }

private def witnessRingIdx (i m : Fin 4) : Fin 2 := ⟨((i.1 + m.1) % 4) / 2, by omega⟩
private def witnessPhaseIdx (i m : Fin 4) : Fin 2 := ⟨(i.1 + m.1) % 2, by omega⟩
private def witnessWord (i m : Fin 4) : ℂ :=
  layerSymbol (witnessParams.A (witnessRingIdx i m)) 2 0 (witnessPhaseIdx i m)

private lemma witnessParams_hasDisjointLayerDisks : HasDisjointLayerDisks witnessParams := by
  rw [hasDisjointLayerDisks_iff]; intro c ℓ₁ ℓ₂ hne
  rw [disjoint_symbolDisk_iff (witnessParams.radius_pos c).le]
  have hch := chord_layerSymbol_adjacent (witnessParams.amp_pos c) (le_rfl : 2 ≤ 2) 0
  simp only [Nat.cast_ofNat, Real.sin_pi_div_two, mul_one] at hch
  have hrA : 2 * witnessParams.r c < 2 * witnessParams.A c := by
    fin_cases c <;> norm_num [witnessParams]
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | exact absurd rfl hne |
    (dsimp [witnessParams] at hch ⊢; rw [norm_sub_rev, hch]; exact hrA) |
    (dsimp [witnessParams] at hch ⊢; rwa [hch])

private lemma witnessWord_eq_iff (i m : Fin 4) (c ℓ : Fin 2) :
    witnessWord i m = layerSymbol (witnessParams.A c) 2 0 ℓ ↔
      (i.1 + m.1) % 4 = 2 * c.1 + ℓ.1 := by
  have hsig := sigmaLayerSymbol_injective witnessParams.amp_pos witnessParams.amp_strictAnti
    witnessParams.L witnessParams.α
  have hiff := hsig.eq_iff (a := (⟨witnessRingIdx i m, witnessPhaseIdx i m⟩ :
    Σ c : Fin 2, Fin (witnessParams.L c))) (b := ⟨c, ℓ⟩)
  dsimp [witnessWord, witnessParams] at hiff ⊢; rw [hiff, Sigma.ext_iff]
  refine ⟨fun ⟨hc, hp⟩ ↦ ?_, fun hmod ↦ ?_⟩
  · have hc_val : ((i.1 + m.1) % 4) / 2 = c.1 := congrArg Fin.val hc
    have hp_val : (i.1 + m.1) % 2 = ℓ.1 := congrArg Fin.val (eq_of_heq hp)
    omega
  · exact ⟨Fin.ext (by change ((i.1 + m.1) % 4) / 2 = c.1; omega),
      heq_of_eq (Fin.ext (by change (i.1 + m.1) % 2 = ℓ.1; omega))⟩

private lemma witnessWord_count (i : Fin 4) (c ℓ : Fin 2) :
    (Finset.univ.filter fun m : Fin 4 ↦
      witnessWord i m = layerSymbol (witnessParams.A c) 2 0 ℓ).card = 1 := by
  simp_rw [witnessWord_eq_iff]; fin_cases i <;> fin_cases c <;> fin_cases ℓ <;> decide

private lemma witnessWord_injective : Function.Injective witnessWord := fun i₁ i₂ hEq ↦ by
  have hiff := (witnessWord_eq_iff i₁ 0 (witnessRingIdx i₂ 0) (witnessPhaseIdx i₂ 0)).mp
    (congrFun hEq 0)
  have hc : (witnessRingIdx i₂ 0).1 = (i₂.1 % 4) / 2 := rfl
  have hp : (witnessPhaseIdx i₂ 0).1 = i₂.1 % 2 := rfl
  exact Fin.ext (by omega)

private lemma disjoint_witnessSymbolDisk {c₁ c₂ : Fin 2} (ℓ₁ : Fin (witnessParams.L c₁))
    (ℓ₂ : Fin (witnessParams.L c₂))
    (hne : (⟨c₁, ℓ₁⟩ : Σ c, Fin (witnessParams.L c)) ≠ ⟨c₂, ℓ₂⟩) :
    Disjoint (symbolDisk (layerSymbol (witnessParams.A c₁) 2 0 ℓ₁) (witnessParams.r c₁))
      (symbolDisk (layerSymbol (witnessParams.A c₂) 2 0 ℓ₂) (witnessParams.r c₂)) := by
  have hinter {a b : Fin 2} (hlt : a < b) (u v : Fin 2) :
      Disjoint (symbolDisk (layerSymbol (witnessParams.A a) 2 0 u) (witnessParams.r a))
        (symbolDisk (layerSymbol (witnessParams.A b) 2 0 v) (witnessParams.r b)) := by
    have hsep : witnessParams.r b + witnessParams.r a < witnessParams.A a - witnessParams.A b := by
      fin_cases a <;> fin_cases b <;> simp_all [witnessParams]; norm_num
    rw [symbolDisk_eq_closedBall (witnessParams.radius_pos a).le,
      symbolDisk_eq_closedBall (witnessParams.radius_pos b).le, Set.disjoint_left]
    intro z hz₁ hz₂; rw [Metric.mem_closedBall] at hz₁ hz₂
    set x₁ := layerSymbol (witnessParams.A a) 2 0 u
    set x₂ := layerSymbol (witnessParams.A b) 2 0 v
    linarith [dist_triangle4 x₁ z x₂ 0, dist_zero_right x₁, dist_zero_right x₂, dist_comm x₁ z,
      norm_layerSymbol (witnessParams.amp_pos a).le 2 0 u,
      norm_layerSymbol (witnessParams.amp_pos b).le 2 0 v]
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact hinter hlt ℓ₁ ℓ₂
  · exact (hasDisjointLayerDisks_iff witnessParams).mp witnessParams_hasDisjointLayerDisks c₁
      fun hℓ ↦ hne (congrArg (Sigma.mk c₁) hℓ)
  · exact (hinter hgt ℓ₂ ℓ₁).symm

/-- Concrete 4-codeword, 4-channel-use, 2-ring PSK constant-composition code constructed by
cyclically shifting the four constellation symbols $\{4, -4, 1, -1\}$. -/
def witnessLayeredCode : LayeredCode 4 4 2 witnessParams where
  toNMXCode :=
    { codeword := witnessWord, codeword_injective := witnessWord_injective
      codeword_mem := fun i m ↦ by
        rw [LayeredFamilyParams.constellation_def]
        exact layerSymbol_mem_multiRingConstellation witnessParams.A witnessParams.L witnessParams.α
          (witnessRingIdx i m) (witnessPhaseIdx i m)
      decodingRegion := fun i ↦
        Set.univ.pi fun m ↦ symbolDisk (witnessWord i m) (witnessParams.r (witnessRingIdx i m))
      measurableSet_decodingRegion := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_symbolDisk _ _
      disjoint_decodingRegion := fun i j hij ↦ by
        obtain ⟨m, hm⟩ := Function.ne_iff.mp (witnessWord_injective.ne hij)
        have hne : (⟨witnessRingIdx i m, witnessPhaseIdx i m⟩ :
            Σ c, Fin (witnessParams.L c)) ≠ ⟨witnessRingIdx j m, witnessPhaseIdx j m⟩ :=
          fun h ↦ hm (congrArg (fun p : Σ c, Fin (witnessParams.L c) ↦
            layerSymbol (witnessParams.A p.1) 2 0 p.2) h)
        exact Set.disjoint_left.mpr fun y hyi hyj ↦ Set.disjoint_left.mp
          (disjoint_witnessSymbolDisk (witnessPhaseIdx i m) (witnessPhaseIdx j m) hne)
          (hyi m (Set.mem_univ m)) (hyj m (Set.mem_univ m)) }
  layer_type_uniform := fun c ℓ ↦ by
    simp only [codeType_def, codewordType_def, codewordSymbolCount_def]
    simp_rw [show ∀ i m : Fin 4,
      witnessWord i m = layerSymbol (witnessParams.A c) (witnessParams.L c) (witnessParams.α c) ℓ ↔
        witnessWord i m = layerSymbol (witnessParams.A c) 2 0 ℓ from fun _ _ ↦ Iff.rfl,
      witnessWord_count _ c ℓ]; norm_num [witnessParams]
  decodingRegion_eq_pi := fun i ↦ ⟨witnessRingIdx i, witnessPhaseIdx i, fun _ ↦ rfl, rfl⟩

/-- Joint non-vacuity of the short-packet SIET converse and achievability theorems on the concrete
4-codeword, 4-use, 2-ring PSK constant-composition code `witnessLayeredCode` with $\sigma = 1$,
$k_1 = 34 / 10000$, $k_2 = 3829 / 10000$, $B = 1$, and $\delta = 0$. -/
theorem exists_joint_siet_witness :
    let ε := avgDEP 1 witnessLayeredCode.toNMXCode
    HasDisjointLayerDisks witnessParams ∧
      IsConstantComposition witnessLayeredCode.toNMXCode ∧
      (∀ x ∈ witnessParams.constellation, 0 < codeType witnessLayeredCode.toNMXCode x) ∧
      (0 < ε ∧ ε < 1) ∧
      IsNMEDCode 1 (34 / 10000) (3829 / 10000) witnessLayeredCode.toNMXCode ε 1 0 ∧
      (∃ xBar : ℂ → ℂ, IsFarthestNeighbor witnessParams.constellation xBar ∧
        gaussianQ (Real.sqrt ((∑ x ∈ witnessParams.constellation,
          (4 : ℝ) * codeType witnessLayeredCode.toNMXCode x * ‖x - xBar x‖ ^ 2) / 2)) ≤ ε) ∧
      infoRate witnessLayeredCode.toNMXCode ≤ codeEntropyBits (by decide) (by decide)
          witnessLayeredCode.toNMXCode +
        (1 / (4 : ℝ) ^ 2) * (1 / 12 - ∑ x ∈ witnessParams.constellation,
          1 / (12 * codeType witnessLayeredCode.toNMXCode x + 1)) +
        (1 / (4 : ℝ)) * (Real.logb 2 (Real.sqrt (2 * Real.pi)) -
          ∑ x ∈ witnessParams.constellation,
            Real.logb 2 (Real.sqrt (2 * Real.pi * codeType witnessLayeredCode.toNMXCode x))) -
        (Real.logb 2 (4 : ℝ) / (4 : ℝ)) * (((witnessParams.constellation.card : ℝ) - 1) / 2) ∧
      infoRate witnessLayeredCode.toNMXCode ≤ Real.logb 2 (∑ c : Fin 2,
        (⌊Real.pi / (2 * Real.arcsin (witnessParams.r c / (2 * witnessParams.A c)))⌋₊ : ℝ)) ∧
      1 - ∏ c : Fin 2, (1 - Real.exp (-(witnessParams.r c) ^ 2)) ^
          ((4 : ℝ) * witnessParams.p c) ≤ ε ∧
      (1 : ℝ) ≤ sortedEnergy (34 / 10000) (3829 / 10000) witnessLayeredCode.toNMXCode
        (strictEnergyQuantileIdx (34 / 10000) (3829 / 10000) witnessLayeredCode.toNMXCode
          (by decide) zero_lt_one) := by
  dsimp only; set C0 := witnessLayeredCode.toNMXCode; set ε := avgDEP 1 C0
  have hDisj : HasDisjointLayerDisks witnessParams := witnessParams_hasDisjointLayerDisks
  have hcc : IsConstantComposition C0 := by
    rw [isConstantComposition_iff]; intro i x hx
    obtain ⟨⟨c, ℓ⟩, rfl, _⟩ := witnessParams.existsUnique_layerSymbol hx
    rw [witnessLayeredCode.layer_type_uniform c ℓ, codewordType_def, codewordSymbolCount_def,
      show (Finset.univ.filter fun m : Fin 4 ↦ C0.codeword i m =
        layerSymbol (witnessParams.A c) (witnessParams.L c) (witnessParams.α c) ℓ).card = 1 from
        witnessWord_count i c ℓ]; norm_num [witnessParams]
  have hpos : ∀ x ∈ witnessParams.constellation, 0 < codeType C0 x := fun x hx ↦ by
    obtain ⟨⟨c, ℓ⟩, rfl, _⟩ := witnessParams.existsUnique_layerSymbol hx
    rw [witnessLayeredCode.layer_type_uniform c ℓ]; norm_num [witnessParams]
  have hexp0 : Real.exp (-(witnessParams.r 0) ^ 2 / (1 : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [witnessParams])
  have hexp1 : Real.exp (-(witnessParams.r 1) ^ 2 / (1 : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [witnessParams])
  have hprod_pos : 0 < ∏ c : Fin 2, (1 - Real.exp (-(witnessParams.r c) ^ 2 / (1 : ℝ) ^ 2)) ^
      ((4 : ℝ) * witnessParams.p c) := by
    rw [Fin.prod_univ_two]; exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hexp0) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hexp1) _)
  have hprod_lt1 : ∏ c : Fin 2, (1 - Real.exp (-(witnessParams.r c) ^ 2 / (1 : ℝ) ^ 2)) ^
      ((4 : ℝ) * witnessParams.p c) < 1 := by
    rw [Fin.prod_univ_two, show (4 : ℝ) * witnessParams.p 0 = (2 : ℕ) by norm_num [witnessParams],
      show (4 : ℝ) * witnessParams.p 1 = (2 : ℕ) by norm_num [witnessParams],
      Real.rpow_natCast, Real.rpow_natCast]
    have hp0_lt := pow_lt_one₀ (sub_nonneg.mpr hexp0.le) (sub_lt_self 1 (Real.exp_pos _))
      (by decide : 2 ≠ 0)
    have hp1_le := pow_le_one₀ (sub_nonneg.mpr hexp1.le) (sub_lt_self 1 (Real.exp_pos _)).le
      (n := 2)
    nlinarith [sq_pos_of_pos (sub_pos.mpr hexp0)]
  have hε_bounds : 0 < ε ∧ ε < 1 := by
    dsimp [ε]; rw [constComp_layeredCode_avgDEP_eq (by decide) (by decide) one_pos
      witnessLayeredCode hcc]; exact ⟨by linarith, by linarith⟩
  have heop0 : eop (34 / 10000) (3829 / 10000) C0 1 = 0 := by
    rw [layeredCode_eop_constComp_eq (by decide) (by decide) _ _ witnessLayeredCode hcc 1,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [witnessParams]
  have hNMED : IsNMEDCode 1 (34 / 10000) (3829 / 10000) C0 ε 1 0 :=
    (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨le_rfl, heop0.le⟩
  have hcard4 : witnessParams.constellation.card = 4 := by
    rw [LayeredFamilyParams.constellation_def,
      card_multiRingConstellation witnessParams.amp_pos witnessParams.amp_strictAnti,
      Fin.sum_univ_two]; decide
  obtain ⟨xBar, hxBar⟩ := exists_isFarthestNeighbor (X := witnessParams.constellation) (by omega)
  have himp := impossibility_theorem (by decide) (by decide) one_pos zero_lt_one hcc hxBar hNMED
  have hrel := infoRate_le_entropy_relaxation (by decide) (by decide) hcc hpos
  have hr_le : ∀ c : Fin 2, witnessParams.r c ≤ 2 * witnessParams.A c := fun c ↦ by
    fin_cases c <;> norm_num [witnessParams]
  have hach := achievable_region_bounds (by decide) (by decide) one_pos zero_lt_one
    witnessLayeredCode hDisj hr_le hNMED
  have hcor := cor_radius_homogeneous (by decide) (by decide) one_pos witnessLayeredCode hcc hNMED
  simp only [one_pow, div_one, mul_one] at himp hcor
  exact ⟨hDisj, hcc, hpos, hε_bounds, hNMED, ⟨xBar, hxBar, himp.1⟩, hrel, hach.2.1, hcor,
    hach.2.2.2⟩

end Papers.arxiv_2408_07807
end
