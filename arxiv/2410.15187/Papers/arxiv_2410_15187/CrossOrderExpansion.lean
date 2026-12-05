module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.AsympCovSymmetry
public import Papers.arxiv_2410_15187.CumulantDecay

/-!
# Cross-Order Cumulant Expansion and Block Bounds (`arXiv:2410.15187v1`)

Provides the Leonov-Shiryaev 2-row indecomposable expansion
(`mul_complexJointCumulant_polyspectralMeanEst_eq_sum`), per-block cumulant bounds
(`norm_crossBlock_cumulant_le`), and product telescoping helpers for Corollary 1 and
Proposition 2 under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section CrossOrderExpansion

/-- The 2-row block `twoRowRows k₁ k₂ a ⊆ Fin (k₁ + 1) ⊕ Fin (k₂ + 1)`. -/
def crossTwoRowRows (k₁ k₂ : ℕ) : Fin 2 → Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))
  | 0 => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  | 1 => Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
theorem crossTwoRowRows_zero (k₁ k₂ : ℕ) :
    crossTwoRowRows k₁ k₂ 0 = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
theorem crossTwoRowRows_one (k₁ k₂ : ℕ) :
    crossTwoRowRows k₁ k₂ 1 = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl

theorem crossTwoRowRows_disj (k₁ k₂ : ℕ) :
    Pairwise fun a b : Fin 2 ↦ Disjoint (crossTwoRowRows k₁ k₂ a) (crossTwoRowRows k₁ k₂ b) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact disjoint_left.mpr fun x h₁ h₂ ↦ by cases x <;> simp [crossTwoRowRows] at h₁ h₂

theorem crossTwoRowRows_ne (k₁ k₂ : ℕ) (a : Fin 2) : (crossTwoRowRows k₁ k₂ a).Nonempty := by
  fin_cases a
  · exact ⟨Sum.inl 0, by simp [crossTwoRowRows]⟩
  · exact ⟨Sum.inr 0, by simp [crossTwoRowRows]⟩

theorem crossTwoRowRows_cov (k₁ k₂ : ℕ) :
    Finset.univ.biUnion (crossTwoRowRows k₁ k₂) =
      (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) := by
  ext (c | d) <;> simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  · exact ⟨0, by simp [crossTwoRowRows]⟩
  · exact ⟨1, by simp [crossTwoRowRows]⟩

theorem isIndecomposablePartition_crossTwoRow_iff (k₁ k₂ : ℕ)
    (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
    IsIndecomposablePartition ((rowFinpartition (crossTwoRowRows k₁ k₂)
        (crossTwoRowRows_disj k₁ k₂) (crossTwoRowRows_ne k₁ k₂)).copy
        (crossTwoRowRows_cov k₁ k₂)) ν ↔
      IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) ν := by
  have hp : ((rowFinpartition (crossTwoRowRows k₁ k₂) (crossTwoRowRows_disj k₁ k₂)
      (crossTwoRowRows_ne k₁ k₂)).copy (crossTwoRowRows_cov k₁ k₂)).parts =
      (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)).parts := by
    rw [Finpartition.copy_parts, rowFinpartition_parts,
      twoRowFinpartition_parts (Nat.succ_pos k₁) (Nat.succ_pos k₂)]
    ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> [left; right] <;> rfl,
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) fun h ↦ ⟨1, h.symm⟩⟩
  simp only [isIndecomposablePartition_iff, hp]

theorem pairRowBlock_inj' {m n₁ n₂ : ℕ} {A : Matrix (Fin m) (Fin n₁) ℕ}
    (hA : IsBinaryPartitionMatrix A) (B : Matrix (Fin m) (Fin n₂) ℕ) :
    Function.Injective (pairRowBlock A B) := fun i₁ _ hEq ↦
  let ⟨_, hc⟩ := hA.2.1 i₁
  ((eq_colOwner_iff hA).mpr hc).trans
    ((eq_colOwner_iff hA).mpr (inl_mem_pairRowBlock.mp (hEq ▸ inl_mem_pairRowBlock.mpr hc))).symm

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℂ} {M δ : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M)
    (hdiff : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ (s.card : ℝ) * δ * M ^ (s.card - 1) := by
  classical
  induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, sub_self, norm_zero, Finset.card_empty, Nat.cast_zero,
        zero_mul, le_rfl]
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
      have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
          (a i - b i) * ∏ j ∈ s, a j + b i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) := by ring
      rw [hsplit]
      have hprod_le : ‖∏ j ∈ s, a j‖ ≤ M ^ s.card := (norm_prod _ _).le.trans <|
        (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j hj ↦ ha j (mem_insert_of_mem hj)).trans_eq (Finset.prod_const M)
      have h1 := (norm_mul_le (a i - b i) (∏ j ∈ s, a j)).trans (mul_le_mul
        (hdiff i (mem_insert_self i s)) hprod_le (norm_nonneg _)
        ((norm_nonneg _).trans (hdiff i (mem_insert_self i s))))
      have ih' := ih (fun j hj ↦ ha j (mem_insert_of_mem hj))
        (fun j hj ↦ hb j (mem_insert_of_mem hj)) (fun j hj ↦ hdiff j (mem_insert_of_mem hj))
      have h2 : ‖b i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))‖ ≤
          M * ((s.card : ℝ) * δ * M ^ (s.card - 1)) :=
        (norm_mul_le _ _).trans (mul_le_mul (hb i (mem_insert_self i s)) ih' (norm_nonneg _) hM)
      rcases Nat.eq_zero_or_pos s.card with hc | hc
      · have hs0 : s = ∅ := card_eq_zero.mp hc
        subst hs0
        simp only [Finset.prod_empty, sub_self, mul_zero, norm_zero, Nat.cast_zero, zero_mul,
          Finset.card_empty, zero_add, Nat.cast_one, one_mul, pow_zero, Nat.sub_self] at h2 ⊢
        have h1' : ‖(a i - b i) * 1‖ ≤ δ := by simpa using hdiff i (mem_insert_self i ∅)
        have h2' : ‖(0 : ℂ)‖ ≤ 0 := by simp
        simpa only [prod_empty, mul_one, add_zero] using
          (norm_add_le ((a i - b i) * 1) 0).trans (add_le_add h1' h2')
      · have hp : M * M ^ (s.card - 1) = M ^ s.card := by
          rw [← pow_succ', Nat.sub_add_cancel hc]
        refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
        rw [Nat.add_sub_cancel]; push_cast
        calc δ * M ^ s.card + M * (↑s.card * δ * M ^ (s.card - 1))
            = δ * M ^ s.card + ↑s.card * δ * (M * M ^ (s.card - 1)) := by ring
          _ = (↑s.card + 1) * δ * M ^ s.card := by rw [hp]; ring

theorem two_pi_real_mul_pow_eq (k₁ k₂ m T : ℕ) (hm : 1 ≤ m) (hm1 : m ≤ k₁ + 1)
    (hT : (0 : ℝ) < T) :
    ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) * (T : ℂ) ^ m =
      (((2 * Real.pi) ^ (m - 1) : ℝ) : ℂ) *
        ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) := by
  have hT' : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; simp [h0] at hT)
  have hexp1 : k₁ + k₂ = (m - 1) + (k₁ + 1 - m + k₂) := by omega
  have hexp2 : k₁ + k₂ + 1 = m + (k₁ + 1 - m + k₂) := by omega
  nth_rw 1 [hexp1]
  rw [hexp2, pow_add (2 * Real.pi : ℂ), pow_add (T : ℂ)]
  push_cast
  rw [div_pow]
  field_simp [hT']

theorem mem_torusBox_of_mem_prodGrid {k T : ℕ} (hT : 1 ≤ T) {θ : Fin k → ℝ}
    (hθ : θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) : θ ∈ torusBox k :=
  torusBox_def k ▸ fun j _ ↦
    Set.Ioc_subset_Icc_self ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ j)).1

private lemma zeroSumAugment_mem_grid_decomp {k T : ℕ} (hT : 1 ≤ T) {θ : Fin k → ℝ}
    (hθ : θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) (j : Fin (k + 1)) :
    zeroSumAugment θ j =
      2 * Real.pi * ((⌊zeroSumAugment θ j * (T : ℝ) / (2 * Real.pi)⌋ : ℤ) : ℝ) / (T : ℝ) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 (i : Fin k) : ∃ ℓ : ℤ, θ i = angularFourierFreq T ℓ := by
    obtain ⟨_, ℓ, hℓ⟩ := (mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ i)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using h1
  have hc₀ (m : ℤ) : ⌊2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi)⌋ = m := by
    rw [show 2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi) = m by
      field_simp [hT_ne, Real.two_pi_pos.ne'], Int.floor_intCast]
  cases j using Fin.lastCases with
  | last =>
    have hlast : zeroSumAugment θ (Fin.last k) = 2 * Real.pi * ((-∑ i, ℓ i : ℤ) : ℝ) / T := by
      rw [zeroSumAugment_last, sum_congr rfl fun i _ ↦ hℓ i]
      simp_rw [angularFourierFreq_def, ← sum_div, ← mul_sum]; push_cast; ring
    rw [hlast, hc₀]
  | cast i =>
    have hcast : zeroSumAugment θ i.castSucc = 2 * Real.pi * (ℓ i : ℝ) / T := by
      rw [zeroSumAugment_castSucc, hℓ i, angularFourierFreq_def]
    rw [hcast, hc₀]

/-- Leonov-Shiryaev 2-row expansion of `T * κ₂(M̂_{g₁}(f_{k₁}), conj M̂_{g₂}(f_{k₂}))` over
indecomposable partitions with all block sizes `≥ 2`. -/
theorem mul_complexJointCumulant_polyspectralMeanEst_eq_sum {k₁ k₂ T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) : by
      classical
      exact (
        let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
        let indecGE2 : Finset (Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :=
          (Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
            (Nat.succ_pos k₁) (Nat.succ_pos k₂)))).filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card
        (T : ℂ) * complexJointCumulant Finset.univ
            ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P =
          ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) *
            ∑ ν ∈ indecGE2, ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
                (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
                (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2),
              (g₁ p.1 * conj (g₂ p.2) * ((nonResonantIndicator p.1 *
                  nonResonantIndicator p.2 : ℝ) : ℂ)) *
                ∏ B ∈ ν.parts, complexJointCumulant B
                  (fun e ↦ sampleDFT T X (crossSignedFreq sgn p.1 p.2 e)) P) := by
  classical
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  let fGrid1 := Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T
  let fGrid2 := Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T
  let indec : Finset (Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :=
    Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
      (Nat.succ_pos k₁) (Nat.succ_pos k₂)))
  let indecGE2 := indec.filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card
  let wProd (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) : ℂ :=
    g₁ p.1 * conj (g₂ p.2) * ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)
  let kBlk (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) (B : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) : ℂ :=
    complexJointCumulant B (fun e ↦ sampleDFT T X (crossSignedFreq sgn p.1 p.2 e)) P
  let κ := (Fin k₁ → ℝ) ⊕ (Fin k₂ → ℝ)
  let J : Fin 2 → Finset κ
    | 0 => fGrid1.map ⟨Sum.inl, Sum.inl_injective⟩
    | 1 => fGrid2.map ⟨Sum.inr, Sum.inr_injective⟩
  let c₀ : ℂ := (2 * Real.pi : ℂ) ^ k₁ / (T : ℂ) ^ (k₁ + 1)
  let c₁ : ℂ := (2 * Real.pi : ℂ) ^ k₂ / (T : ℂ) ^ (k₂ + 1)
  let c (a : Fin 2) (u : κ) : ℂ :=
    if a = 0 then Sum.elim (fun θ ↦ c₀ * (g₁ θ * (nonResonantIndicator θ : ℂ))) (fun _ ↦ 0) u
    else Sum.elim (fun _ ↦ 0) (fun φ ↦ c₁ * (conj (g₂ φ) * (nonResonantIndicator φ : ℂ))) u
  let W (a : Fin 2) (u : κ) (ω : Ω) : ℂ :=
    if a = 0 then Sum.elim (fun θ ↦ ∏ j : Fin (k₁ + 1), sampleDFT T X (zeroSumAugment θ j) ω)
      (fun _ ↦ 0) u
    else Sum.elim (fun _ ↦ 0) (fun φ ↦ ∏ d : Fin (k₂ + 1),
      sampleDFT T X (-zeroSumAugment φ d) ω) u
  have hZ_eq : (![polyspectralMeanEst T X g₁,
      fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] : Fin 2 → Ω → ℂ) =
      fun a ω ↦ ∑ u ∈ J a, c a u * W a u ω := by
    ext a ω; fin_cases a
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, polyspectralMeanEst_eq_sum_sampleDFT, J,
        sum_map, Function.Embedding.coeFn_mk, c, W, c₀, mul_sum, ↓reduceIte, Sum.elim_inl, fGrid1]
      exact sum_congr rfl fun θ _ ↦ by ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, J, sum_map,
        Function.Embedding.coeFn_mk, c, W, c₁, polyspectralMeanEst_eq_sum_sampleDFT, map_mul,
        map_div₀, map_pow, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_natCast, map_sum,
        map_prod, conj_sampleDFT, mul_sum, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte,
        Sum.elim_inr, fGrid2]
      exact sum_congr rfl fun φ _ ↦ by ring
  have hW_int : ∀ f ∈ Fintype.piFinset J, ∀ B : Finset (Fin 2), B.Nonempty →
      Integrable (fun ω ↦ ∏ i ∈ B, W i (f i) ω) P := fun f hf B hB ↦ by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hf 0)
    obtain ⟨φ, _, hφ⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hf 1)
    let Zf : (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)) → Ω → ℂ :=
      fun e ω ↦ sampleDFT T X (crossSignedFreq sgn θ φ e) ω
    have hZf_mem : ∀ e ∈ (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))),
        MemLp (Zf e) ((Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))).card : ℝ≥0∞) P :=
      fun e _ ↦ by
        rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          show k₁ + 1 + (k₂ + 1) = k₁ + k₂ + 2 by omega]
        exact memLp_sampleDFT (fun t ↦ hX.memLp t) T _
    have hW0 (ω : Ω) : W 0 (f 0) ω = ∏ e ∈ crossTwoRowRows k₁ k₂ 0, Zf e ω := by
      have h0 : f 0 = Sum.inl θ := hθ.symm
      rw [h0]; simp only [W, ↓reduceIte, Sum.elim_inl, crossTwoRowRows, prod_map,
        Function.Embedding.coeFn_mk]
      exact prod_congr rfl fun j _ ↦ by simp [Zf, sgn]
    have hW1 (ω : Ω) : W 1 (f 1) ω = ∏ e ∈ crossTwoRowRows k₁ k₂ 1, Zf e ω := by
      have h1 : f 1 = Sum.inr φ := hφ.symm
      rw [h1]; simp only [W, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Sum.elim_inr,
        crossTwoRowRows, prod_map, Function.Embedding.coeFn_mk]
      exact prod_congr rfl fun d _ ↦ by simp [Zf, sgn]
    have hprod_eq (ω : Ω) : (∏ i ∈ B, W i (f i) ω) =
        ∏ e ∈ B.biUnion (crossTwoRowRows k₁ k₂), Zf e ω := by
      rw [prod_biUnion fun a _ b _ hab ↦ crossTwoRowRows_disj k₁ k₂ hab]
      refine prod_congr rfl fun i _ ↦ ?_
      fin_cases i; exacts [hW0 ω, hW1 ω]
    simp_rw [hprod_eq]
    have hBne : (B.biUnion (crossTwoRowRows k₁ k₂)).Nonempty :=
      let ⟨i₀, hi₀⟩ := hB; let ⟨e₀, he₀⟩ := crossTwoRowRows_ne k₁ k₂ i₀
      ⟨e₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, he₀⟩⟩
    exact integrable_prod_of_memLp hZf_mem (subset_univ _) hBne
  have hsum := complexJointCumulant_finsetSum J c W hW_int
  let pairEmbFun : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) → Fin 2 → κ :=
    fun p a ↦ if a = 0 then Sum.inl p.1 else Sum.inr p.2
  let pairEmb : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) ↪ (Fin 2 → κ) :=
    ⟨pairEmbFun, fun p₁ p₂ h ↦ by
      have h0 : pairEmbFun p₁ 0 = pairEmbFun p₂ 0 := congrFun h 0
      have h1 : pairEmbFun p₁ 1 = pairEmbFun p₂ 1 := congrFun h 1
      change Sum.inl p₁.1 = Sum.inl p₂.1 at h0
      change Sum.inr p₁.2 = Sum.inr p₂.2 at h1
      exact Prod.ext (Sum.inl.inj h0) (Sum.inr.inj h1)⟩
  have hpe0 (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) : pairEmb p 0 = Sum.inl p.1 := rfl
  have hpe1 (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) : pairEmb p 1 = Sum.inr p.2 := rfl
  have himg : Fintype.piFinset J = (fGrid1 ×ˢ fGrid2).map pairEmb := by
    ext f; simp only [Fintype.mem_piFinset, Finset.mem_map, mem_product]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · obtain ⟨θ, hθ, h0⟩ := Finset.mem_map.mp (hf 0)
      obtain ⟨φ, hφ, h1⟩ := Finset.mem_map.mp (hf 1)
      refine ⟨(θ, φ), ⟨hθ, hφ⟩, funext fun a ↦ ?_⟩
      fin_cases a
      · exact (hpe0 (θ, φ)).trans h0
      · exact (hpe1 (θ, φ)).trans h1
    · rintro ⟨⟨θ, φ⟩, ⟨hθ, hφ⟩, rfl⟩ a
      fin_cases a
      · exact Finset.mem_map.mpr ⟨θ, hθ, (hpe0 (θ, φ)).symm⟩
      · exact Finset.mem_map.mpr ⟨φ, hφ, (hpe1 (θ, φ)).symm⟩
  rw [hZ_eq, hsum, himg, sum_map]
  have hc_prod (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :
      ∏ i : Fin 2, c i (pairEmb p i) = (c₀ * c₁) * wProd p := by
    rw [Fin.prod_univ_two, hpe0, hpe1]
    simp only [c, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Sum.elim_inl, Sum.elim_inr,
      wProd, ofReal_mul]
    ring
  have hW_prod (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :
      complexJointCumulant Finset.univ (fun a ↦ W a (pairEmb p a)) P =
        ∑ ν ∈ indec, ∏ B ∈ ν.parts, kBlk p B := by
    have hcongr : complexJointCumulant Finset.univ (fun a ↦ W a (pairEmb p a)) P =
        complexJointCumulant Finset.univ (fun a ω ↦
          ∏ e ∈ crossTwoRowRows k₁ k₂ a, sampleDFT T X (crossSignedFreq sgn p.1 p.2 e) ω) P :=
      complexJointCumulant_congr fun a _ ω ↦ by
        fin_cases a
        · change W 0 (pairEmb p 0) ω = ∏ e ∈ crossTwoRowRows k₁ k₂ 0,
            sampleDFT T X (crossSignedFreq sgn p.1 p.2 e) ω
          rw [hpe0]
          simp only [W, ↓reduceIte, Sum.elim_inl, crossTwoRowRows, prod_map,
            Function.Embedding.coeFn_mk]
          exact prod_congr rfl fun j _ ↦ by simp [sgn]
        · change W 1 (pairEmb p 1) ω = ∏ e ∈ crossTwoRowRows k₁ k₂ 1,
            sampleDFT T X (crossSignedFreq sgn p.1 p.2 e) ω
          rw [hpe1]
          simp only [W, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Sum.elim_inr,
            crossTwoRowRows, prod_map, Function.Embedding.coeFn_mk]
          exact prod_congr rfl fun d _ ↦ by simp [sgn]
    rw [hcongr, complexJointCumulant_prod_eq_sum_indecomposable (crossTwoRowRows k₁ k₂)
      (crossTwoRowRows_disj k₁ k₂) (crossTwoRowRows_ne k₁ k₂)]
    refine Finset.sum_nbij (fun ν ↦ ν.copy (crossTwoRowRows_cov k₁ k₂)) (fun ν hν ↦ ?_)
      (fun ν₁ _ ν₂ _ h ↦ Finpartition.ext <| by
        simpa [Finpartition.copy_parts] using congrArg Finpartition.parts h)
      (fun σ hσ ↦ ⟨σ.copy (crossTwoRowRows_cov k₁ k₂).symm, ?_,
        Finpartition.ext <| by simp [Finpartition.copy_parts]⟩)
      fun ν _ ↦ rfl
    · refine mem_filter.mpr ⟨mem_univ _, (isIndecomposablePartition_crossTwoRow_iff k₁ k₂ _).mp ?_⟩
      simpa only [isIndecomposablePartition_iff, Finpartition.copy_parts] using (mem_filter.mp hν).2
    · refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have hσ' := (isIndecomposablePartition_crossTwoRow_iff k₁ k₂ σ).mpr (mem_filter.mp hσ).2
      simpa only [isIndecomposablePartition_iff, Finpartition.copy_parts] using hσ'
  simp_rw [hc_prod, hW_prod, mul_assoc (c₀ * c₁), ← mul_sum, ← mul_assoc]
  have hpref : (T : ℂ) * (c₀ * c₁) = (2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1) := by
    have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀, c₁]; rw [pow_add, pow_add]; field_simp [hT_ne]; ring
  rw [mul_assoc (T : ℂ) c₀ c₁, hpref]; congr 1
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_subset (s₁ := indecGE2) (fun ν hν ↦ (mem_filter.mp hν).1) fun ν hν hn ↦
    sum_eq_zero fun p _ ↦ by
      obtain ⟨B, hB, hBlt⟩ : ∃ B ∈ ν.parts, ¬ 2 ≤ B.card := by
        by_contra! h; exact hn (mem_filter.mpr ⟨hν, h⟩)
      exact mul_eq_zero_of_right _ (prod_eq_zero hB
        (complexJointCumulant_finset_sampleDFT_eq_zero_of_card_eq_one_of_mean_zero
          (by have := one_le_card.mpr (ν.nonempty_of_mem_parts hB); omega)
          (hX.mono (by have := card_le_univ B; simp at this; omega))
          ((isZeroMean_def X P).mp hmean 0) T _))]
  refine sum_congr rfl fun ν _ ↦ (sum_subset (filter_subset _ _) fun p hp hpn ↦ ?_).symm
  rcases (by rw [mem_filter] at hpn; exact not_and_or.mp fun h ↦ hpn ⟨hp, h⟩ :
      ¬ isNonResonantFreq p.1 ∨ ¬ isNonResonantFreq p.2) with h1 | h2
  · simp [wProd, nonResonantIndicator_of_neg, h1]
  · simp [wProd, nonResonantIndicator_of_neg, h2]

/-- Block cumulant bound for cross-order 2-row partitions: bounded by `T * blockCumulantNorm`
when block `B` resonates mod `2π` and by `blockCumulantNorm` otherwise. -/
theorem norm_crossBlock_cumulant_le {k₁ k₂ T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    (sgn : Fin 2 → Bool)
    {ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    (hB2 : ∀ B ∈ ν.parts, 2 ≤ B.card)
    {p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)}
    (hp : p ∈ (Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
        (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T))
    {B : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))} (hB : B ∈ ν.parts) : by
    classical exact
    ‖complexJointCumulant B (fun e ↦ sampleDFT T X (crossSignedFreq sgn p.1 p.2 e)) P‖ ≤
      (if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (q : ℝ)
        then (T : ℝ) else 1) * blockCumulantNorm B.card X P := by
  classical
  have hB_card := hB2 B hB
  have hBle : B.card ≤ k₁ + k₂ + 2 :=
    (card_le_univ B).trans_eq (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
  have hhB : HasCumulantFirstMoment (B.card - 1) X P := hh1 (B.card - 1) (by omega) (by omega)
  have hp1 := (mem_product.mp hp).1; have hp2 := (mem_product.mp hp).2
  by_cases hres : ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (q : ℝ)
  · rw [ite_eq_left hres]
    let ξ₀ : Fin (B.card - 1) → ℝ := fun i ↦ crossSignedFreq sgn p.1 p.2
      (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1
    have ha := norm_add_le ((T : ℂ) * polyspectralDensity X P ξ₀)
      (complexJointCumulant B (fun e ↦ sampleDFT T X (crossSignedFreq sgn p.1 p.2 e)) P -
        (T : ℂ) * polyspectralDensity X P ξ₀)
    rw [add_sub_cancel] at ha
    have hT_le : ‖(T : ℂ) * polyspectralDensity X P ξ₀‖ ≤
        (T : ℝ) * cumulantZeroNorm (B.card - 1) X P := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_polyspectralDensity_le
        (summable_abs_autocumulant_of_hasCumulantFirstMoment hhB) ξ₀) (Nat.cast_nonneg T)
    have hres_e := norm_complexJointCumulant_finset_sampleDFT_resonant_le
      (ν.nonempty_of_mem_parts hB) (hX.mono hBle) hhB T hres
    rw [blockCumulantNorm_def, mul_add]
    linarith [ha, hT_le, hres_e, le_mul_of_one_le_left
      (mul_nonneg zero_le_two (cumulantFirstMomentNorm_nonneg (B.card - 1) X P))
      (by exact_mod_cast hT : (1 : ℝ) ≤ T)]
  · rw [ite_eq_right hres, one_mul, blockCumulantNorm_def]
    have hgrid : ∀ e ∈ B, ∃ ℓ : ℤ, crossSignedFreq sgn p.1 p.2 e = angularFourierFreq T ℓ :=
      fun e _ ↦ by
        rcases e with c | d
        · have haug := zeroSumAugment_mem_grid_decomp hT hp1 c
          let q := ⌊zeroSumAugment p.1 c * T / (2 * Real.pi)⌋
          rw [crossSignedFreq_inl, haug, ← angularFourierFreq_def]
          by_cases hs : sgn 0
          · exact ⟨-q, by simp [q, hs, angularFourierFreq_neg]⟩
          · exact ⟨q, by simp [q, hs]⟩
        · have haug := zeroSumAugment_mem_grid_decomp hT hp2 d
          let q := ⌊zeroSumAugment p.2 d * T / (2 * Real.pi)⌋
          rw [crossSignedFreq_inr, haug, ← angularFourierFreq_def]
          by_cases hs : sgn 1
          · exact ⟨-q, by simp [q, hs, angularFourierFreq_neg]⟩
          · exact ⟨q, by simp [q, hs]⟩
    linarith [cumulantZeroNorm_nonneg (B.card - 1) X P,
      norm_complexJointCumulant_finset_sampleDFT_nonresonant_grid_le hT
        (ν.nonempty_of_mem_parts hB) (hX.mono hBle) hhB hgrid hres]

end CrossOrderExpansion

end Papers.arxiv_2410_15187
