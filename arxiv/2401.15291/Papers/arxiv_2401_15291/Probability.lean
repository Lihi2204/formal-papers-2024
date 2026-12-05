module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorsa Fathollahi, Mary Wootters, "Improved
   Construction of Robust Gray Code", arXiv:2401.15291 (v1), https://arxiv.org/abs/2401.15291v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15291.Decoder
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Binomial
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Finite Noise Channel, Marginals, Code Failure Lower Bound, and Noise Chernoff Bound

Formalizes the finite binary symmetric channel `berVecPMF`, the joint noise-and-coin space
`noiseAndCoinsPMF`, the repetition-plus-coin distribution `berVecAndCoinPMF`, chunk marginal
identities, binomial subset restrictions, the base-code failure probability `codeFailProb`, the
minimum-distance lower bound `lem_pfail`, the majority-vote repetition bound `lem_dist_2dc`, and
the binary noise Chernoff bound `lem_noise_chernoff`.

## Main declarations

- `Papers.arxiv_2401_15291.berVecWeight`, `berVecPMF`: Bernoulli(`p`)^`n` PMF on
  `Fin n → ZMod 2`.
- `Papers.arxiv_2401_15291.berVecAndCoinPMF`, `noiseAndCoinsPMF`: joint PMFs including
  uniform tie-breaking coin flips.
- `Papers.arxiv_2401_15291.codeFailProb`: worst-case base-code decoding failure probability.
- `Papers.arxiv_2401_15291.lem_pfail`: failure-probability lower bound for any deterministic
  base decoder `decC` via codeword-pair involution on a minimum-weight nonzero codeword.
- `Papers.arxiv_2401_15291.lem_dist_2dc`: majority-vote error probability for the length-`D(C)`
  repetition code bounded by `codeFailProb`.
- `Papers.arxiv_2401_15291.lem_noise_chernoff`: exponential tail bound on closer-to-wrong-word
  noise via `ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`):
- `\label{def:prob-fail}` (`L137–L144`): `codeFailProb`.
- `\label{lem:pfail}` (`L641–L667`): `lem_pfail`.
- `\label{lem:dist-2dc}` (`L670–L683`): `lem_dist_2dc`.
- `\label{lem:noise-chernoff}` (`L686–L691`): `lem_noise_chernoff`.
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### Finite Bernoulli Vector PMFs -/

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;> simp

private lemma zmod2_ne_add_iff (a b c : ZMod 2) (hab : a ≠ b) : b ≠ a + c ↔ c ≠ 1 := by
  revert a b c hab
  decide

private lemma hammingNorm_eq_card_filter_eq_one {ι : Type*} [Fintype ι] (η : ι → ZMod 2) :
    hammingNorm η = (Finset.univ.filter fun i ↦ η i = 1).card := by
  rw [← hammingDist_zero_right, TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
  congr 1; ext i; simp [zmod2_ne_zero_iff_eq_one]

private lemma hammingNorm_add_const_one {D : ℕ} (y : Fin D → ZMod 2) :
    hammingNorm (Function.const (Fin D) (1 : ZMod 2) + y) = D - hammingNorm y := by
  have h0 : hammingNorm (Function.const (Fin D) (1 : ZMod 2) + y) =
      (Finset.univ.filter (fun q : Fin D ↦ y q = 0)).card := by
    rw [← hammingDist_zero_right, TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
    congr 1; ext q
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Function.const_apply, Pi.zero_apply,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one' (y q) with hq | hq
    · simp [hq]
    · simp only [hq]; decide
  have h1 : hammingNorm y = (Finset.univ.filter (fun q : Fin D ↦ ¬ (y q = 0))).card := by
    rw [← hammingDist_zero_right, TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
    congr 1; ext q; simp
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun q : Fin D ↦ y q = 0)
  rw [Finset.card_fin] at hpart; omega

/-- Probability mass of `η : Fin n → ZMod 2` under `Ber(p)^n`. -/
def berVecWeight (n : ℕ) (p : ℝ) (η : Fin n → ZMod 2) : ℝ :=
  p ^ hammingNorm η * (1 - p) ^ (n - hammingNorm η)

lemma berVecWeight_def (n : ℕ) (p : ℝ) (η : Fin n → ZMod 2) :
    berVecWeight n p η = p ^ hammingNorm η * (1 - p) ^ (n - hammingNorm η) := (rfl)

lemma berVecWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : Fin n → ZMod 2) :
    0 ≤ berVecWeight n p η :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma prod_ite_zmod2_eq {ι : Type*} [Fintype ι] (p : ℝ) (η : ι → ZMod 2) :
    p ^ hammingNorm η * (1 - p) ^ (Fintype.card ι - hammingNorm η) =
      ∏ i : ι, (if η i = 0 then 1 - p else p) := by
  rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]; ring

lemma berVecWeight_eq_prod (n : ℕ) (p : ℝ) (η : Fin n → ZMod 2) :
    berVecWeight n p η = ∏ i : Fin n, (if η i = 0 then 1 - p else p) := by
  rw [berVecWeight_def, ← prod_ite_zmod2_eq p η, Fintype.card_fin]

private lemma sum_prod_ite_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ η : ι → ZMod 2, ∏ i : ι, (if η i = 0 then 1 - p else p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (x : ZMod 2) ↦ if x = 0 then 1 - p else p)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have hz : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by decide
  rw [hz, Finset.sum_insert (by decide), Finset.sum_singleton]; simp

lemma sum_berVecWeight (n : ℕ) (p : ℝ) :
    ∑ η : Fin n → ZMod 2, berVecWeight n p η = 1 := by
  simp_rw [berVecWeight_eq_prod]; exact sum_prod_ite_zmod2 p

lemma berVecWeight_blockLen_eq_mul (n D : ℕ) (p : ℝ) (η : Fin (blockLen n D) → ZMod 2) :
    berVecWeight (blockLen n D) p η =
      berVecWeight D p (chunkS1 η) * berVecWeight n p (chunkC1 η) *
        berVecWeight D p (chunkS2 η) * berVecWeight n p (chunkC2 η) *
        berVecWeight D p (chunkS3 η) := by
  have hs1 : chunkS1 (0 : Fin (blockLen n D) → ZMod 2) = 0 := by ext; rw [chunkS1_def]; rfl
  have hc1 : chunkC1 (0 : Fin (blockLen n D) → ZMod 2) = 0 := by ext; rw [chunkC1_def]; rfl
  have hs2 : chunkS2 (0 : Fin (blockLen n D) → ZMod 2) = 0 := by ext; rw [chunkS2_def]; rfl
  have hc2 : chunkC2 (0 : Fin (blockLen n D) → ZMod 2) = 0 := by ext; rw [chunkC2_def]; rfl
  have hs3 : chunkS3 (0 : Fin (blockLen n D) → ZMod 2) = 0 := by ext; rw [chunkS3_def]; rfl
  have hnorm : hammingNorm η =
      hammingNorm (chunkS1 η) + hammingNorm (chunkC1 η) + hammingNorm (chunkS2 η) +
        hammingNorm (chunkC2 η) + hammingNorm (chunkS3 η) := by
    simpa [hammingDist_zero_right, hs1, hc1, hs2, hc2, hs3] using hammingDist_eq_sum_chunks η 0
  have hle : ∀ {m : ℕ} (x : Fin m → ZMod 2), hammingNorm x ≤ m := fun x ↦ by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := x))
  have h1 := hle (chunkS1 η); have h2 := hle (chunkC1 η); have h3 := hle (chunkS2 η)
  have h4 := hle (chunkC2 η); have h5 := hle (chunkS3 η)
  have hcomp : blockLen n D -
      (hammingNorm (chunkS1 η) + hammingNorm (chunkC1 η) + hammingNorm (chunkS2 η) +
        hammingNorm (chunkC2 η) + hammingNorm (chunkS3 η)) =
      (D - hammingNorm (chunkS1 η)) + (n - hammingNorm (chunkC1 η)) +
        (D - hammingNorm (chunkS2 η)) + (n - hammingNorm (chunkC2 η)) +
        (D - hammingNorm (chunkS3 η)) := by rw [blockLen_def]; omega
  simp only [berVecWeight_def, hnorm, hcomp, pow_add]; ring

private lemma sum_ennreal_ofReal_berVecWeight (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ η : Fin n → ZMod 2, ENNReal.ofReal (berVecWeight n p η) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ berVecWeight_nonneg hp0 hp1 η),
    sum_berVecWeight, ENNReal.ofReal_one]

/-- Product Bernoulli PMF `Ber(p)^n` on `Fin n → ZMod 2`. -/
noncomputable def berVecPMF (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → ZMod 2) :=
  PMF.ofFintype (fun η ↦ ENNReal.ofReal (berVecWeight n p η))
    (sum_ennreal_ofReal_berVecWeight n hp0 hp1)

@[simp]
lemma berVecPMF_apply (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : Fin n → ZMod 2) :
    berVecPMF n hp0 hp1 η = ENNReal.ofReal (berVecWeight n p η) :=
  PMF.ofFintype_apply _ η

lemma berVecPMF_toMeasure_real (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ s)] :
    (berVecPMF n hp0 hp1).toMeasure.real s =
      ∑ η : Fin n → ZMod 2, if η ∈ s then berVecWeight n p η else 0 := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun η _ ↦ ?_
    by_cases hη : η ∈ s <;> simp [hη, berVecWeight_nonneg hp0 hp1 η]
  · intro η _; by_cases hη : η ∈ s <;> simp [hη]

private lemma sum_ennreal_ofReal_berVecAndCoin (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ q : (Fin d → ZMod 2) × Bool, ENNReal.ofReal (berVecWeight d p q.1 / 2) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ div_nonneg (berVecWeight_nonneg hp0 hp1 q.1)
    (by norm_num)), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show ∑ η : Fin d → ZMod 2, (2 : ℝ) * (berVecWeight d p η / 2) =
    ∑ η : Fin d → ZMod 2, berVecWeight d p η from Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_berVecWeight, ENNReal.ofReal_one]

/-- Joint PMF of Bernoulli(`p`)^`d` noise and a single uniform tie-breaking coin bit. -/
noncomputable def berVecAndCoinPMF (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Fin d → ZMod 2) × Bool) :=
  PMF.ofFintype (fun q ↦ ENNReal.ofReal (berVecWeight d p q.1 / 2))
    (sum_ennreal_ofReal_berVecAndCoin d hp0 hp1)

@[simp]
lemma berVecAndCoinPMF_apply (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : (Fin d → ZMod 2) × Bool) :
    berVecAndCoinPMF d hp0 hp1 q = ENNReal.ofReal (berVecWeight d p q.1 / 2) :=
  PMF.ofFintype_apply _ q

lemma berVecAndCoinPMF_toMeasure_real (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Set ((Fin d → ZMod 2) × Bool)) [DecidablePred (· ∈ s)] :
    (berVecAndCoinPMF d hp0 hp1).toMeasure.real s =
      ∑ q : (Fin d → ZMod 2) × Bool, if q ∈ s then berVecWeight d p q.1 / 2 else 0 := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q ∈ s
    · simp only [Set.indicator_of_mem hq, berVecAndCoinPMF_apply, ↓reduceIte, hq]
      exact ENNReal.toReal_ofReal (div_nonneg (berVecWeight_nonneg hp0 hp1 q.1) (by norm_num))
    · simp [hq]
  · intro q _; by_cases hq : q ∈ s <;> simp [hq]

private lemma sum_ennreal_ofReal_noiseAndCoins (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x : (Fin d → ZMod 2) × (Fin 3 → Bool), ENNReal.ofReal (berVecWeight d p x.1 / 8) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (berVecWeight_nonneg hp0 hp1 x.1)
    (by norm_num)), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show ∑ η : Fin d → ZMod 2, (2 : ℝ) ^ 3 * (berVecWeight d p η / 8) =
    ∑ η : Fin d → ZMod 2, berVecWeight d p η from Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_berVecWeight, ENNReal.ofReal_one]

/-- Joint PMF of Bernoulli(`p`)^`d` channel noise and 3 independent uniform tie-breaking coins. -/
noncomputable def noiseAndCoinsPMF (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Fin d → ZMod 2) × (Fin 3 → Bool)) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (berVecWeight d p x.1 / 8))
    (sum_ennreal_ofReal_noiseAndCoins d hp0 hp1)

@[simp]
lemma noiseAndCoinsPMF_apply (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : (Fin d → ZMod 2) × (Fin 3 → Bool)) :
    noiseAndCoinsPMF d hp0 hp1 x = ENNReal.ofReal (berVecWeight d p x.1 / 8) :=
  PMF.ofFintype_apply _ x

lemma noiseAndCoinsPMF_toMeasure_real (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Set ((Fin d → ZMod 2) × (Fin 3 → Bool))) [DecidablePred (· ∈ s)] :
    (noiseAndCoinsPMF d hp0 hp1).toMeasure.real s =
      ∑ x : (Fin d → ZMod 2) × (Fin 3 → Bool),
        if x ∈ s then berVecWeight d p x.1 / 8 else 0 := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, noiseAndCoinsPMF_apply, ↓reduceIte, hx]
      exact ENNReal.toReal_ofReal (div_nonneg (berVecWeight_nonneg hp0 hp1 x.1) (by norm_num))
    · simp [hx]
  · intro x _; by_cases hx : x ∈ s <;> simp [hx]

/-! ### Marginals, Chunk Pushforwards, and Binomial Subset Restriction -/

private lemma pmf_toMeasure_real_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : PMF α) (f : α → β) (ν : PMF β) (hmap : μ.map f = ν) (P : β → Prop) :
    μ.toMeasure.real {x | P (f x)} = ν.toMeasure.real {y | P y} := by
  have hm : Measurable f := .of_discrete
  change μ.toMeasure.real (f ⁻¹' {y | P y}) = _
  rw [← MeasureTheory.map_measureReal_apply hm .of_discrete, PMF.toMeasure_map f μ hm, hmap]

@[simp]
lemma noiseAndCoinsPMF_map_fst (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF d hp0 hp1).map Prod.fst = berVecPMF d hp0 hp1 := by
  classical
  ext η
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim),
    Fintype.sum_prod_type]
  simp only [noiseAndCoinsPMF_apply, berVecPMF_apply]
  rw [Finset.sum_eq_single η]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num; ring
  · intro η' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ η) h

lemma noiseAndCoinsPMF_toMeasure_real_fst (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin d → ZMod 2) → Prop) :
    (noiseAndCoinsPMF d hp0 hp1).toMeasure.real {x | P x.1} =
      (berVecPMF d hp0 hp1).toMeasure.real {η | P η} :=
  pmf_toMeasure_real_preimage _ Prod.fst _ (noiseAndCoinsPMF_map_fst d hp0 hp1) P

private def splitFinEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → ZMod 2) ≃ (S → ZMod 2) × ((Finset.univ \ S : Finset (Fin n)) → ZMod 2) where
  toFun η := (fun i ↦ η i.1, fun j ↦ η j.1)
  invFun t i :=
    if hi : i ∈ S then t.1 ⟨i, hi⟩
    else t.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  left_inv η := by ext i; dsimp; split_ifs <;> rfl
  right_inv t := by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi; simp [hi]

private lemma sum_berVecWeight_split {n : ℕ} (p : ℝ) (S : Finset (Fin n))
    (g : (S → ZMod 2) → ℝ) :
    (∑ η : Fin n → ZMod 2, g (fun i ↦ η i.1) * berVecWeight n p η) =
      ∑ η₁ : S → ZMod 2, g η₁ * ∏ i : S, (if η₁ i = 0 then 1 - p else p) := by
  classical
  have hprod : ∀ η : Fin n → ZMod 2, berVecWeight n p η =
      (∏ i : S, (if η i.1 = 0 then 1 - p else p)) *
        (∏ j : ↥(Finset.univ \ S : Finset (Fin n)), (if η j.1 = 0 then 1 - p else p)) := by
    intro η; rw [berVecWeight_eq_prod, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1 <;> exact (Finset.prod_coe_sort _ fun i ↦ if η i = 0 then 1 - p else p).symm
  rw [← Equiv.sum_comp (splitFinEquiv S).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
  have hrew : ∀ η₂ : ↥(Finset.univ \ S : Finset (Fin n)) → ZMod 2,
      g (fun i : S ↦ (splitFinEquiv S).symm (η₁, η₂) i.1) *
        berVecWeight n p ((splitFinEquiv S).symm (η₁, η₂)) =
        (g η₁ * ∏ i : S, (if η₁ i = 0 then 1 - p else p)) *
          ∏ j : ↥(Finset.univ \ S : Finset (Fin n)), (if η₂ j = 0 then 1 - p else p) := by
    intro η₂
    have heq1 : (fun i : S ↦ (splitFinEquiv S).symm (η₁, η₂) i.1) = η₁ := by
      ext i; simp [splitFinEquiv, i.2]
    have hp1 : ∏ i : S, (if (splitFinEquiv S).symm (η₁, η₂) i.1 = 0 then 1 - p else p) =
        ∏ i : S, (if η₁ i = 0 then 1 - p else p) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [splitFinEquiv, i.2]
    have hp2 : ∏ j : ↥(Finset.univ \ S : Finset (Fin n)),
        (if (splitFinEquiv S).symm (η₁, η₂) j.1 = 0 then 1 - p else p) =
        ∏ j : ↥(Finset.univ \ S : Finset (Fin n)), (if η₂ j = 0 then 1 - p else p) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [splitFinEquiv, (Finset.mem_sdiff.mp j.2).2]
    rw [hprod, heq1, hp1, hp2]; ring
  simp_rw [hrew, ← Finset.mul_sum, sum_prod_ite_zmod2, mul_one]

private def offsetEmb (m d off : ℕ) (hoff : off + m ≤ d) : Fin m ↪ Fin d :=
  ⟨fun j ↦ ⟨off + j.val, by omega⟩,
   fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma sum_berVecWeight_emb {n m : ℕ} (p : ℝ) (f : (Fin n → ZMod 2) → Fin m → ZMod 2)
    (ι : Fin m ↪ Fin n) (hf : ∀ η j, f η j = η (ι j)) (c : Fin m → ZMod 2) :
    (∑ η : Fin n → ZMod 2, if c = f η then berVecWeight n p η else 0) = berVecWeight m p c := by
  classical
  let S : Finset (Fin n) := Finset.univ.map ι
  let e : Fin m ≃ S := Equiv.ofBijective
    (fun j ↦ ⟨ι j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun _ _ h ↦ ι.injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  let g : (S → ZMod 2) → ℝ := fun η₁ ↦ if c = (fun j ↦ η₁ (e j)) then 1 else 0
  have hlhs : (∑ η : Fin n → ZMod 2, if c = f η then berVecWeight n p η else 0) =
      ∑ η : Fin n → ZMod 2, g (fun i ↦ η i.1) * berVecWeight n p η :=
    Finset.sum_congr rfl fun η _ ↦ by
      rw [show f η = fun j ↦ η ((e j).1) from funext fun j ↦ hf η j]; dsimp [g]; split_ifs <;> ring
  rw [hlhs, sum_berVecWeight_split]
  let efun : (Fin m → ZMod 2) ≃ (S → ZMod 2) :=
    { toFun := fun η₀ s ↦ η₀ (e.symm s), invFun := fun η₁ j ↦ η₁ (e j)
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp }
  rw [← Equiv.sum_comp efun]
  have hterm : ∀ η₀ : Fin m → ZMod 2,
      g (efun η₀) * ∏ i : S, (if efun η₀ i = 0 then 1 - p else p) =
        if c = η₀ then berVecWeight m p η₀ else 0 := fun η₀ ↦ by
    have hg : g (efun η₀) = if c = η₀ then 1 else 0 := by
      dsimp [g, efun]; simp [Equiv.symm_apply_apply]
    have hp : (∏ i : S, (if efun η₀ i = 0 then 1 - p else p)) = berVecWeight m p η₀ := by
      rw [berVecWeight_eq_prod]
      exact Equiv.prod_comp e.symm (fun j ↦ if η₀ j = 0 then 1 - p else p)
    rw [hg, hp]; split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ c) h

private lemma berVecPMF_map_of_sum_eq {n m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → ZMod 2) → Fin m → ZMod 2)
    (hf : ∀ c, (∑ η : Fin n → ZMod 2, if c = f η then berVecWeight n p η else 0) =
      berVecWeight m p c) :
    (berVecPMF n hp0 hp1).map f = berVecPMF m hp0 hp1 := by
  classical
  ext c
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [berVecPMF_apply, ← hf c]; rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> simp
  · intro η _; split_ifs; exacts [berVecWeight_nonneg hp0 hp1 η, le_rfl]

@[simp]
lemma berVecPMF_map_chunkC1 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berVecPMF (blockLen n D) hp0 hp1).map (chunkC1 (n := n) (D := D)) =
      berVecPMF n hp0 hp1 :=
  berVecPMF_map_of_sum_eq hp0 hp1 chunkC1
    (sum_berVecWeight_emb p chunkC1 (offsetEmb n (blockLen n D) D (by rw [blockLen_def]; omega))
      fun _ _ ↦ by rw [chunkC1_def]; rfl)

@[simp]
lemma berVecPMF_map_chunkC2 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berVecPMF (blockLen n D) hp0 hp1).map (chunkC2 (n := n) (D := D)) =
      berVecPMF n hp0 hp1 :=
  berVecPMF_map_of_sum_eq hp0 hp1 chunkC2
    (sum_berVecWeight_emb p chunkC2
      (offsetEmb n (blockLen n D) (2 * D + n) (by rw [blockLen_def]; omega))
      fun _ _ ↦ by rw [chunkC2_def]; rfl)

lemma noiseAndCoinsPMF_map_chunkC1 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map (fun x ↦ chunkC1 (n := n) (D := D) x.1) =
      berVecPMF n hp0 hp1 := by
  rw [show (fun x : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) ↦
    chunkC1 (n := n) (D := D) x.1) = chunkC1 ∘ Prod.fst from rfl,
    ← PMF.map_comp, noiseAndCoinsPMF_map_fst, berVecPMF_map_chunkC1]

lemma noiseAndCoinsPMF_map_chunkC2 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map (fun x ↦ chunkC2 (n := n) (D := D) x.1) =
      berVecPMF n hp0 hp1 := by
  rw [show (fun x : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) ↦
    chunkC2 (n := n) (D := D) x.1) = chunkC2 ∘ Prod.fst from rfl,
    ← PMF.map_comp, noiseAndCoinsPMF_map_fst, berVecPMF_map_chunkC2]

lemma noiseAndCoinsPMF_toMeasure_real_chunkC1 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin n → ZMod 2) → Prop) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).toMeasure.real {x | P (chunkC1 x.1)} =
      (berVecPMF n hp0 hp1).toMeasure.real {c | P c} :=
  pmf_toMeasure_real_preimage _ _ _ (noiseAndCoinsPMF_map_chunkC1 n D hp0 hp1) P

lemma noiseAndCoinsPMF_toMeasure_real_chunkC2 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin n → ZMod 2) → Prop) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).toMeasure.real {x | P (chunkC2 x.1)} =
      (berVecPMF n hp0 hp1).toMeasure.real {c | P c} :=
  pmf_toMeasure_real_preimage _ _ _ (noiseAndCoinsPMF_map_chunkC2 n D hp0 hp1) P

private lemma sum_fin3_bool_eq_four (i : Fin 3) (b : Bool) :
    (∑ coins : Fin 3 → Bool, if b = coins i then (1 / 8 : ℝ) else 0) = 1 / 2 := by
  have hcard : (Finset.univ.filter fun coins : Fin 3 → Bool ↦ b = coins i).card = 4 := by
    fin_cases i <;> cases b <;> decide
  simp [Finset.sum_ite, hcard]; norm_num

private lemma noiseAndCoinsPMF_map_chunkS_aux {n D : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (chunkS : (Fin (blockLen n D) → ZMod 2) → Fin D → ZMod 2)
    (ι : Fin D ↪ Fin (blockLen n D)) (hf : ∀ η j, chunkS η j = η (ι j)) (i : Fin 3) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map (fun x ↦ (chunkS x.1, x.2 i)) =
      berVecAndCoinPMF D hp0 hp1 := by
  classical
  ext q
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [noiseAndCoinsPMF_apply, berVecAndCoinPMF_apply]
  have hsum :
      ∑ x : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool),
        (if q = (chunkS x.1, x.2 i) then ENNReal.ofReal (berVecWeight (blockLen n D) p x.1 / 8)
        else 0) =
        ENNReal.ofReal (∑ x : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool),
          if q = (chunkS x.1, x.2 i) then berVecWeight (blockLen n D) p x.1 / 8 else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    · intro x _
      split_ifs
      · exact div_nonneg (berVecWeight_nonneg hp0 hp1 x.1) (by norm_num)
      · exact le_rfl
  rw [hsum]; congr 1; rw [Fintype.sum_prod_type]
  have hrew : ∀ (η : Fin (blockLen n D) → ZMod 2) (coins : Fin 3 → Bool),
      (if q = (chunkS η, coins i) then berVecWeight (blockLen n D) p η / 8 else 0) =
        (if q.1 = chunkS η then berVecWeight (blockLen n D) p η else 0) *
          (if q.2 = coins i then (1 / 8 : ℝ) else 0) := fun η coins ↦ by
    by_cases h1 : q.1 = chunkS η <;> by_cases h2 : q.2 = coins i
    · have heq : q = (chunkS η, coins i) := Prod.ext h1 h2; simp [heq]; ring
    · simp [show q ≠ (chunkS η, coins i) from fun h ↦ h2 (congrArg Prod.snd h), h2]
    · simp [show q ≠ (chunkS η, coins i) from fun h ↦ h1 (congrArg Prod.fst h), h1]
    · simp [show q ≠ (chunkS η, coins i) from fun h ↦ h1 (congrArg Prod.fst h), h1]
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_berVecWeight_emb p chunkS ι hf q.1,
    sum_fin3_bool_eq_four i q.2]; ring

lemma noiseAndCoinsPMF_map_chunkS1_coin0 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map
        (fun x ↦ (chunkS1 (n := n) (D := D) x.1, x.2 0)) =
      berVecAndCoinPMF D hp0 hp1 :=
  noiseAndCoinsPMF_map_chunkS_aux hp0 hp1 chunkS1
    (offsetEmb D (blockLen n D) 0 (by rw [blockLen_def]; omega))
    (fun η j ↦ by rw [chunkS1_def]; simp [offsetEmb]) 0

lemma noiseAndCoinsPMF_map_chunkS2_coin1 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map
        (fun x ↦ (chunkS2 (n := n) (D := D) x.1, x.2 1)) =
      berVecAndCoinPMF D hp0 hp1 :=
  noiseAndCoinsPMF_map_chunkS_aux hp0 hp1 chunkS2
    (offsetEmb D (blockLen n D) (D + n) (by rw [blockLen_def]; omega))
    (fun _ _ ↦ by rw [chunkS2_def]; rfl) 1

lemma noiseAndCoinsPMF_map_chunkS3_coin2 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).map
        (fun x ↦ (chunkS3 (n := n) (D := D) x.1, x.2 2)) =
      berVecAndCoinPMF D hp0 hp1 :=
  noiseAndCoinsPMF_map_chunkS_aux hp0 hp1 chunkS3
    (offsetEmb D (blockLen n D) (2 * D + 2 * n) (by rw [blockLen_def]; omega))
    (fun _ _ ↦ by rw [chunkS3_def]; rfl) 2

lemma noiseAndCoinsPMF_toMeasure_real_chunkS1_coin0 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ((Fin D → ZMod 2) × Bool) → Prop) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).toMeasure.real {x | P (chunkS1 x.1, x.2 0)} =
      (berVecAndCoinPMF D hp0 hp1).toMeasure.real {q | P q} :=
  pmf_toMeasure_real_preimage _ _ _ (noiseAndCoinsPMF_map_chunkS1_coin0 n D hp0 hp1) P

lemma noiseAndCoinsPMF_toMeasure_real_chunkS2_coin1 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ((Fin D → ZMod 2) × Bool) → Prop) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).toMeasure.real {x | P (chunkS2 x.1, x.2 1)} =
      (berVecAndCoinPMF D hp0 hp1).toMeasure.real {q | P q} :=
  pmf_toMeasure_real_preimage _ _ _ (noiseAndCoinsPMF_map_chunkS2_coin1 n D hp0 hp1) P

lemma noiseAndCoinsPMF_toMeasure_real_chunkS3_coin2 (n D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ((Fin D → ZMod 2) × Bool) → Prop) :
    (noiseAndCoinsPMF (blockLen n D) hp0 hp1).toMeasure.real {x | P (chunkS3 x.1, x.2 2)} =
      (berVecAndCoinPMF D hp0 hp1).toMeasure.real {q | P q} :=
  pmf_toMeasure_real_preimage _ _ _ (noiseAndCoinsPMF_map_chunkS3_coin2 n D hp0 hp1) P

private lemma sum_berVecWeight_card_filter_eq (n : ℕ) (p : ℝ) (S : Finset (Fin n)) (r : ℕ) :
    (∑ η : Fin n → ZMod 2,
      if (S.filter fun i ↦ η i = 1).card = r then berVecWeight n p η else 0) =
      (S.card.choose r : ℝ) * p ^ r * (1 - p) ^ (S.card - r) := by
  classical
  let g : (S → ZMod 2) → ℝ :=
    fun η₁ ↦ if (Finset.univ.filter fun i : S ↦ η₁ i = 1).card = r then 1 else 0
  have hlhs :
      (∑ η : Fin n → ZMod 2,
        if (S.filter fun i ↦ η i = 1).card = r then berVecWeight n p η else 0) =
        ∑ η : Fin n → ZMod 2, g (fun i ↦ η i.1) * berVecWeight n p η := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hcard : (S.filter fun i ↦ η i = 1).card =
        (Finset.univ.filter fun i : S ↦ η i.1 = 1).card :=
      Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    rw [hcard]; dsimp only [g]; split_ifs <;> ring
  rw [hlhs, sum_berVecWeight_split]
  have hterm :
      ∑ η₁ : S → ZMod 2, g η₁ * ∏ i : S, (if η₁ i = 0 then 1 - p else p) =
        ∑ η₁ : S → ZMod 2, if (Finset.univ.filter fun i : S ↦ η₁ i = 1).card = r then
          p ^ r * (1 - p) ^ (S.card - r) else 0 := by
    refine Finset.sum_congr rfl fun η₁ _ ↦ ?_; dsimp only [g]; split_ifs with hr
    · rw [one_mul, ← prod_ite_zmod2_eq, hammingNorm_eq_card_filter_eq_one, hr, Fintype.card_coe]
    · exact zero_mul _
  rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hbij :
      (Finset.univ.filter fun η₁ : S → ZMod 2 ↦
        (Finset.univ.filter fun i : S ↦ η₁ i = 1).card = r).card = S.card.choose r := by
    rw [← Fintype.card_coe S, ← Finset.card_univ (α := S),
      ← Finset.card_powersetCard r (Finset.univ : Finset S)]
    refine Finset.card_bij (fun η₁ _ ↦ Finset.univ.filter fun i : S ↦ η₁ i = 1)
      (fun _ h ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp h).2⟩)
      ?_ ?_
    · intro η₁ _ η₂ _ heq; ext i
      have hi : η₁ i = 1 ↔ η₂ i = 1 := by simpa [Finset.ext_iff] using Finset.ext_iff.mp heq i
      rcases zmod2_eq_zero_or_one' (η₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one' (η₂ i) with h2 | h2 <;> simp [h1, h2] at hi ⊢
    · intro T hT
      have heqT :
          (Finset.univ.filter fun i : S ↦ (if i ∈ T then (1 : ZMod 2) else 0) = 1) = T := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi <;> simp [hi, zero_ne_one]
      refine ⟨fun i ↦ if i ∈ T then 1 else 0, ?_, heqT⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heqT,
        (Finset.mem_powersetCard.mp hT).2]
  rw [hbij, mul_assoc]

lemma berVecPMF_toMeasure_map_card_filter (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (berVecPMF n hp0 hp1).toMeasure.map (fun η ↦ (S.filter fun i ↦ η i = 1).card) =
      ProbabilityTheory.binomial S.card ⟨p, hp0, hp1⟩ := by
  classical
  refine MeasureTheory.Measure.ext_of_singleton fun r ↦ ?_
  rw [MeasureTheory.Measure.map_apply .of_discrete (MeasurableSet.singleton r),
    ProbabilityTheory.binomial_singleton, PMF.toMeasure_apply_fintype]
  have hsum :
      ∑ η : Fin n → ZMod 2,
        ((fun η ↦ (S.filter fun i ↦ η i = 1).card) ⁻¹' {r}).indicator
          (berVecPMF n hp0 hp1) η =
        ENNReal.ofReal
          (∑ η : Fin n → ZMod 2,
            if (S.filter fun i ↦ η i = 1).card = r then berVecWeight n p η else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun η _ ↦ by
        by_cases hr : (S.filter fun i ↦ η i = 1).card = r <;> simp [hr]
    · intro η _; split_ifs; exacts [berVecWeight_nonneg hp0 hp1 η, le_rfl]
  rw [hsum, sum_berVecWeight_card_filter_eq]

lemma berVecPMF_toMeasure_real_card_filter (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) {m : ℕ} (hm : S.card = m) (P : ℕ → Prop) :
    (berVecPMF n hp0 hp1).toMeasure.real {η | P ((S.filter fun i ↦ η i = 1).card)} =
      (ProbabilityTheory.binomial m ⟨p, hp0, hp1⟩).real {k : ℕ | P k} := by
  have hmeas : Measurable (fun η : Fin n → ZMod 2 ↦ (S.filter fun i ↦ η i = 1).card) :=
    .of_discrete
  change (berVecPMF n hp0 hp1).toMeasure.real
    ((fun η ↦ (S.filter fun i ↦ η i = 1).card) ⁻¹' {k : ℕ | P k}) = _
  rw [← MeasureTheory.map_measureReal_apply hmeas .of_discrete,
    berVecPMF_toMeasure_map_card_filter n hp0 hp1 S, hm]

lemma berVecPMF_toMeasure_real_hammingNorm (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ℕ → Prop) :
    (berVecPMF n hp0 hp1).toMeasure.real {η | P (hammingNorm η)} =
      (ProbabilityTheory.binomial n ⟨p, hp0, hp1⟩).real {k : ℕ | P k} := by
  have hset : {η : Fin n → ZMod 2 | P (hammingNorm η)} =
      {η : Fin n → ZMod 2 |
        P (((Finset.univ : Finset (Fin n)).filter fun i ↦ η i = 1).card)} := by
    ext η; simp [hammingNorm_eq_card_filter_eq_one]
  rw [hset]; exact berVecPMF_toMeasure_real_card_filter n hp0 hp1 Finset.univ (Finset.card_fin n) P

lemma berVecPMF_toMeasure_real_card_filter_eq_berVecPMF (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (S : Finset (Fin n)) {m : ℕ} (hm : S.card = m) (P : ℕ → Prop) :
    (berVecPMF n hp0 hp1).toMeasure.real {η | P ((S.filter fun i ↦ η i = 1).card)} =
      (berVecPMF m hp0 hp1).toMeasure.real {η | P (hammingNorm η)} := by
  rw [berVecPMF_toMeasure_real_card_filter n hp0 hp1 S hm P,
    berVecPMF_toMeasure_real_hammingNorm m hp0 hp1 P]

/-! ### Base-Code Failure Probability and `lem:pfail`, `lem:dist-2dc`, `lem:noise-chernoff` -/

/-- Worst-case base-code failure probability `P_fail(C)` over all binary messages. -/
noncomputable def codeFailProb {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v : Fin k → ZMod 2 ↦
    (berVecPMF n hp0 hp1).toMeasure.real {η | decC (encC A v + η) ≠ v}

lemma codeFailProb_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    codeFailProb A decC hp0 hp1 =
      Finset.univ.sup' Finset.univ_nonempty fun v : Fin k → ZMod 2 ↦
        (berVecPMF n hp0 hp1).toMeasure.real {η | decC (encC A v + η) ≠ v} := (rfl)

lemma le_codeFailProb {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin k → ZMod 2) :
    (berVecPMF n hp0 hp1).toMeasure.real {η | decC (encC A v + η) ≠ v} ≤
      codeFailProb A decC hp0 hp1 :=
  Finset.le_sup' (f := fun v : Fin k → ZMod 2 ↦
    (berVecPMF n hp0 hp1).toMeasure.real {η | decC (encC A v + η) ≠ v}) (Finset.mem_univ v)

lemma codeFailProb_nonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ codeFailProb A decC hp0 hp1 :=
  le_trans MeasureTheory.measureReal_nonneg (le_codeFailProb A decC hp0 hp1 0)

lemma codeFailProb_le_one {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    codeFailProb A decC hp0 hp1 ≤ 1 := by
  rw [codeFailProb_def, Finset.sup'_le_iff]
  intro v _
  calc (berVecPMF n hp0 hp1).toMeasure.real {η | decC (encC A v + η) ≠ v}
      ≤ (berVecPMF n hp0 hp1).toMeasure.real Set.univ :=
        MeasureTheory.measureReal_mono (Set.subset_univ _)
    _ = 1 := by rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]

private lemma zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext q
  rcases zmod2_eq_zero_or_one' (x q) with h | h
  · simp [h]
  · simp only [Pi.add_apply, Pi.zero_apply, h]; decide

private lemma hammingNorm_split_supp {n : ℕ} (c₀ η : Fin n → ZMod 2) :
    let H := Finset.univ.filter fun q : Fin n ↦ c₀ q ≠ 0
    hammingNorm η =
        ((Finset.univ \ H).filter fun q ↦ η q = 1).card + (H.filter fun q ↦ η q = 1).card ∧
      hammingNorm (η + c₀) = ((Finset.univ \ H).filter fun q ↦ η q = 1).card +
        (H.card - (H.filter fun q ↦ η q = 1).card) ∧
      (H.filter fun q ↦ (η + c₀) q = 1).card = H.card - (H.filter fun q ↦ η q = 1).card := by
  intro H
  have hH_add : (H.filter fun q ↦ (η + c₀) q = 1).card =
      H.card - (H.filter fun q ↦ η q = 1).card := by
    have heq : H.filter (fun q ↦ (η + c₀) q = 1) = H.filter (fun q ↦ ¬ (η q = 1)) := by
      ext q; simp only [Finset.mem_filter, Pi.add_apply, H]
      constructor
      · rintro ⟨⟨_, hc⟩, hηc⟩; refine ⟨⟨Finset.mem_univ q, hc⟩, fun h1 ↦ ?_⟩
        rw [(zmod2_ne_zero_iff_eq_one (c₀ q)).mp hc, h1] at hηc; exact absurd hηc (by decide)
      · rintro ⟨⟨_, hc⟩, hne1⟩; refine ⟨⟨Finset.mem_univ q, hc⟩, ?_⟩
        rcases zmod2_eq_zero_or_one' (η q) with h0 | h1
        · simp [h0, (zmod2_ne_zero_iff_eq_one (c₀ q)).mp hc]
        · exact absurd h1 hne1
    rw [heq]; have := Finset.card_filter_add_card_filter_not (s := H) (p := fun q ↦ η q = 1); omega
  have hdecomp : ∀ v : Fin n → ZMod 2, hammingNorm v =
      ((Finset.univ \ H).filter fun q ↦ v q = 1).card + (H.filter fun q ↦ v q = 1).card := by
    intro v; rw [hammingNorm_eq_card_filter_eq_one]
    have hdisj : Disjoint ((Finset.univ \ H).filter fun q ↦ v q = 1)
        (H.filter fun q ↦ v q = 1) := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hcompl : (Finset.univ \ H).filter (fun q ↦ (η + c₀) q = 1) =
      (Finset.univ \ H).filter (fun q ↦ η q = 1) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Pi.add_apply, H, not_not]
    constructor <;> rintro ⟨hc0, hη⟩ <;> exact ⟨hc0, by simpa [hc0] using hη⟩
  refine ⟨hdecomp η, ?_, hH_add⟩; rw [hdecomp (η + c₀), hcompl, hH_add]

private lemma berVecWeight_le_add_of_le_hammingNorm {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) {η₁ η₂ : Fin n → ZMod 2} (hle : hammingNorm η₂ ≤ hammingNorm η₁) :
    berVecWeight n p η₁ ≤ berVecWeight n p η₂ := by
  have h1 : hammingNorm η₁ ≤ n := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := η₁))
  have hs1 : hammingNorm η₁ = hammingNorm η₂ + (hammingNorm η₁ - hammingNorm η₂) := by omega
  have hs2 : n - hammingNorm η₂ = (n - hammingNorm η₁) + (hammingNorm η₁ - hammingNorm η₂) := by
    omega
  rw [berVecWeight_def, berVecWeight_def]
  have hl : p ^ hammingNorm η₁ * (1 - p) ^ (n - hammingNorm η₁) =
      (p ^ hammingNorm η₂ * (1 - p) ^ (n - hammingNorm η₁)) *
        p ^ (hammingNorm η₁ - hammingNorm η₂) := by
    conv_lhs => lhs; rw [hs1, pow_add]
    ring
  have hr : p ^ hammingNorm η₂ * (1 - p) ^ (n - hammingNorm η₂) =
      (p ^ hammingNorm η₂ * (1 - p) ^ (n - hammingNorm η₁)) *
        (1 - p) ^ (hammingNorm η₁ - hammingNorm η₂) := by
    conv_lhs => rhs; rw [hs2, pow_add]
    ring
  rw [hl, hr]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 (by linarith) _)
    (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))

/-- Failure probability lower bound for any deterministic base decoder `decC` via codeword-pair
involution on a minimum-weight nonzero codeword. -/
theorem lem_pfail {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let D := codeMinDist C
    (berVecPMF D hp0.le (by linarith)).toMeasure.real {η | D < 2 * hammingNorm η} +
      (1 / 2 : ℝ) * (berVecPMF D hp0.le (by linarith)).toMeasure.real {η | 2 * hammingNorm η = D} ≤
      codeFailProb A decC hp0.le (by linarith) := by
  classical
  intro D; have hp1' : p ≤ 1 := by linarith
  have hC_ne : C.toAddSubgroup ≠ ⊥ := by
    have hrow : A.row ⟨0, hk⟩ ∈ C.toAddSubgroup := by
      change A.row ⟨0, hk⟩ ∈ C
      rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hG]
      exact Matrix.row_mem_generatedBy A ⟨0, hk⟩
    intro hbot; rw [hbot, AddSubgroup.mem_bot] at hrow; exact hli.ne_zero ⟨0, hk⟩ hrow
  obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_ne
  have hD_eq : hammingNorm c₀ = D := by dsimp [D]; rw [codeMinDist_def]; exact hc₀_norm
  obtain ⟨i₀, hi₀, -⟩ := grayCodeword_bij hG hli c₀ hc₀_mem
  set v₀ : Fin k → ZMod 2 := brc k i₀
  have henc_v₀ : encC A v₀ = c₀ := by dsimp [v₀]; rw [encC_brc]; exact hi₀
  have henc_zero : encC A 0 = 0 := by rw [encC_def, Matrix.zero_vecMul]
  have hv₀_ne : v₀ ≠ 0 := fun hv ↦ by rw [hv, henc_zero] at henc_v₀; exact hc₀_ne henc_v₀.symm
  set H : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ c₀ q ≠ 0
  have hH_card : H.card = D := by
    rw [← hD_eq, TauCeti.hammingNorm_eq_card_toFinset_support]; congr 1; ext q; simp [H]
  have h0_le : (berVecPMF n hp0.le hp1').toMeasure.real {η | decC η ≠ 0} ≤
      codeFailProb A decC hp0.le hp1' := by
    simpa [henc_zero] using le_codeFailProb A decC hp0.le hp1' 0
  have hv0_le : (berVecPMF n hp0.le hp1').toMeasure.real {η | decC (c₀ + η) ≠ v₀} ≤
      codeFailProb A decC hp0.le hp1' := by
    simpa [henc_v₀] using le_codeFailProb A decC hp0.le hp1' v₀
  rw [berVecPMF_toMeasure_real] at h0_le hv0_le; simp only [Set.mem_ofPred_eq] at h0_le hv0_le
  have hv0_le' : (∑ η : Fin n → ZMod 2, if decC η ≠ v₀ then berVecWeight n p (η + c₀) else 0) ≤
      codeFailProb A decC hp0.le hp1' := by
    rw [← Equiv.sum_comp (Equiv.addRight c₀)] at hv0_le
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun η _ ↦ ?_)) hv0_le
    have hcc : c₀ + (η + c₀) = η := by rw [add_comm c₀, add_assoc, zmod2_vec_add_self, add_zero]
    simp [hcc]
  let wmin : (Fin n → ZMod 2) → ℝ := fun η ↦ min (berVecWeight n p η) (berVecWeight n p (η + c₀))
  have hwmin_le : ∑ η : Fin n → ZMod 2, wmin η ≤ 2 * codeFailProb A decC hp0.le hp1' := by
    have hpoint : ∀ η : Fin n → ZMod 2, wmin η ≤
        (if decC η ≠ 0 then berVecWeight n p η else 0) +
          (if decC η ≠ v₀ then berVecWeight n p (η + c₀) else 0) := fun η ↦ by
      have h0_nn := berVecWeight_nonneg hp0.le hp1' η
      have h1_nn := berVecWeight_nonneg hp0.le hp1' (η + c₀)
      dsimp [wmin]; split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hv₀_ne.symm
      · rw [zero_add]; exact min_le_right _ _
      · rw [add_zero]; exact min_le_left _ _
      · linarith [min_le_left (berVecWeight n p η) (berVecWeight n p (η + c₀))]
    refine le_trans (Finset.sum_le_sum fun η _ ↦ hpoint η) ?_; rw [Finset.sum_add_distrib]; linarith
  let kH : (Fin n → ZMod 2) → ℕ := fun η ↦ (H.filter fun q ↦ η q = 1).card
  have htri : ∀ η : Fin n → ZMod 2, wmin η =
      (if D < 2 * kH η then wmin η else 0) + (if 2 * kH η < D then wmin η else 0) +
        (if 2 * kH η = D then wmin η else 0) := fun η ↦ by
    rcases lt_trichotomy (2 * kH η) D with hlt | heq | hgt
    · simp [hlt, show ¬ (D < 2 * kH η) by omega, show ¬ (2 * kH η = D) by omega]
    · simp [heq]
    · simp [hgt, show ¬ (2 * kH η < D) by omega, show ¬ (2 * kH η = D) by omega]
  have hgt_sum : (∑ η : Fin n → ZMod 2, if D < 2 * kH η then wmin η else 0) =
      ∑ η : Fin n → ZMod 2, if D < 2 * kH η then berVecWeight n p η else 0 := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_; split_ifs with hgt
    · obtain ⟨h1, h2, _⟩ := hammingNorm_split_supp c₀ η
      have hH_eq : H = Finset.univ.filter fun q : Fin n ↦ c₀ q ≠ 0 := rfl
      have hle : hammingNorm (η + c₀) ≤ hammingNorm η := by
        rw [h1, h2, ← hH_eq, hH_card]; change _ + (D - kH η) ≤ _ + kH η; omega
      exact min_eq_left (berVecWeight_le_add_of_le_hammingNorm hp0.le hp1.le hle)
    · rfl
  have heq_sum : (∑ η : Fin n → ZMod 2, if 2 * kH η = D then wmin η else 0) =
      ∑ η : Fin n → ZMod 2, if 2 * kH η = D then berVecWeight n p η else 0 := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_; split_ifs with heq
    · obtain ⟨h1, h2, _⟩ := hammingNorm_split_supp c₀ η
      have hH_eq : H = Finset.univ.filter fun q : Fin n ↦ c₀ q ≠ 0 := rfl
      have hle_k : kH η ≤ D := by rw [← hH_card]; exact Finset.card_filter_le _ _
      have hnorm_eq : hammingNorm (η + c₀) = hammingNorm η := by
        rw [h1, h2, ← hH_eq, hH_card]; change _ + (D - kH η) = _ + kH η; omega
      simp [wmin, hnorm_eq, berVecWeight_def]
    · rfl
  have hlt_sum : (∑ η : Fin n → ZMod 2, if 2 * kH η < D then wmin η else 0) =
      ∑ η : Fin n → ZMod 2, if D < 2 * kH η then berVecWeight n p η else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight c₀), ← hgt_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hk_add : kH (η + c₀) = D - kH η := by
      obtain ⟨_, _, hadd⟩ := hammingNorm_split_supp c₀ η
      dsimp [kH, H] at hadd ⊢; rw [← hH_card]; exact hadd
    have hk_le : kH η ≤ D := by rw [← hH_card]; exact Finset.card_filter_le _ _
    have hw_symm : wmin (η + c₀) = wmin η := by
      dsimp [wmin]; rw [add_assoc, zmod2_vec_add_self, add_zero, min_comm]
    simp only [Equiv.coe_addRight, show 2 * kH (η + c₀) < D ↔ D < 2 * kH η by omega, hw_symm]
  have hsum_wmin : ∑ η : Fin n → ZMod 2, wmin η =
      2 * (∑ η : Fin n → ZMod 2, if D < 2 * kH η then berVecWeight n p η else 0) +
        (∑ η : Fin n → ZMod 2, if 2 * kH η = D then berVecWeight n p η else 0) := by
    calc ∑ η : Fin n → ZMod 2, wmin η
        = ∑ η : Fin n → ZMod 2, ((if D < 2 * kH η then wmin η else 0) +
            (if 2 * kH η < D then wmin η else 0) + (if 2 * kH η = D then wmin η else 0)) :=
          Finset.sum_congr rfl fun η _ ↦ htri η
      _ = 2 * (∑ η : Fin n → ZMod 2, if D < 2 * kH η then berVecWeight n p η else 0) +
            (∑ η : Fin n → ZMod 2, if 2 * kH η = D then berVecWeight n p η else 0) := by
          simp only [Finset.sum_add_distrib]; rw [hgt_sum, hlt_sum, heq_sum]; ring
  have hprob_gt : (∑ η : Fin n → ZMod 2, if D < 2 * kH η then berVecWeight n p η else 0) =
      (berVecPMF D hp0.le hp1').toMeasure.real {η | D < 2 * hammingNorm η} := by
    rw [← berVecPMF_toMeasure_real_card_filter_eq_berVecPMF n hp0.le hp1' H hH_card
      (fun m ↦ D < 2 * m), berVecPMF_toMeasure_real]; simp only [Set.mem_ofPred_eq]; rfl
  have hprob_eq : (∑ η : Fin n → ZMod 2, if 2 * kH η = D then berVecWeight n p η else 0) =
      (berVecPMF D hp0.le hp1').toMeasure.real {η | 2 * hammingNorm η = D} := by
    rw [← berVecPMF_toMeasure_real_card_filter_eq_berVecPMF n hp0.le hp1' H hH_card
      (fun m ↦ 2 * m = D), berVecPMF_toMeasure_real]; simp only [Set.mem_ofPred_eq]; rfl
  rw [hsum_wmin, hprob_gt, hprob_eq] at hwmin_le; linarith

private lemma majBit_cases {D : ℕ} (coin : Bool) (y : Fin D → ZMod 2) :
    (D < 2 * hammingNorm y → majBit coin y = 1) ∧
    (2 * hammingNorm y < D → majBit coin y = 0) ∧
    (2 * hammingNorm y = D → majBit coin y = boolEquivZMod2 coin) := by
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rw [majBit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
  · rw [majBit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  · rw [majBit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Majority-vote failure probability for the length-`D(C)` repetition code (for either bit `b`
and randomized tie-breaking coin) is bounded by `codeFailProb A decC`. -/
theorem lem_dist_2dc {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (b : ZMod 2) :
    (berVecAndCoinPMF (codeMinDist C) hp0.le (by linarith)).toMeasure.real
        {q | majBit q.2 (Function.const _ b + q.1) ≠ b} ≤
      codeFailProb A decC hp0.le (by linarith) := by
  classical
  set D := codeMinDist C; have hp1' : p ≤ 1 := by linarith
  have hpfail := lem_pfail hk hG hli decC hp0 hp1
  rw [berVecAndCoinPMF_toMeasure_real, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Set.mem_ofPred_eq]
  have hpoint : ∀ η : Fin D → ZMod 2,
      ((if majBit true (Function.const (Fin D) b + η) ≠ b then berVecWeight D p η / 2 else 0) +
        (if majBit false (Function.const (Fin D) b + η) ≠ b then
          berVecWeight D p η / 2 else 0)) =
        (if D < 2 * hammingNorm η then berVecWeight D p η else 0) +
          (1 / 2 : ℝ) * (if 2 * hammingNorm η = D then berVecWeight D p η else 0) := fun η ↦ by
    have hle : hammingNorm η ≤ D := by
      simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := η))
    rcases zmod2_eq_zero_or_one' b with rfl | rfl
    · have hzero : Function.const (Fin D) (0 : ZMod 2) + η = η := zero_add η
      rw [hzero]; rcases lt_trichotomy (2 * hammingNorm η) D with hlt | heq | hgt
      · rw [(majBit_cases true η).2.1 hlt, (majBit_cases false η).2.1 hlt]
        simp [show ¬ (D < 2 * hammingNorm η) by omega, show ¬ (2 * hammingNorm η = D) by omega]
      · rw [(majBit_cases true η).2.2 heq, (majBit_cases false η).2.2 heq,
          boolEquivZMod2_true, boolEquivZMod2_false]
        simp only [heq, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, not_true_eq_false,
          lt_irrefl, add_zero]; ring
      · rw [(majBit_cases true η).1 hgt, (majBit_cases false η).1 hgt]
        simp [hgt, show ¬ (2 * hammingNorm η = D) by omega]
    · set y := Function.const (Fin D) (1 : ZMod 2) + η
      have hnorm_one : hammingNorm y = D - hammingNorm η := hammingNorm_add_const_one η
      rcases lt_trichotomy (2 * hammingNorm η) D with hlt | heq | hgt
      · have hgt' : D < 2 * hammingNorm y := by omega
        rw [(majBit_cases true y).1 hgt', (majBit_cases false y).1 hgt']
        simp [show ¬ (D < 2 * hammingNorm η) by omega, show ¬ (2 * hammingNorm η = D) by omega]
      · have heq' : 2 * hammingNorm y = D := by omega
        rw [(majBit_cases true y).2.2 heq', (majBit_cases false y).2.2 heq',
          boolEquivZMod2_true, boolEquivZMod2_false]
        simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one, not_false_eq_true,
          lt_irrefl, zero_add]; ring
      · have hlt' : 2 * hammingNorm y < D := by omega
        rw [(majBit_cases true y).2.1 hlt', (majBit_cases false y).2.1 hlt']
        simp [hgt, show ¬ (2 * hammingNorm η = D) by omega]
  have hsum_eq :
      ∑ η : Fin D → ZMod 2,
        ((if majBit true (Function.const (Fin D) b + η) ≠ b then berVecWeight D p η / 2 else 0) +
          (if majBit false (Function.const (Fin D) b + η) ≠ b then
            berVecWeight D p η / 2 else 0)) =
        (berVecPMF D hp0.le hp1').toMeasure.real {η | D < 2 * hammingNorm η} +
          (1 / 2 : ℝ) * (berVecPMF D hp0.le hp1').toMeasure.real {η | 2 * hammingNorm η = D} := by
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, berVecPMF_toMeasure_real]
    simp only [Set.mem_ofPred_eq]
  rw [hsum_eq]; exact hpfail

private lemma zmod2_self_ne_add_iff (a b : ZMod 2) : a ≠ a + b ↔ b = 1 := by
  revert a b; decide

private lemma hammingDist_le_add_iff_card_filter {d : ℕ} (x₁ x₂ η : Fin d → ZMod 2) :
    let S := Finset.univ.filter fun i : Fin d ↦ x₁ i ≠ x₂ i
    hammingDist x₂ (x₁ + η) ≤ hammingDist x₁ (x₁ + η) ↔
      S.card ≤ 2 * (S.filter fun i ↦ η i = 1).card := by
  classical
  intro S
  have hd : ∀ u v : Fin d → ZMod 2, hammingDist u v =
      ((Finset.univ \ S).filter fun i ↦ u i ≠ v i).card +
        (S.filter fun i ↦ u i ≠ v i).card := fun u v ↦ by
    rw [TauCeti.hammingDist_eq_ncard_setOf_ne]
    have hdisj : Disjoint ((Finset.univ \ S).filter fun i ↦ u i ≠ v i)
        (S.filter fun i ↦ u i ≠ v i) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi1).1).2 (Finset.mem_filter.mp hi2).1
    have hset : {i : Fin d | u i ≠ v i} =
        ↑(((Finset.univ \ S).filter fun i ↦ u i ≠ v i) ∪ (S.filter fun i ↦ u i ≠ v i)) := by
      ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
  have hcompl : (Finset.univ \ S).filter (fun i ↦ x₂ i ≠ x₁ i + η i) =
      (Finset.univ \ S).filter (fun i ↦ x₁ i ≠ x₁ i + η i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S, not_not]
    constructor <;> rintro ⟨heq, hne⟩ <;> exact ⟨heq, by simpa [heq] using hne⟩
  have hS1 : S.filter (fun i ↦ x₁ i ≠ x₁ i + η i) = S.filter (fun i ↦ η i = 1) := by
    ext i; simp only [Finset.mem_filter, zmod2_self_ne_add_iff]
  have hS2 : S.filter (fun i ↦ x₂ i ≠ x₁ i + η i) = S.filter (fun i ↦ ¬ (η i = 1)) := by
    ext i; simp only [Finset.mem_filter, S]; constructor
    · rintro ⟨⟨_, hx⟩, h⟩; exact ⟨⟨Finset.mem_univ i, hx⟩, (zmod2_ne_add_iff _ _ _ hx).mp h⟩
    · rintro ⟨⟨_, hx⟩, h⟩; exact ⟨⟨Finset.mem_univ i, hx⟩, (zmod2_ne_add_iff _ _ _ hx).mpr h⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun i ↦ η i = 1)
  rw [hd x₂ (x₁ + η), hd x₁ (x₁ + η)]; simp only [Pi.add_apply]; rw [hcompl, hS1, hS2]; omega

/-- For any `x₁, x₂ : Fin d → ZMod 2` and `p ∈ (0, 1/2)`, the probability that `x₁ + η` is at
least as close to `x₂` as to `x₁` is at most `exp(-((1 - 2p)^2 / (4p + 2)) * Δ(x₁, x₂))`. -/
theorem lem_noise_chernoff {d : ℕ} (x₁ x₂ : Fin d → ZMod 2) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) :
    (berVecPMF d hp0.le (by linarith)).toMeasure.real
        {η | hammingDist x₂ (x₁ + η) ≤ hammingDist x₁ (x₁ + η)} ≤
      Real.exp (-((1 - 2 * p) ^ 2 / (4 * p + 2)) * (hammingDist x₁ x₂ : ℝ)) := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ x₁ i ≠ x₂ i
  have hS_card : S.card = hammingDist x₁ x₂ := by
    rw [TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  let m : ℕ := hammingDist x₁ x₂
  let p' : unitInterval := ⟨p, hp0.le, by linarith⟩
  let δ : ℝ := (1 - 2 * p) / (2 * p)
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (by linarith)
  have hp_ne : p ≠ 0 := hp0.ne'
  have hmul : (1 + δ) * ((p' : ℝ) * m) = (m : ℝ) / 2 := by dsimp [p', δ]; field_simp; ring
  have hset :
      {η : Fin d → ZMod 2 | hammingDist x₂ (x₁ + η) ≤ hammingDist x₁ (x₁ + η)} =
        {η : Fin d → ZMod 2 |
          (1 + δ) * ((p' : ℝ) * m) ≤ ((S.filter fun i ↦ η i = 1).card : ℝ)} := by
    ext η; simp only [Set.mem_ofPred_eq, hammingDist_le_add_iff_card_filter, hmul]; rw [hS_card]
    constructor
    · intro h; have h' : (m : ℝ) ≤ 2 * ((S.filter fun i ↦ η i = 1).card : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have h' : (m : ℝ) ≤ 2 * ((S.filter fun i ↦ η i = 1).card : ℝ) := by linarith
      exact_mod_cast h'
  rw [hset, berVecPMF_toMeasure_real_card_filter d hp0.le (by linarith) S hS_card
    (fun k : ℕ ↦ (1 + δ) * ((p' : ℝ) * m) ≤ (k : ℝ))]
  refine (ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp m p' hδ).trans
    (Real.exp_le_exp.mpr ?_)
  have hnum : (p' : ℝ) * m * δ ^ 2 = (1 - 2 * p) ^ 2 / (4 * p) * (m : ℝ) := by
    dsimp [p', δ]; field_simp; ring
  have hden : 2 + 2 * δ / 3 = (4 * p + 1) / (3 * p) := by dsimp [δ]; field_simp; ring
  have hid : -((p' : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3) =
      -(3 * (1 - 2 * p) ^ 2 / (4 * (4 * p + 1))) * (m : ℝ) := by
    rw [show -((p' : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3) =
      -((p' : ℝ) * m * δ ^ 2) / (2 + 2 * δ / 3) by ring, hnum, hden]
    have h41 : 4 * p + 1 ≠ 0 := by linarith
    field_simp
  have hrate : (1 - 2 * p) ^ 2 / (4 * p + 2) ≤ 3 * (1 - 2 * p) ^ 2 / (4 * (4 * p + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h12 : 0 ≤ (1 - 2 * p) ^ 2 := sq_nonneg _; nlinarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; rw [hid]; nlinarith

end Papers.arxiv_2401_15291
