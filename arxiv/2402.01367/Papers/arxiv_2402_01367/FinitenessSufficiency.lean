module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01367.FinitenessProperty

/-!
# Conjugate Norm Lower Bounds and Sufficiency of `(F)` for Pure Periodicity

This module formalizes Lemmas 11 and 12 (`\label{le:pomoc1}`, `\label{le:pomoc2}`) and Theorem C
(`\label{thm:sufficient}`) in Section 5 (`\label{sec:sufficient}`) of
`main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».exists_len_exists_ne_canonical_norm_ge`
* `Papers.«arxiv-2402.01367».exists_pos_forall_altNatSet_sdiff_exists_norm_ge`
* `Papers.«arxiv-2402.01367».hasPurePeriodicity_of_hasFinitenessProperty`
* `Papers.«arxiv-2402.01367».hasPurePeriodicity_altShift_of_hasFinitenessProperty`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Lemma 11 (`\label{le:pomoc1}`):
  `Papers.«arxiv-2402.01367».exists_len_exists_ne_canonical_norm_ge`.
- `main.tex` (`arXiv:2402.01367`), Lemma 12 (`\label{le:pomoc2}`):
  `Papers.«arxiv-2402.01367».exists_pos_forall_altNatSet_sdiff_exists_norm_ge`.
- `main.tex` (`arXiv:2402.01367`), Theorem C
  (`\label{thm:sufficient}`):
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_of_hasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_altShift_of_hasFinitenessProperty`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Matrix Numeration Polynomial
open scoped IntermediateField Topology

/-! ### Lemmas 11 and 12 (`\label{le:pomoc1}`, `\label{le:pomoc2}`) and Theorem C -/

private lemma finite_sum_altBlockDigit {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) {k : ℕ}
    (hz : ∀ t ≥ k * p, greedyDigit (altSeq B) y t = 0) :
    y = ∑ m ∈ Finset.range k,
      altBlockDigit B (greedyDigit (altSeq B) y) m / (altProd B) ^ (m + 1) := by
  have hrep := isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    ⟨hy.1, hy.2.le⟩
  have hhas := (isCantorRep_altSeq_iff_hasSum_altBlockDigit hB).mp hrep
  refine hhas.unique (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_)
  simp only [Finset.mem_range, not_lt] at hm
  have hblk0 : altBlockDigit B (greedyDigit (altSeq B) y) m = 0 := by
    rw [altBlockDigit_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hz _ ((Nat.mul_le_mul_right p hm).trans (Nat.le_add_right _ _)), Nat.cast_zero, zero_mul]
  rw [hblk0, zero_div]

/-- If `δ = altProd B` is a Pisot unit and every `B j ∈ ℚ⟮δ⟯`, then for every `c > 0` there exists
`k ≥ 1` such that every `y ∈ [0, 1)` whose greedy `B`-expansion vanishes past `k * p` and has
nonzero `(k - 1)`-th grouped block digit satisfies `c ≤ ‖ψ y‖` for some non-identical complex
embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ`. -/
theorem exists_len_exists_ne_canonical_norm_ge {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hPisot : (altProd B).IsPisotUnit)
    (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ y ∈ Set.Ico (0 : ℝ) 1,
      (∀ t ≥ k * p, greedyDigit (altSeq B) y t = 0) →
      altBlockDigit B (greedyDigit (altSeq B) y) (k - 1) ≠ 0 →
      ∃ hy : y ∈ ℚ⟮altProd B⟯, ∃ ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ,
        ψ ≠ canonicalComplexEmbedding (altProd B) ∧ c ≤ ‖ψ ⟨y, hy⟩‖ := by
  let δ := altProd B
  have hu : δ.IsAlgebraicUnit := hPisot.isAlgebraicUnit
  have hint : IsIntegral ℤ δ := hPisot.isIntegral
  have hsub := altAlphabet_subset_adjoin hmem
  obtain ⟨q, hq_pos, hq_int⟩ := exists_pos_nat_mul_mem_adjoin_int hint (finite_altAlphabet B) hsub
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hy_mem_and_int : ∀ {k : ℕ} {y : ℝ}, y ∈ Set.Ico (0 : ℝ) 1 →
      (∀ t ≥ k * p, greedyDigit (altSeq B) y t = 0) →
      y ∈ ℚ⟮δ⟯ ∧ (q : ℝ) * y ∈ Algebra.adjoin ℤ ({δ} : Set ℝ) := by
    intro k y hy hz
    have hsum := finite_sum_altBlockDigit hB hy hz
    have hd_mem : ∀ m : ℕ, altBlockDigit B (greedyDigit (altSeq B) y) m ∈ altAlphabet B :=
      fun m ↦ altBlockDigit_mem_altAlphabet (greedyDigit_lt_base hB.isCantorBase_altSeq hy) m
    refine ⟨hsum ▸ sum_mem fun m _ ↦ div_mem (hsub (hd_mem m))
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ δ) (m + 1)), ?_⟩
    rw [hsum, Finset.mul_sum]
    refine sum_mem fun m _ ↦ ?_
    have hterm : (q : ℝ) * (altBlockDigit B (greedyDigit (altSeq B) y) m / δ ^ (m + 1)) =
        ((q : ℝ) * altBlockDigit B (greedyDigit (altSeq B) y) m) * δ ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_assoc]
    rw [hterm]
    exact mul_mem (hq_int _ (hd_mem m)) (Real.mem_adjoin_int_zpow_of_isAlgebraicUnit hu _)
  by_contra! hcontra
  have hex : ∀ n : ℕ, ∃ y ∈ Set.Ico (0 : ℝ) 1,
      (∀ t ≥ (n + 1) * p, greedyDigit (altSeq B) y t = 0) ∧
      altBlockDigit B (greedyDigit (altSeq B) y) n ≠ 0 ∧
      ∀ hy : y ∈ ℚ⟮δ⟯, ∀ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ,
        ψ ≠ canonicalComplexEmbedding δ → ‖ψ ⟨y, hy⟩‖ < c := fun n ↦ by
    have h := hcontra (n + 1) (Nat.succ_pos n)
    rwa [Nat.add_sub_cancel] at h
  choose y hy_Ico hy_zero hy_ne hy_lt using hex
  let z : ℕ → ℝ := fun n ↦ (q : ℝ) * y n
  have hlt_false : ∀ {a b : ℕ}, a < b → y a = y b → False := fun {a b} hlt heq ↦
    hy_ne b (by
      rw [← heq, altBlockDigit_def]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hy_zero a _ ((Nat.mul_le_mul_right p hlt).trans (Nat.le_add_right _ _)),
          Nat.cast_zero, zero_mul])
  have hz_inj : Function.Injective z := fun n₁ n₂ heq ↦ by
    have hy_eq : y n₁ = y n₂ := mul_left_cancel₀ hq_real_pos.ne' heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact (hlt_false hlt hy_eq).elim
    · rfl
    · exact (hlt_false hgt hy_eq.symm).elim
  let H : ℝ := (q : ℝ) * (c + 1)
  refine Set.infinite_range_of_injective hz_inj
    ((finite_adjoin_int_of_norm_complexEmbedding_lt hint H).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨hyn_rat, hzn_int⟩ := hy_mem_and_int (hy_Ico n) (hy_zero n)
  refine ⟨hzn_int, fun ψ ↦ ?_⟩
  by_cases hψ : ψ = canonicalComplexEmbedding δ
  · rw [hψ, canonicalComplexEmbedding_apply, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hq_real_pos.le (hy_Ico n).1)]
    exact mul_lt_mul_of_pos_left (by linarith [hc, (hy_Ico n).2]) hq_real_pos
  · have hsub_eq : (⟨z n, adjoin_int_subset_adjoin_rat δ hzn_int⟩ : ℚ⟮δ⟯) =
        (q : ℚ⟮δ⟯) * ⟨y n, hyn_rat⟩ := Subtype.ext rfl
    rw [hsub_eq, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_lt_mul_of_pos_left (by linarith [hy_lt n hyn_rat ψ hψ]) hq_real_pos

private lemma finite_algHom_adjoin_complex {δ : ℝ} (hδ : IsAlgebraic ℚ δ) :
    Finite (ℚ⟮δ⟯ →ₐ[ℚ] ℂ) := by
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  refine Finite.of_injective
    (fun ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ (⟨ψ g, algHom_gen_mem_rootSet hδ ψ⟩ : (minpoly ℚ δ).rootSet ℂ))
    fun ψ₁ ψ₂ h ↦ IntermediateField.adjoin_algHom_ext ℚ fun x hx ↦ ?_
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact congrArg Subtype.val h

private lemma exists_noncanonical_finset_and_sup_lt_one {δ : ℝ} (hPisot : δ.IsPisotUnit) :
    ∃ E : Finset (ℚ⟮δ⟯ →ₐ[ℚ] ℂ), ∃ hE : E.Nonempty,
      (∀ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ, ψ ∈ E ↔ ψ ≠ canonicalComplexEmbedding δ) ∧
      0 ≤ E.sup' hE (fun ψ ↦ ‖ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩‖) ∧
      E.sup' hE (fun ψ ↦ ‖ψ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩‖) < 1 := by
  classical
  have : Finite (ℚ⟮δ⟯ →ₐ[ℚ] ℂ) :=
    finite_algHom_adjoin_complex hPisot.isIntegral.tower_top.isAlgebraic
  have : Fintype (ℚ⟮δ⟯ →ₐ[ℚ] ℂ) := Fintype.ofFinite _
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  let E : Finset (ℚ⟮δ⟯ →ₐ[ℚ] ℂ) := Finset.univ.filter fun ψ ↦ ψ ≠ canonicalComplexEmbedding δ
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne_canonicalComplexEmbedding_of_isAlgebraicUnit_of_one_lt
    hPisot.isAlgebraicUnit hPisot.one_lt
  have hψ₀_mem : ψ₀ ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ ψ₀, hψ₀⟩
  have hE_ne : E.Nonempty := ⟨ψ₀, hψ₀_mem⟩
  refine ⟨E, hE_ne, fun ψ ↦ by simp [E],
    (norm_nonneg (ψ₀ g)).trans (Finset.le_sup' (fun ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ ‖ψ g‖) hψ₀_mem),
    (Finset.sup'_lt_iff hE_ne).mpr fun ψ hψ ↦
      norm_algHom_gen_lt_one_of_isPisot hPisot.isPisot (Finset.mem_filter.mp hψ).2⟩

/-- If `δ = altProd B` is a Pisot unit and every `B j ∈ ℚ⟮δ⟯`, then there exists `κ > 0` such
that every `z ∈ altNatSet B \ ((δ * ·) '' altNatSet B)` belongs to `ℚ⟮δ⟯` and satisfies
`κ ≤ ‖ψ z‖` for some non-identical complex embedding `ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ`. -/
theorem exists_pos_forall_altNatSet_sdiff_exists_norm_ge {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hPisot : (altProd B).IsPisotUnit)
    (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ altNatSet B \ ((altProd B * ·) '' altNatSet B),
      ∃ hz : z ∈ ℚ⟮altProd B⟯, ∃ ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ,
        ψ ≠ canonicalComplexEmbedding (altProd B) ∧ κ ≤ ‖ψ ⟨z, hz⟩‖ := by
  classical
  let δ := altProd B
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hδ_pos : 0 < δ := hB.altProd_pos
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hB.altProd_ne_zero (congrArg Subtype.val h0)
  obtain ⟨E, hE_ne, hE_iff, hΦ_nonneg, hΦ_lt_one⟩ :=
    exists_noncanonical_finset_and_sup_lt_one hPisot
  let Φ : ℝ := E.sup' hE_ne fun ψ ↦ ‖ψ g‖
  have hsub := altAlphabet_subset_adjoin hmem
  have : Finite {d : ℝ // d ∈ altAlphabet B} := (finite_altAlphabet B).to_subtype
  have : Fintype {d : ℝ // d ∈ altAlphabet B} := Fintype.ofFinite _
  let μ : ℝ := 1 + ∑ d : {d : ℝ // d ∈ altAlphabet B}, ∑ ψ ∈ E, ‖ψ ⟨d.1, hsub d.2⟩‖
  have hμ_ge_one : 1 ≤ μ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ_bound : ∀ d (hd : d ∈ altAlphabet B), ∀ ψ ∈ E, ‖ψ ⟨d, hsub hd⟩‖ ≤ μ := by
    intro d hd ψ hψ
    have h1 : ‖ψ ⟨d, hsub hd⟩‖ ≤ ∑ φ ∈ E, ‖φ ⟨d, hsub hd⟩‖ :=
      Finset.single_le_sum (f := fun φ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ ‖φ ⟨d, hsub hd⟩‖)
        (fun _ _ ↦ norm_nonneg _) hψ
    have h2 : ∑ φ ∈ E, ‖φ ⟨d, hsub hd⟩‖ ≤
        ∑ x : {d : ℝ // d ∈ altAlphabet B}, ∑ φ ∈ E, ‖φ ⟨x.1, hsub x.2⟩‖ :=
      Finset.single_le_sum
        (f := fun x : {d : ℝ // d ∈ altAlphabet B} ↦ ∑ φ ∈ E, ‖φ ⟨x.1, hsub x.2⟩‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ⟨d, hd⟩)
    dsimp [μ]; linarith
  let H : ℝ := μ / (1 - Φ)
  have hH_pos : 0 < H := div_pos (zero_lt_one.trans_le hμ_ge_one) (sub_pos.mpr hΦ_lt_one)
  obtain ⟨k, hk1, hk_prop⟩ :=
    exists_len_exists_ne_canonical_norm_ge hB hPisot hmem (by linarith : 0 < 2 * H)
  let κ : ℝ := H * E.inf' hE_ne fun ψ ↦ ‖ψ g‖ ^ k
  have hpow_pos_E : ∀ ψ ∈ E, 0 < ‖ψ g‖ ^ k := fun ψ _ ↦
    pow_pos (norm_pos_iff.mpr (map_ne_zero_of_mem_nonZeroDivisors ψ ψ.injective
      (mem_nonZeroDivisors_of_ne_zero hg_ne))) k
  refine ⟨κ, mul_pos hH_pos ((Finset.lt_inf'_iff hE_ne).mpr hpow_pos_E),
    fun z ⟨hz_nat, hz_not⟩ ↦ ?_⟩
  rw [mem_altNatSet_iff] at hz_nat
  obtain ⟨hz0, m₀, hm₀_Ico, hm₀_zero⟩ := hz_nat
  let M : ℕ := max m₀ k
  have hk_le_M : k ≤ M := le_max_right m₀ k
  have hm₀_le_M : m₀ ≤ M := le_max_left m₀ k
  have hM1 : 1 ≤ M := hk1.trans hk_le_M
  let u : ℝ := z / δ ^ M
  have hu_eq_div : u = (z / δ ^ m₀) / baseProd (altSeq B) ((M - m₀) * p) := by
    rw [baseProd_altSeq_mul_period, div_div, ← pow_add, Nat.add_sub_of_le hm₀_le_M]
  have hu_Ico : u ∈ Set.Ico (0 : ℝ) 1 :=
    hu_eq_div ▸ div_baseProd_mem_Ico hβ hm₀_Ico ((M - m₀) * p)
  have hu_zero : ∀ t ≥ M * p, greedyDigit (altSeq B) u t = 0 := fun t ht ↦ by
    rw [hu_eq_div, greedyDigit_div_baseProd hβ hm₀_Ico ((M - m₀) * p) t,
      ite_eq_right (by have := Nat.mul_le_mul_right p (Nat.sub_le M m₀); omega),
      shiftBase_altSeq_mul]
    have hmul : (M - m₀) * p + m₀ * p = M * p := by rw [← add_mul, Nat.sub_add_cancel hm₀_le_M]
    exact hm₀_zero _ (by omega)
  have hu_last_ne : altBlockDigit B (greedyDigit (altSeq B) u) (M - 1) ≠ 0 := fun h0 ↦ hz_not (by
    refine ⟨z / δ, ?_, mul_div_cancel₀ z hB.altProd_ne_zero⟩
    rw [mem_altNatSet_iff]
    have hdiv_eq : (z / δ) / δ ^ (M - 1) = u := by
      rw [div_div, ← pow_succ', Nat.sub_add_cancel hM1]
    refine ⟨div_nonneg hz0 hδ_pos.le, M - 1, hdiv_eq ▸ hu_Ico, fun t ht ↦ ?_⟩
    rw [hdiv_eq]
    by_cases htM : t < M * p
    · rw [altBlockDigit_def] at h0
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hB.altWeightVec_pos j).le).mp h0
      let j : Fin p := ⟨t - (M - 1) * p, by
        have hM_mul : M * p = (M - 1) * p + p := by
          conv_lhs => rw [← Nat.sub_add_cancel hM1, add_mul, one_mul]
        omega⟩
      have hdig0 : (greedyDigit (altSeq B) u ((M - 1) * p + j.val) : ℝ) = 0 :=
        (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right (hB.altWeightVec_pos j).ne'
      rw [show (M - 1) * p + j.val = t by dsimp [j]; omega] at hdig0
      exact Nat.cast_eq_zero.mp hdig0
    · exact hu_zero t (by omega))
  let L : ℕ := M - k
  let y : ℝ := greedyRem (altSeq B) u (L * p)
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := greedyRem_mem_Ico hβ hu_Ico (L * p)
  have hy_dig : ∀ t : ℕ, greedyDigit (altSeq B) y t = greedyDigit (altSeq B) u (L * p + t) :=
    fun t ↦ by rw [greedyDigit_add, shiftBase_altSeq_mul]
  have hy_zero : ∀ t ≥ k * p, greedyDigit (altSeq B) y t = 0 := fun t ht ↦ by
    rw [hy_dig]
    have hM_eq : L * p + k * p = M * p := by rw [← add_mul, Nat.sub_add_cancel hk_le_M]
    exact hu_zero _ (by omega)
  have hy_blk_ne : altBlockDigit B (greedyDigit (altSeq B) y) (k - 1) ≠ 0 := by
    have hblk_eq : altBlockDigit B (greedyDigit (altSeq B) y) (k - 1) =
        altBlockDigit B (greedyDigit (altSeq B) u) (M - 1) := by
      rw [altBlockDigit_def, altBlockDigit_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlk : L + (k - 1) = M - 1 := by dsimp [L]; omega
      rw [hy_dig, ← add_assoc, ← add_mul, hlk]
    exact hblk_eq ▸ hu_last_ne
  obtain ⟨hy_mem, ψ, hψ_ne, hψ_ge⟩ := hk_prop y hy_Ico hy_zero hy_blk_ne
  have hψ_mem : ψ ∈ E := (hE_iff ψ).mpr hψ_ne
  let w : ℝ := ∑ m ∈ Finset.range L,
    altBlockDigit B (greedyDigit (altSeq B) u) m * δ ^ (L - 1 - m)
  have hd_u_mem : ∀ m : ℕ, altBlockDigit B (greedyDigit (altSeq B) u) m ∈ altAlphabet B :=
    fun m ↦ altBlockDigit_mem_altAlphabet (greedyDigit_lt_base hβ hu_Ico) m
  have hw_mem : w ∈ ℚ⟮δ⟯ :=
    sum_mem fun m _ ↦ mul_mem (hsub (hd_u_mem m)) (pow_mem g.2 (L - 1 - m))
  have hz_decomp : z = (w + y) * δ ^ k := by
    have htel := greedyDigit_sum_range_add_rem hβ u (L * p)
    rw [sum_range_mul_eq_sum_altBlockDigit hB, baseProd_altSeq_mul_period] at htel
    have hu_mul : u * δ ^ L = w + y := by
      rw [htel, add_mul, div_mul_cancel₀ _ (pow_pos hδ_pos L).ne']
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < L := Finset.mem_range.mp hm
      have hexp_L : δ ^ L = δ ^ (m + 1) * δ ^ (L - 1 - m) := by rw [← pow_add]; congr 1; omega
      change (altBlockDigit B (greedyDigit (altSeq B) u) m / δ ^ (m + 1)) * δ ^ L = _
      rw [hexp_L, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hδ_pos (m + 1)).ne']
    have hz_eq : z = u * δ ^ L * δ ^ k := by
      dsimp [u]
      rw [mul_assoc, ← pow_add, show L + k = M by dsimp [L]; omega,
        div_mul_cancel₀ _ (pow_pos hδ_pos M).ne']
    rw [hz_eq, hu_mul]
  have hz_mem : z ∈ ℚ⟮δ⟯ := hz_decomp ▸ mul_mem (add_mem hw_mem hy_mem) (pow_mem g.2 k)
  have hw_norm : ‖ψ ⟨w, hw_mem⟩‖ ≤ H := by
    have hw_sub : (⟨w, hw_mem⟩ : ℚ⟮δ⟯) = ∑ m ∈ Finset.range L,
        ⟨altBlockDigit B (greedyDigit (altSeq B) u) m, hsub (hd_u_mem m)⟩ * g ^ (L - 1 - m) :=
      Subtype.ext (by simp [w, g])
    rw [hw_sub, map_sum]
    have hψg_le : ‖ψ g‖ ≤ Φ := Finset.le_sup' (fun φ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ ‖φ g‖) hψ_mem
    calc ‖∑ m ∈ Finset.range L,
            ψ (⟨altBlockDigit B (greedyDigit (altSeq B) u) m, hsub (hd_u_mem m)⟩ *
              g ^ (L - 1 - m))‖
        ≤ ∑ m ∈ Finset.range L,
            ‖ψ ⟨altBlockDigit B (greedyDigit (altSeq B) u) m, hsub (hd_u_mem m)⟩‖ *
              ‖ψ g‖ ^ (L - 1 - m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
            rw [map_mul, map_pow, norm_mul, norm_pow])
      _ ≤ ∑ m ∈ Finset.range L, μ * Φ ^ (L - 1 - m) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul (hμ_bound _ (hd_u_mem m) ψ hψ_mem)
            (pow_le_pow_left₀ (norm_nonneg _) hψg_le _) (pow_nonneg (norm_nonneg _) _)
            (zero_le_one.trans hμ_ge_one)
      _ = μ * ∑ i ∈ Finset.range L, Φ ^ i := by
          rw [← Finset.mul_sum, Finset.sum_range_reflect (fun i ↦ Φ ^ i) L]
      _ ≤ H := by
          have hgeom : ∑ i ∈ Finset.range L, Φ ^ i = (1 - Φ ^ L) / (1 - Φ) := by
            rw [geom_sum_eq hΦ_lt_one.ne, ← neg_sub 1 (Φ ^ L), ← neg_sub 1 Φ, neg_div_neg_eq]
          rw [hgeom, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (zero_le_one.trans hμ_ge_one)
              (sub_le_self 1 (pow_nonneg hΦ_nonneg L)))
            (sub_pos.mpr hΦ_lt_one).le
  refine ⟨hz_mem, ψ, hψ_ne, ?_⟩
  have hz_sub : (⟨z, hz_mem⟩ : ℚ⟮δ⟯) = (⟨w, hw_mem⟩ + ⟨y, hy_mem⟩) * g ^ k :=
    Subtype.ext hz_decomp
  rw [hz_sub, map_mul, map_add, map_pow, norm_mul, norm_pow]
  have hsum_ge : H ≤ ‖ψ ⟨w, hw_mem⟩ + ψ ⟨y, hy_mem⟩‖ := by
    have h := norm_add_le (ψ ⟨w, hw_mem⟩ + ψ ⟨y, hy_mem⟩) (-ψ ⟨w, hw_mem⟩)
    simp only [add_neg_cancel_comm, norm_neg] at h
    linarith
  exact mul_le_mul hsum_ge (Finset.inf'_le (fun φ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ ‖φ g‖ ^ k) hψ_mem)
    ((Finset.lt_inf'_iff hE_ne).mpr hpow_pos_E).le (hH_pos.le.trans hsum_ge)

/-! ### 4. Theorem C (`\label{thm:sufficient}`): Pure Periodicity of Alternate Base Shifts -/

private lemma greedyDigit_div_altProd_pow_eq_zero_of_mem_altNatSet {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B) {z : ℝ} (hz : z ∈ altNatSet B) {N : ℕ}
    (hu_lt : z / (altProd B) ^ N < 1) :
    ∀ t ≥ N * p, greedyDigit (altSeq B) (z / (altProd B) ^ N) t = 0 := by
  let δ := altProd B
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  rw [mem_altNatSet_iff] at hz
  obtain ⟨hz0, k₁, hk₁_Ico, hk₁_zero⟩ := hz
  have hu_Ico : z / δ ^ N ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hz0 (pow_pos hB.altProd_pos N).le, hu_lt⟩
  intro t ht
  rcases le_or_gt k₁ N with hle | hgt
  · have hdiv_eq : z / δ ^ N = (z / δ ^ k₁) / baseProd (altSeq B) ((N - k₁) * p) := by
      rw [baseProd_altSeq_mul_period, div_div, ← pow_add, Nat.add_sub_of_le hle]
    rw [hdiv_eq, greedyDigit_div_baseProd hβ hk₁_Ico ((N - k₁) * p) t,
      ite_eq_right (by have := Nat.mul_le_mul_right p (Nat.sub_le N k₁); omega),
      shiftBase_altSeq_mul]
    have hmul : (N - k₁) * p + k₁ * p = N * p := by rw [← add_mul, Nat.sub_add_cancel hle]
    exact hk₁_zero _ (by omega)
  · have hdiv_eq : z / δ ^ k₁ = (z / δ ^ N) / baseProd (altSeq B) ((k₁ - N) * p) := by
      rw [baseProd_altSeq_mul_period, div_div, ← pow_add, Nat.add_sub_of_le hgt.le]
    have hmul : (k₁ - N) * p + N * p = k₁ * p := by rw [← add_mul, Nat.sub_add_cancel hgt.le]
    have hstep := hk₁_zero ((k₁ - N) * p + t) (by omega)
    rwa [hdiv_eq, greedyDigit_div_baseProd hβ hu_Ico ((k₁ - N) * p) ((k₁ - N) * p + t),
      ite_eq_right (by omega), shiftBase_altSeq_mul, Nat.add_sub_cancel_left] at hstep

/-- If `B` is an alternate base with `HasFinitenessProperty B` and `altProd B` is a Pisot unit,
then `B` satisfies `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_of_hasFinitenessProperty {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B)
    (hPisot : (altProd B).IsPisotUnit) :
    HasPurePeriodicity B := by
  classical
  let δ := altProd B
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := hB.altProd_pos
  have hmem : ∀ j : Fin p, B j ∈ ℚ⟮δ⟯ := mem_adjoin_altProd_of_hasFinitenessProperty hB hF
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_forall_altNatSet_sdiff_exists_norm_ge hB hPisot hmem
  obtain ⟨r, hr_pos, hper_adm⟩ :=
    exists_periodic_zero_prefix_admissible_of_hasFinitenessProperty hB hF
  let g : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  obtain ⟨E, hE_ne, hE_iff, hΦ_nonneg, hΦ_lt_one⟩ :=
    exists_noncanonical_finset_and_sup_lt_one hPisot
  let Φ : ℝ := E.sup' hE_ne fun ψ ↦ ‖ψ g‖
  have htend_Φ : Tendsto (fun N : ℕ ↦ Φ ^ (N + 1) + Φ) atTop (𝓝 (0 + Φ)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hΦ_nonneg hΦ_lt_one).comp
      (tendsto_add_atTop_nat 1)).add tendsto_const_nhds
  rw [zero_add] at htend_Φ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend_Φ).2 1 hΦ_lt_one)
  let γ : ℝ := min κ (1 / δ ^ r)
  rw [hasPurePeriodicity_iff]
  refine ⟨γ, lt_min hκ_pos (div_pos zero_lt_one (pow_pos hδ_pos r)), fun q hq ↦ ?_⟩
  rcases eq_or_lt_of_le hq.1 with hq0 | hq_pos
  · rw [← hq0, greedyDigit_zero, isPurelyPeriodicSeq_iff]
    exact ⟨1, Nat.one_pos, fun _ ↦ rfl⟩
  · have hq_lt_κ : (q : ℝ) < κ := hq.2.trans_le (min_le_left _ _)
    have hq_lt_pow : (q : ℝ) < 1 / δ ^ r := hq.2.trans_le (min_le_right _ _)
    obtain ⟨N, ⟨hN_pos, hz_int⟩, hN_gt⟩ :=
      (infinite_mul_pow_sub_one_mem_adjoin_int hPisot.isAlgebraicUnit q).exists_gt (max r N₀)
    have hrN : r < N := (le_max_left r N₀).trans_lt hN_gt
    have hN₀_le : N₀ ≤ N := ((le_max_right r N₀).trans_lt hN_gt).le
    have hconj_le_one : ∀ φ ∈ E, ‖φ g‖ * ‖φ g ^ N - 1‖ ≤ 1 := fun φ hφ ↦ by
      have hφ_le : ‖φ g‖ ≤ Φ := Finset.le_sup' (fun ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ ↦ ‖ψ g‖) hφ
      calc ‖φ g‖ * ‖φ g ^ N - 1‖
          ≤ ‖φ g‖ * (‖φ g‖ ^ N + 1) := mul_le_mul_of_nonneg_left
            (by simpa [norm_pow] using norm_sub_le (φ g ^ N) 1) (norm_nonneg _)
        _ ≤ Φ * (Φ ^ N + 1) := mul_le_mul hφ_le
            (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hφ_le N) 1) (by positivity) hΦ_nonneg
        _ = Φ ^ (N + 1) + Φ := by ring
        _ ≤ 1 := (hN₀ N hN₀_le).le
    let z : ℝ := (q : ℝ) * (δ ^ N - 1)
    have hdN_gt : 1 < δ ^ N := one_lt_pow₀ hδ1 hN_pos.ne'
    have hz_pos : 0 < z := mul_pos hq_pos (sub_pos.mpr hdN_gt)
    have hz_two : z ∈ twoWayFinSet B := adjoin_int_subset_twoWayFinSet hB hF hz_int
    have hex_nat : ∃ K : ℕ, z * δ ^ K ∈ altNatSet B := by
      rw [mem_twoWayFinSet_iff] at hz_two
      obtain ⟨k₀, hk₀⟩ := hz_two
      rw [abs_of_pos hz_pos, mem_altFinSet_iff, isFiniteSeq_iff] at hk₀
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hk₀.2
      refine ⟨R₀, ?_⟩
      rw [mem_altNatSet_iff]
      have hdiv_eq : (z * δ ^ R₀) / δ ^ (R₀ + k₀) = z / δ ^ k₀ := by
        rw [pow_add, mul_comm (δ ^ R₀), mul_div_mul_right _ _ (pow_pos hδ_pos R₀).ne']
      refine ⟨mul_nonneg hz_pos.le (pow_pos hδ_pos R₀).le, R₀ + k₀, hdiv_eq ▸ hk₀.1, fun t ht ↦ ?_⟩
      rw [hdiv_eq]
      exact hR₀ t ((Nat.le_add_right R₀ k₀).trans
        ((Nat.le_mul_of_pos_right _ (NeZero.pos p)).trans ht))
    let m₀ : ℕ := Nat.find hex_nat
    have hm₀_nat : z * δ ^ m₀ ∈ altNatSet B := Nat.find_spec hex_nat
    have hm₀_eq_zero : m₀ = 0 := by
      by_contra hm₀_ne
      have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero hm₀_ne
      have hnot_mul : z * δ ^ m₀ ∉ (δ * ·) '' altNatSet B := by
        rintro ⟨w, hw, hw_eq⟩
        have heq_w : z * δ ^ (m₀ - 1) = w := by
          apply mul_left_cancel₀ hB.altProd_ne_zero
          calc δ * (z * δ ^ (m₀ - 1))
              = z * (δ ^ (m₀ - 1) * δ) := by ring
            _ = z * δ ^ m₀ := by rw [← pow_succ, Nat.sub_add_cancel hm₀_pos]
            _ = δ * w := hw_eq.symm
        exact Nat.find_min hex_nat (by omega : m₀ - 1 < m₀) (heq_w.symm ▸ hw)
      obtain ⟨hw_mem, ψ, hψ_ne, hψ_ge⟩ := hκ (z * δ ^ m₀) ⟨hm₀_nat, hnot_mul⟩
      have hψ_mem : ψ ∈ E := (hE_iff ψ).mpr hψ_ne
      have hsub_eq : (⟨z * δ ^ m₀, hw_mem⟩ : ℚ⟮δ⟯) =
          (q : ℚ⟮δ⟯) * (g ^ N - 1) * (g ^ (m₀ - 1) * g) := by
        ext; push_cast
        have hpow_m : δ ^ (m₀ - 1) * δ = δ ^ m₀ := by rw [← pow_succ, Nat.sub_add_cancel hm₀_pos]
        dsimp [z, g]; rw [hpow_m]
      rw [hsub_eq] at hψ_ge
      have hq_norm : ‖ψ (q : ℚ⟮δ⟯)‖ = (q : ℝ) := by
        rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
          Real.norm_of_nonneg hq_pos.le]
      have hnorm_le : ‖ψ ((q : ℚ⟮δ⟯) * (g ^ N - 1) * (g ^ (m₀ - 1) * g))‖ ≤ (q : ℝ) := by
        rw [map_mul, map_mul, map_sub, map_pow, map_one, map_mul, map_pow,
          norm_mul, norm_mul, norm_mul, norm_pow, hq_norm]
        have hpow_le : ‖ψ g‖ ^ (m₀ - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _)
          (norm_algHom_gen_lt_one_of_isPisot hPisot.isPisot hψ_ne).le
        calc (q : ℝ) * ‖ψ g ^ N - 1‖ * (‖ψ g‖ ^ (m₀ - 1) * ‖ψ g‖)
            = (q : ℝ) * ((‖ψ g‖ * ‖ψ g ^ N - 1‖) * ‖ψ g‖ ^ (m₀ - 1)) := by ring
          _ ≤ (q : ℝ) * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hconj_le_one ψ hψ_mem) hpow_le
                (pow_nonneg (norm_nonneg _) _) zero_le_one) hq_pos.le
          _ = (q : ℝ) := by ring
      linarith
    have hz_nat : z ∈ altNatSet B := by
      rwa [hm₀_eq_zero, pow_zero, mul_one] at hm₀_nat
    have hz_lt_pow : z < δ ^ (N - r) := by
      have hd_split : δ ^ N = δ ^ r * δ ^ (N - r) := by rw [← pow_add, Nat.add_sub_of_le hrN.le]
      calc z = (q : ℝ) * (δ ^ N - 1) := rfl
        _ < (1 / δ ^ r) * (δ ^ N - 1) := mul_lt_mul_of_pos_right hq_lt_pow (sub_pos.mpr hdN_gt)
        _ < (1 / δ ^ r) * δ ^ N :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos zero_lt_one (pow_pos hδ_pos r))
        _ = δ ^ (N - r) := by rw [hd_split]; field_simp [(pow_pos hδ_pos r).ne']
    let u : ℝ := z / δ ^ N
    let v : ℝ := z / δ ^ (N - r)
    have hv_Ico : v ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hz_pos.le (pow_pos hδ_pos _).le,
        (div_lt_one (pow_pos hδ_pos _)).mpr hz_lt_pow⟩
    have hu_eq_v : u = v / baseProd (altSeq B) (r * p) := by
      rw [baseProd_altSeq_mul_period, div_div, ← pow_add, Nat.sub_add_cancel hrN.le]
    have hu_Ico : u ∈ Set.Ico (0 : ℝ) 1 := hu_eq_v ▸ div_baseProd_mem_Ico hβ hv_Ico (r * p)
    have hu_pre : ∀ t < r * p, greedyDigit (altSeq B) u t = 0 := fun t ht ↦ by
      rw [hu_eq_v, greedyDigit_div_baseProd hβ hv_Ico (r * p) t, ite_eq_left ht]
    have hu_post : ∀ t ≥ N * p, greedyDigit (altSeq B) u t = 0 :=
      greedyDigit_div_altProd_pow_eq_zero_of_mem_altNatSet hB hz_nat hu_Ico.2
    obtain ⟨x', hx'_Ico, hx'_dig⟩ := hper_adm hu_Ico hrN hu_pre hu_post
    let c : ℕ → ℕ := fun t ↦ greedyDigit (altSeq B) u (t % (N * p))
    have hrep_x' : IsCantorRep (altSeq B) x' c := by
      have h := isCantorRep_greedyDigit hβ hB.hasDivergentProd_altSeq ⟨hx'_Ico.1, hx'_Ico.2.le⟩
      rwa [hx'_dig] at h
    have hval_x' := eventuallyPeriodic_altSeq_value hB hrep_x' (r := 0) (s := N) hN_pos
      (fun t _ ↦ by dsimp [c]; rw [Nat.add_mod_right])
    change x' * δ ^ 0 * (δ ^ N - 1) =
      ∑ i : Fin p,
        ((δ ^ N - 1) * aeval δ (altPreperiodPoly c 0 i) + aeval δ (altPeriodPoly c 0 N i)) *
          altWeightVec B i at hval_x'
    have hpre0 : ∀ i : Fin p, aeval δ (altPreperiodPoly c 0 i) = 0 := fun i ↦ by
      rw [eval_altPreperiodPoly, Finset.sum_range_zero]
    have hper_c : ∀ i : Fin p, altPeriodPoly c 0 N i =
        altPreperiodPoly (greedyDigit (altSeq B) u) N i := fun i ↦ by
      rw [altPeriodPoly_def, altPreperiodPoly_def]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < N := Finset.mem_range.mp hm
      have hlt_Np : m * p + i.val < N * p := (Nat.add_lt_add_left i.isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hm_lt)
      simp only [zero_add, c, Nat.mod_eq_of_lt hlt_Np]
    have hx'_sum : x' * (δ ^ N - 1) =
        ∑ i : Fin p,
          aeval δ (altPreperiodPoly (greedyDigit (altSeq B) u) N i) * altWeightVec B i := by
      rw [pow_zero, mul_one] at hval_x'
      rw [hval_x']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpre0 i, mul_zero, zero_add, hper_c i]
    have hu_sum := mul_altProd_pow_eq_sum_altPreperiodPoly hB hu_Ico hu_post
    have hx'_mul : x' * (δ ^ N - 1) = (q : ℝ) * (δ ^ N - 1) := by
      rw [hx'_sum, ← hu_sum]
      dsimp [u, z]
      exact div_mul_cancel₀ _ (pow_pos hδ_pos N).ne'
    have hx'_eq : x' = (q : ℝ) := mul_right_cancel₀ (sub_pos.mpr hdN_gt).ne' hx'_mul
    rw [← hx'_eq, hx'_dig, isPurelyPeriodicSeq_iff]
    exact ⟨N * p, Nat.mul_pos hN_pos (NeZero.pos p), fun k ↦ by rw [Nat.add_mod_right]⟩

/-- If `B` is an alternate base with `HasFinitenessProperty B` and `altProd B` is a Pisot unit,
then every cyclic shift `altShift B i` satisfies `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_altShift_of_hasFinitenessProperty {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B)
    (hPisot : (altProd B).IsPisotUnit) (i : ℕ) :
    HasPurePeriodicity (altShift B i) :=
  hasPurePeriodicity_of_hasFinitenessProperty (hB.altShift i) (hF.altShift hB i)
    ((altProd_altShift B i).symm ▸ hPisot)


end Papers.arxiv_2402_01367
