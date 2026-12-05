module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Exponential bounds for
   monochromatic sums equal to products", arXiv:2408.11591, https://arxiv.org/abs/2408.11591.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11591.Defs

/-!
# Dilation-Invariant Ramsey Lemma and Exponential Upper Bounds for `arXiv:2408.11591`

This module formalizes the dilation-invariant Ramsey reduction, the general `(m, n)`
sum-equals-product upper bound, threshold attainment for `sumEqProdRamsey` and
`sumEqProdUnrestrictedRamsey`, and the height-four exponential tower upper bound
`< r ^ (r ^ (r ^ (3 * r)))` (`2 ≤ r`) from Matt Bowen's paper *Exponential bounds for
monochromatic sums equal to products* (`arXiv:2408.11591v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_11591.exists_dilation_invariant_tuples`,
  `Papers.arxiv_2408_11591.exists_monochromatic_scaled_tuples`,
  `Papers.arxiv_2408_11591.not_exists_monochromatic_finset_card_two_six`.
- `Papers.arxiv_2408_11591.exists_mono_general_sum_eq_prod_ge`,
  `Papers.arxiv_2408_11591.exists_mono_general_sum_eq_prod`.
- `Papers.arxiv_2408_11591.isSumEqProdRamsey_two_mul_ramsey_pow`,
  `Papers.arxiv_2408_11591.exists_isSumEqProdRamsey`,
  `Papers.arxiv_2408_11591.isSumEqProdRamsey_sumEqProdRamsey`,
  `Papers.arxiv_2408_11591.isLeast_sumEqProdRamsey`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_le_iff`,
  `Papers.arxiv_2408_11591.lt_sumEqProdRamsey_iff`.
- `Papers.arxiv_2408_11591.isSumEqProdUnrestrictedRamsey_ramsey_pow`,
  `Papers.arxiv_2408_11591.exists_isSumEqProdUnrestrictedRamsey`,
  `Papers.arxiv_2408_11591.isSumEqProdUnrestrictedRamsey_sumEqProdUnrestrictedRamsey`,
  `Papers.arxiv_2408_11591.isLeast_sumEqProdUnrestrictedRamsey`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_le_iff`,
  `Papers.arxiv_2408_11591.lt_sumEqProdUnrestrictedRamsey_iff`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_le_sumEqProdRamsey`.
- `Papers.arxiv_2408_11591.two_mul_ramsey_pow_lt_tower`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_lt_tower`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_lt_tower`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.11591v1`):
- `main.tex:108–115` (`\label{thm: m}`): `exists_mono_general_sum_eq_prod_ge`,
  `exists_mono_general_sum_eq_prod`, `sumEqProdRamsey_lt_tower`,
  `sumEqProdUnrestrictedRamsey_lt_tower`.
- `main.tex:136–138, 150–152` (`\label{claim}`): `exists_dilation_invariant_tuples`,
  `exists_monochromatic_scaled_tuples`, `not_exists_monochromatic_finset_card_two_six`.
- `main.tex:142–146` (upper bound proof): `isSumEqProdRamsey_two_mul_ramsey_pow`,
  `two_mul_ramsey_pow_lt_tower`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11591

/-! ### 1. Dilation-Invariant Ramsey Tuple Lemma and Set-Cardinality Counterexample -/

private lemma sum_sub_strictMono {n : ℕ} (f : Fin (n + 1) → ℕ) (hf : StrictMono f) :
    ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun u : Fin (m + 1) ↦ f u.castSucc)
      (fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab))
    rw [Fin.castSucc_zero] at hstep
    have hcongr : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hcongr, hstep, hlast]
    have hle1 : f 0 ≤ f (Fin.last m).castSucc := hf.monotone (Fin.zero_le _)
    have hle2 : f (Fin.last m).castSucc ≤ f (Fin.last (m + 1)) := hf.monotone (Fin.le_last _)
    omega

private lemma subprod_congr {s₁ s₂ : ℕ → ℕ} {i j : ℕ}
    (h : ∀ k ∈ Finset.Ico i j, s₁ k = s₂ k) : subprod s₁ i j = subprod s₂ i j := by
  rw [subprod_def, subprod_def]; exact Finset.prod_congr rfl h

private lemma exists_dilation_invariant_tuples_aux (K : ℕ) {n r M : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (cNat : ℕ → Fin r) :
    ∀ m ≤ M, ∃ (S : ℕ → Fin n → ℕ) (s : ℕ → ℕ),
      (∀ j < m, ∀ t : Fin n, K ≤ S j t) ∧ (∀ j < m, s j = S j ⟨0, hn⟩) ∧
      (∀ j < m, ∑ t : Fin n, S j t ≤ K * cliqueRamseySymm (n + 1) (r ^ M)) ∧
      ∀ i j : ℕ, i ≤ j → j < m → ∃ col : Fin r,
        (∀ t : Fin n, cNat (subprod s i j * S j t) = col) ∧
          cNat (subprod s i j * (∑ t : Fin n, S j t)) = col := by
  intro m
  induction m with
  | zero => intro _; refine ⟨fun _ _ ↦ K, fun _ ↦ K, ?_, ?_, ?_, ?_⟩ <;> intro j <;> omega
  | succ m ih =>
    intro hm
    obtain ⟨S, s, hSK, hs, hsumB, hcol⟩ := ih (by omega)
    let Nm := cliqueRamseySymm (n + 1) (r ^ (m + 1))
    have hNm_le : Nm ≤ cliqueRamseySymm (n + 1) (r ^ M) :=
      cliqueRamseySymm_mono_right (n + 1)
        (Nat.one_le_pow (m + 1) r hr) (Nat.pow_le_pow_right hr hm)
    let equiv : (Fin (m + 1) → Fin r) ≃ Fin (r ^ (m + 1)) :=
      Fintype.equivFinOfCardEq (by simp)
    let tupleCol : ℕ → Fin (m + 1) → Fin r := fun d u ↦ cNat (subprod s u.val m * (K * d))
    obtain ⟨colIdx, idx, hstrict, hbdd, hpair⟩ :=
      exists_monochromatic_strictMono_of_cliqueRamseySymm_le
        (le_rfl : cliqueRamseySymm (n + 1) (r ^ (m + 1)) ≤ Nm)
        (fun p q ↦ equiv (tupleCol (q - p)))
    let T : Fin (m + 1) → Fin r := equiv.symm colIdx
    have hdiff_col : ∀ g h : Fin (n + 1), g < h → ∀ u : Fin (m + 1),
        cNat (subprod s u.val m * (K * (idx h - idx g))) = T u := fun g h hgh u ↦ by
      have heq : tupleCol (idx h - idx g) = T :=
        equiv.injective (by rw [equiv.apply_symm_apply]; exact hpair g h hgh)
      exact congrFun heq u
    let Sm : Fin n → ℕ := fun t ↦ K * (idx t.succ - idx t.castSucc)
    have hSm_ge : ∀ t : Fin n, K ≤ Sm t := fun t ↦ by
      have hlt : idx t.castSucc < idx t.succ := hstrict Fin.castSucc_lt_succ
      calc K = K * 1 := (mul_one K).symm
        _ ≤ K * (idx t.succ - idx t.castSucc) := Nat.mul_le_mul_left K (by omega)
    have hSm_sum_eq : ∑ t : Fin n, Sm t = K * (idx (Fin.last n) - idx 0) := by
      dsimp only [Sm]; rw [← Finset.mul_sum, sum_sub_strictMono idx hstrict]
    have hSm_sum_le : ∑ t : Fin n, Sm t ≤ K * cliqueRamseySymm (n + 1) (r ^ M) := by
      rw [hSm_sum_eq]
      have h0 := (hbdd 0).1; have hlast := (hbdd (Fin.last n)).2
      exact Nat.mul_le_mul_left K (by omega)
    let S' : ℕ → Fin n → ℕ := Function.update S m Sm
    let s' : ℕ → ℕ := Function.update s m (Sm ⟨0, hn⟩)
    have hsub_eq : ∀ i j : ℕ, j ≤ m → subprod s' i j = subprod s i j := fun i j hjm ↦
      subprod_congr fun k hk ↦
        Function.update_of_ne (by rw [Finset.mem_Ico] at hk; omega) _ _
    refine ⟨S', s', ?_, ?_, ?_, ?_⟩
    · intro j hj t
      rcases eq_or_ne j m with hjm_eq | hjm
      · subst j; simpa [S'] using hSm_ge t
      · simp only [S', Function.update_of_ne hjm]; exact hSK j (by omega) t
    · intro j hj
      rcases eq_or_ne j m with hjm_eq | hjm
      · subst j; simp [S', s']
      · simp only [S', s', Function.update_of_ne hjm]; exact hs j (by omega)
    · intro j hj
      rcases eq_or_ne j m with hjm_eq | hjm
      · subst j; simpa [S'] using hSm_sum_le
      · simp only [S', Function.update_of_ne hjm]; exact hsumB j (by omega)
    · intro i j hij hj
      rcases eq_or_ne j m with hjm_eq | hjm
      · subst j
        refine ⟨T ⟨i, by omega⟩, fun t ↦ ?_, ?_⟩
        · rw [hsub_eq i m le_rfl]; simp only [S', Function.update_self]
          exact hdiff_col t.castSucc t.succ Fin.castSucc_lt_succ ⟨i, by omega⟩
        · rw [hsub_eq i m le_rfl]; simp only [S', Function.update_self, hSm_sum_eq]
          have h0last : (0 : Fin (n + 1)) < Fin.last n := by
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
          exact hdiff_col 0 (Fin.last n) h0last ⟨i, by omega⟩
      · rw [hsub_eq i j (by omega)]; simp only [S', Function.update_of_ne hjm]
        exact hcol i j hij (by omega)

/-- Dilation-parameterized Ramsey tuple lemma: for any `1 ≤ K`, `1 ≤ n`, and any `r`-coloring `c`
of `{1, ..., (K * R(n + 1; r ^ M)) ^ M}`, there exist `n`-tuples `S j : Fin n → ℕ` (`j < M`) with
entries at least `K`, initial entries `s j = S j ⟨0, hn⟩`, and row sums at most
`K * R(n + 1; r ^ M)` such that for all `i ≤ j < M`, the scaled entries `subprod s i j * S j t` and
the scaled sum `subprod s i j * ∑ t, S j t` all lie in the interval and share a common color. -/
theorem exists_dilation_invariant_tuples {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) (r M : ℕ)
    (c : Finset.Icc 1 ((K * cliqueRamseySymm (n + 1) (r ^ M)) ^ M) → Fin r) :
    ∃ (S : ℕ → Fin n → ℕ) (s : ℕ → ℕ),
      (∀ j < M, ∀ t : Fin n, K ≤ S j t) ∧
      (∀ j < M, s j = S j ⟨0, hn⟩) ∧
      (∀ j < M, ∑ t : Fin n, S j t ≤ K * cliqueRamseySymm (n + 1) (r ^ M)) ∧
      ∀ i j : ℕ, i ≤ j → j < M →
        ∃ col : Fin r,
          (∀ t : Fin n,
            ∃ hmem : subprod s i j * S j t ∈
                Finset.Icc 1 ((K * cliqueRamseySymm (n + 1) (r ^ M)) ^ M),
              c ⟨subprod s i j * S j t, hmem⟩ = col) ∧
          ∃ hsum : subprod s i j * (∑ t : Fin n, S j t) ∈
              Finset.Icc 1 ((K * cliqueRamseySymm (n + 1) (r ^ M)) ^ M),
            c ⟨subprod s i j * (∑ t : Fin n, S j t), hsum⟩ = col := by
  rcases eq_or_ne M 0 with rfl | hM0
  · refine ⟨fun _ _ ↦ K, fun _ ↦ K, ?_, ?_, ?_, ?_⟩ <;> intro j <;> omega
  rcases eq_or_ne r 0 with rfl | hr0
  · have hB : 1 ≤ K * cliqueRamseySymm (n + 1) (0 ^ M) := by
      rw [Nat.zero_pow (Nat.pos_of_ne_zero hM0), cliqueRamseySymm_zero_right]; omega
    exact Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow M _ hB⟩⟩)
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let i0 : Fin n := ⟨0, hn⟩
  let B := K * cliqueRamseySymm (n + 1) (r ^ M)
  let N := B ^ M
  have hB_pos : 1 ≤ B := by
    have hR := le_cliqueRamseySymm (n + 1) (Nat.one_le_pow M r hr)
    exact le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hK (by omega))
  let cNat : ℕ → Fin r := fun z ↦ if hz : z ∈ Finset.Icc 1 N then c ⟨z, hz⟩ else ⟨0, hr⟩
  obtain ⟨S, s, hSK, hs, hsumB, hcol⟩ :=
    exists_dilation_invariant_tuples_aux K hn hr cNat M le_rfl
  have hmem_scaled : ∀ i j v : ℕ, i ≤ j → j < M → 1 ≤ v → v ≤ B →
      subprod s i j * v ∈ Finset.Icc 1 N := fun i j v hij hjM hv1 hvB ↦ by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hsp_pos : 1 ≤ subprod s i j := subprod_pos fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hs k (by omega)]; exact le_trans hK (hSK k (by omega) i0)
      exact le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hsp_pos hv1)
    · have hsp_le : subprod s i j ≤ B ^ (j - i) := subprod_le_pow fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hs k (by omega)]
        exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))
          (hsumB k (by omega))
      calc subprod s i j * v ≤ B ^ (j - i) * B := Nat.mul_le_mul hsp_le hvB
        _ = B ^ (j - i + 1) := (pow_succ B (j - i)).symm
        _ ≤ B ^ M := Nat.pow_le_pow_right hB_pos (by omega)
  refine ⟨S, s, hSK, hs, hsumB, fun i j hij hjM ↦ ?_⟩
  obtain ⟨col, hcol_t, hcol_sum⟩ := hcol i j hij hjM
  refine ⟨col, fun t ↦ ?_, ?_⟩
  · have hmem := hmem_scaled i j (S j t) hij hjM (le_trans hK (hSK j hjM t))
      (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)) (hsumB j hjM))
    refine ⟨hmem, ?_⟩
    have hc := hcol_t t; dsimp only [cNat] at hc; split_ifs at hc; exact hc
  · have hmem := hmem_scaled i j (∑ t : Fin n, S j t) hij hjM
      (le_trans (le_trans hK (hSK j hjM i0))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))) (hsumB j hjM)
    refine ⟨hmem, ?_⟩
    dsimp only [cNat] at hcol_sum; split_ifs at hcol_sum; exact hcol_sum

/-- Unit-dilation (`K = 1`) specialization of `exists_dilation_invariant_tuples`: in any
`r`-coloring of `{1, ..., R(n + 1; r ^ M) ^ M}`, there exist positive `n`-tuples `S j` (`j < M`)
with initial entries `s j = S j ⟨0, hn⟩` such that for all `i ≤ j < M`, all scaled entries
`subprod s i j * S j t` and `subprod s i j * ∑ t, S j t` share a single color depending only on
`i` and `j`. -/
theorem exists_monochromatic_scaled_tuples {n : ℕ} (hn : 1 ≤ n) (r M : ℕ)
    (c : Finset.Icc 1 (cliqueRamseySymm (n + 1) (r ^ M) ^ M) → Fin r) :
    ∃ (S : ℕ → Fin n → ℕ) (s : ℕ → ℕ),
      (∀ j < M, ∀ t : Fin n, 1 ≤ S j t) ∧
      (∀ j < M, s j = S j ⟨0, hn⟩) ∧
      (∀ j < M, ∑ t : Fin n, S j t ≤ cliqueRamseySymm (n + 1) (r ^ M)) ∧
      ∀ i j : ℕ, i ≤ j → j < M →
        ∃ col : Fin r,
          (∀ t : Fin n,
            ∃ hmem : subprod s i j * S j t ∈
                Finset.Icc 1 (cliqueRamseySymm (n + 1) (r ^ M) ^ M),
              c ⟨subprod s i j * S j t, hmem⟩ = col) ∧
          ∃ hsum : subprod s i j * (∑ t : Fin n, S j t) ∈
              Finset.Icc 1 (cliqueRamseySymm (n + 1) (r ^ M) ^ M),
            c ⟨subprod s i j * (∑ t : Fin n, S j t), hsum⟩ = col := by
  let c₁ : Finset.Icc 1 ((1 * cliqueRamseySymm (n + 1) (r ^ M)) ^ M) → Fin r :=
    fun u ↦ c ⟨u.1, by simpa only [one_mul] using u.2⟩
  obtain ⟨S, s, hS1, hs, hsum, hmono⟩ := exists_dilation_invariant_tuples le_rfl hn r M c₁
  refine ⟨S, s, hS1, hs, fun j hj ↦ by simpa only [one_mul] using hsum j hj, fun i j hij hjM ↦ ?_⟩
  obtain ⟨col, ht, htot⟩ := hmono i j hij hjM
  exact ⟨col, fun t ↦ ⟨by simpa only [one_mul] using (ht t).1, (ht t).2⟩,
    ⟨by simpa only [one_mul] using htot.1, htot.2⟩⟩

/-- Counterexample at `(r, n, M) = (2, 2, 1)` (`R(2 + 1; 2 ^ 1) ^ 1 = 6`) to requiring `S₁` to be a
finite set of cardinality `n` rather than an `n`-tuple: coloring `{1, 2, 4}` with `0` and
`{3, 5, 6}` with `1` leaves no 2-element subset `S₁ ⊆ {1, ..., 6}` with `S₁ ∪ {∑ x ∈ S₁, x}`
monochromatic. -/
theorem not_exists_monochromatic_finset_card_two_six :
    cliqueRamseySymm (2 + 1) (2 ^ 1) ^ 1 = 6 ∧
      ∃ c : Finset.Icc 1 6 → Fin 2,
        ¬ ∃ (S₁ : Finset ℕ) (col : Fin 2),
          S₁.card = 2 ∧
            ∀ z ∈ S₁ ∪ {∑ x ∈ S₁, x},
              ∃ hz : z ∈ Finset.Icc 1 6, c ⟨z, hz⟩ = col := by
  refine ⟨by simp [cliqueRamseySymm_three_two],
    ⟨fun u ↦ if u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 4 then 0 else 1, ?_⟩⟩
  rintro ⟨S₁, col, hcard, hmono⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hu_mem, hcu⟩ := hmono u (by simp)
  obtain ⟨hv_mem, hcv⟩ := hmono v (by simp)
  obtain ⟨huv_mem, hcuv⟩ := hmono (u + v) (by simp [Finset.sum_pair huv])
  rw [Finset.mem_Icc] at hu_mem hv_mem huv_mem
  dsimp only at hcu hcv hcuv
  fin_cases col <;> (split_ifs at hcu hcv hcuv <;> first | contradiction | omega)

/-! ### 2. General `(m, n)` Monochromatic Sum-Equals-Product Upper Bounds -/

private lemma prod_subprod_succ {s : ℕ → ℕ} {k : ℕ} (f : Fin (k + 1) → ℕ) (hf : Monotone f) :
    ∏ j : Fin k, subprod s (f j.castSucc) (f j.succ) = subprod s (f 0) (f (Fin.last k)) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Fin.prod_univ_castSucc]
    have hstep := ih (fun u : Fin (k' + 1) ↦ f u.castSucc)
      (fun a b hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab))
    rw [Fin.castSucc_zero] at hstep
    have hcongr : ∏ i : Fin k', subprod s (f i.castSucc.castSucc) (f i.castSucc.succ) =
        ∏ i : Fin k', subprod s (f i.castSucc.castSucc) (f i.succ.castSucc) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, hstep, Fin.succ_last]
    exact subprod_mul_subprod s (hf (Fin.zero_le _)) (hf (Fin.le_last _))

/-- Dilation-parameterized general `(m, n)` sum-equals-product Ramsey theorem: for all `1 ≤ K`,
`1 ≤ m`, `1 ≤ n`, and every `r`-coloring `c` of
`{1, ..., (K * R(n + 1; r ^ R(m + 1; r))) ^ R(m + 1; r)}`, there exist a color `col`, an `n`-tuple
`a`, and an `m`-tuple `x` with entries at least `K` satisfying `∑ i, a i = ∏ j, x j` such that
`generalSumEqProdSet a x` is contained in the interval and monochromatic of color `col`. -/
theorem exists_mono_general_sum_eq_prod_ge {K m n : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : ℕ)
    (c : Finset.Icc 1
      ((K * cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r)) ^
        cliqueRamseySymm (m + 1) r) → Fin r) :
    ∃ (col : Fin r) (a : Fin n → ℕ) (x : Fin m → ℕ),
      (∀ i : Fin n, K ≤ a i) ∧
      (∀ j : Fin m, K ≤ x j) ∧
      ∑ i, a i = ∏ j, x j ∧
      ∃ hsub : generalSumEqProdSet a x ⊆
          Finset.Icc 1
            ((K * cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r)) ^
              cliqueRamseySymm (m + 1) r),
        ∀ z (hz : z ∈ generalSumEqProdSet a x), c ⟨z, hsub hz⟩ = col := by
  rcases m with _ | m'
  · omega
  rcases eq_or_ne r 0 with rfl | hr0
  · have hB : 1 ≤ K * cliqueRamseySymm (n + 1) (0 ^ cliqueRamseySymm (m' + 1 + 1) 0) := by
      rw [cliqueRamseySymm_zero_right]
      simp only [Nat.zero_pow (by decide : 0 < 2), cliqueRamseySymm_zero_right]; omega
    exact Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ hB⟩⟩)
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let i0 : Fin n := ⟨0, hn⟩
  let M := cliqueRamseySymm (m' + 1 + 1) r
  let N := (K * cliqueRamseySymm (n + 1) (r ^ M)) ^ M
  obtain ⟨S, s, hSK, hs, _, hmono⟩ := exists_dilation_invariant_tuples hK hn r M c
  let cNat : ℕ → Fin r := fun z ↦ if hz : z ∈ Finset.Icc 1 N then c ⟨z, hz⟩ else ⟨0, hr⟩
  obtain ⟨col, idx₁, hstrict₁, hbdd₁, hpair₁⟩ :=
    exists_monochromatic_strictMono_of_cliqueRamseySymm_le
      (le_rfl : cliqueRamseySymm (m' + 1 + 1) r ≤ M)
      (fun p q ↦ cNat (subprod s (p - 1) (q - 1)))
  let idx : Fin (m' + 1 + 1) → ℕ := fun g ↦ idx₁ g - 1
  have hstrict : StrictMono idx := fun g h hgh ↦ by
    have hg1 := (hbdd₁ g).1; have hlt := hstrict₁ hgh; dsimp only [idx]; omega
  have hbdd : ∀ g : Fin (m' + 1 + 1), idx g < M := fun g ↦ by
    have hg := hbdd₁ g; dsimp only [idx]; omega
  have hsubprod_mem : ∀ g h : Fin (m' + 1 + 1), g < h →
      ∃ hmem : subprod s (idx g) (idx h) ∈ Finset.Icc 1 N,
        c ⟨subprod s (idx g) (idx h), hmem⟩ = col := fun g h hgh ↦ by
    have hlt := hstrict hgh; have hhM := hbdd h
    let q := idx h - 1
    have hq_eq : subprod s (idx g) (idx h) = subprod s (idx g) q * S q i0 := by
      have hsucc : q + 1 = idx h := by omega
      rw [← hsucc, subprod_succ_right s (by omega), hs q (by omega)]
    obtain ⟨_, ht, _⟩ := hmono (idx g) q (by omega) (by omega)
    obtain ⟨hmem, _⟩ := ht i0
    rw [← hq_eq] at hmem
    refine ⟨hmem, ?_⟩
    have hc : cNat (subprod s (idx g) (idx h)) = col := hpair₁ g h hgh
    dsimp only [cNat] at hc
    split_ifs at hc with hmem'
    · exact hc
    · exact absurd hmem hmem'
  let l : ℕ := idx (Fin.last (m' + 1)) - 1
  have h0_lt_last : (0 : Fin (m' + 1 + 1)) < Fin.last (m' + 1) := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
  have hl_succ : l + 1 = idx (Fin.last (m' + 1)) := by
    have := hstrict h0_lt_last; dsimp only [l]; omega
  have hl_lt : l < M := by have := hbdd (Fin.last (m' + 1)); omega
  have hrow_col : ∀ g : Fin (m' + 1),
      (∀ t : Fin n, ∃ hmem : subprod s (idx g.castSucc) l * S l t ∈ Finset.Icc 1 N,
        c ⟨subprod s (idx g.castSucc) l * S l t, hmem⟩ = col) ∧
      ∃ hsum : subprod s (idx g.castSucc) l * (∑ t : Fin n, S l t) ∈ Finset.Icc 1 N,
        c ⟨subprod s (idx g.castSucc) l * (∑ t : Fin n, S l t), hsum⟩ = col := fun g ↦ by
    have hg_lt : g.castSucc < Fin.last (m' + 1) := Fin.castSucc_lt_last g
    have hg_le_l : idx g.castSucc ≤ l := by have := hstrict hg_lt; omega
    obtain ⟨col_g, ht_g, hsum_g⟩ := hmono (idx g.castSucc) l hg_le_l hl_lt
    have hcol_eq : col_g = col := by
      obtain ⟨hmem0, hc0⟩ := ht_g i0
      have hs0 : subprod s (idx g.castSucc) l * S l i0 =
          subprod s (idx g.castSucc) (idx (Fin.last (m' + 1))) := by
        rw [← hs l hl_lt, ← subprod_succ_right s hg_le_l, hl_succ]
      obtain ⟨hmem_pair, hc_pair⟩ := hsubprod_mem g.castSucc (Fin.last (m' + 1)) hg_lt
      have hsub_eq : (⟨subprod s (idx g.castSucc) l * S l i0, hmem0⟩ : Finset.Icc 1 N) =
          ⟨subprod s (idx g.castSucc) (idx (Fin.last (m' + 1))), hmem_pair⟩ := Subtype.ext hs0
      rw [hsub_eq, hc_pair] at hc0; exact hc0.symm
    subst hcol_eq; exact ⟨ht_g, hsum_g⟩
  let a : Fin n → ℕ := fun i ↦ subprod s (idx 0) l * S l i
  let xInit : Fin m' → ℕ := fun j ↦ subprod s (idx j.castSucc.castSucc) (idx j.succ.castSucc)
  let xLast : ℕ := subprod s (idx (Fin.last m').castSucc) l * ∑ i : Fin n, S l i
  let x : Fin (m' + 1) → ℕ := Fin.snoc xInit xLast
  have hs_ge_K : ∀ k < M, K ≤ s k := fun k hk ↦ by rw [hs k hk]; exact hSK k hk i0
  have hsum_eq_prod : ∑ i : Fin n, a i = ∏ j : Fin (m' + 1), x j := by
    dsimp only [a, x]
    rw [← Finset.mul_sum, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hinit_prod : ∏ j : Fin m', xInit j = subprod s (idx 0) (idx (Fin.last m').castSucc) :=
      prod_subprod_succ (fun u : Fin (m' + 1) ↦ idx u.castSucc)
        (fun u v huv ↦ hstrict.monotone (Fin.castSucc_le_castSucc_iff.mpr huv))
    rw [hinit_prod]; dsimp only [xLast]; rw [← mul_assoc]
    have hlast_le : idx (Fin.last m').castSucc ≤ l := by
      have := hstrict (Fin.castSucc_lt_last (Fin.last m')); omega
    rw [subprod_mul_subprod s (hstrict.monotone (Fin.zero_le _)) hlast_le]
  have hall : ∀ z ∈ generalSumEqProdSet a x, ∃ hz : z ∈ Finset.Icc 1 N, c ⟨z, hz⟩ = col := by
    intro z hz
    rw [mem_generalSumEqProdSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ | rfl
    · exact (hrow_col 0).1 i
    · dsimp only [a]; rw [← Finset.mul_sum]; exact (hrow_col 0).2
    · refine Fin.lastCases (by dsimp only [x]; rw [Fin.snoc_last]; exact (hrow_col (Fin.last m')).2)
        (fun j₀ ↦ ?_) j
      dsimp only [x]; rw [Fin.snoc_castSucc]
      exact hsubprod_mem j₀.castSucc.castSucc j₀.succ.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
    · rw [← hsum_eq_prod]; dsimp only [a]; rw [← Finset.mul_sum]; exact (hrow_col 0).2
  refine ⟨col, a, x, fun i ↦ ?_, fun j ↦ ?_, hsum_eq_prod, fun z hz ↦ (hall z hz).choose,
    fun z hz ↦ (hall z hz).choose_spec⟩
  · have hsp : 1 ≤ subprod s (idx 0) l :=
      subprod_pos fun k hk ↦ le_trans hK (hs_ge_K k (by rw [Finset.mem_Ico] at hk; omega))
    calc K = 1 * K := (one_mul K).symm
      _ ≤ subprod s (idx 0) l * S l i := Nat.mul_le_mul hsp (hSK l hl_lt i)
  · refine Fin.lastCases ?_ ?_ j
    · dsimp only [x]; rw [Fin.snoc_last]
      have hsp : 1 ≤ subprod s (idx (Fin.last m').castSucc) l :=
        subprod_pos fun k hk ↦ le_trans hK (hs_ge_K k (by rw [Finset.mem_Ico] at hk; omega))
      have hsumK : K ≤ ∑ i : Fin n, S l i :=
        le_trans (hSK l hl_lt i0)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))
      calc K = 1 * K := (one_mul K).symm
        _ ≤ xLast := Nat.mul_le_mul hsp hsumK
    · intro j₀
      dsimp only [x]; rw [Fin.snoc_castSucc]
      have hjlt : idx j₀.castSucc.castSucc < idx j₀.succ.castSucc :=
        hstrict (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
      have hhM : idx j₀.succ.castSucc < M := hbdd _
      exact le_subprod_of_lt hjlt hK fun k hk ↦ hs_ge_K k (by rw [Finset.mem_Ico] at hk; omega)

/-- General `(m, n)` monochromatic sum-equals-product upper bound: for `1 ≤ m` and `1 ≤ n`, every
`r`-coloring of `{1, ..., R(n + 1; r ^ R(m + 1; r)) ^ R(m + 1; r)}` admits a monochromatic
configuration `{a_i, ∑ i, a_i, x_j, ∏ j, x_j}` with `∑ i, a_i = ∏ j, x_j`. -/
theorem exists_mono_general_sum_eq_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (c : Finset.Icc 1
      (cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r) ^
        cliqueRamseySymm (m + 1) r) → Fin r) :
    HasMonoGeneralSumEqProd
      (cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r) ^
        cliqueRamseySymm (m + 1) r) c m n := by
  rw [hasMonoGeneralSumEqProd_iff]
  let c₁ : Finset.Icc 1
      ((1 * cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r)) ^
        cliqueRamseySymm (m + 1) r) → Fin r :=
    fun u ↦ c ⟨u.1, by simpa only [one_mul] using u.2⟩
  obtain ⟨col, a, x, _, _, heq, hsub, hcol⟩ :=
    exists_mono_general_sum_eq_prod_ge le_rfl hm hn r c₁
  exact ⟨col, a, x, heq, fun z hz ↦ by simpa only [one_mul] using hsub hz, fun z hz ↦ hcol z hz⟩

/-! ### 3. Attainment, Threshold Equivalence, and Exponential Tower Upper Bounds -/

private lemma sumEqProdSet_subset_generalSumEqProdSet (a x : Fin 2 → ℕ) :
    sumEqProdSet (a 0) (a 1) (x 0) (x 1) ⊆ generalSumEqProdSet a x := by
  intro z hz
  rw [mem_sumEqProdSet_iff] at hz
  rw [mem_generalSumEqProdSet_iff, Fin.sum_univ_two, Fin.prod_univ_two]
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Explicit Ramsey upper bound for non-unit sum-equals-product configurations (`2 ≤ x, y`):
every `r`-coloring of `{1, ..., (2 * R(3; r ^ R(3; r))) ^ R(3; r)}` satisfies
`HasMonoSumEqProd`. -/
theorem isSumEqProdRamsey_two_mul_ramsey_pow (r : ℕ) :
    IsSumEqProdRamsey
      ((2 * cliqueRamseySymm 3 (r ^ cliqueRamseySymm 3 r)) ^ cliqueRamseySymm 3 r) r := by
  rw [isSumEqProdRamsey_iff]; intro c; rw [hasMonoSumEqProd_iff]
  obtain ⟨col, a, x, _, hx, heq, hsub, hcol⟩ :=
    exists_mono_general_sum_eq_prod_ge (K := 2) (m := 2) (n := 2)
      (by decide) (by decide) (by decide) r c
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at heq
  exact ⟨col, a 0, a 1, x 0, x 1, hx 0, hx 1, heq,
    Finset.Subset.trans (sumEqProdSet_subset_generalSumEqProdSet a x) hsub,
    fun z hz ↦ hcol z (sumEqProdSet_subset_generalSumEqProdSet a x hz)⟩

/-- Finiteness of the sum-equals-product Ramsey threshold: for every `r`, there exists `N`
satisfying `IsSumEqProdRamsey N r`. -/
theorem exists_isSumEqProdRamsey (r : ℕ) : ∃ N : ℕ, IsSumEqProdRamsey N r :=
  ⟨_, isSumEqProdRamsey_two_mul_ramsey_pow r⟩

/-- Attainment: `sumEqProdRamsey r` satisfies `IsSumEqProdRamsey (sumEqProdRamsey r) r`. -/
theorem isSumEqProdRamsey_sumEqProdRamsey (r : ℕ) :
    IsSumEqProdRamsey (sumEqProdRamsey r) r := by
  rw [sumEqProdRamsey_def]
  exact Nat.sInf_mem (show {N : ℕ | IsSumEqProdRamsey N r}.Nonempty from exists_isSumEqProdRamsey r)

/-- `sumEqProdRamsey r` is the least integer `N` satisfying `IsSumEqProdRamsey N r`. -/
theorem isLeast_sumEqProdRamsey (r : ℕ) :
    IsLeast {N : ℕ | IsSumEqProdRamsey N r} (sumEqProdRamsey r) :=
  ⟨isSumEqProdRamsey_sumEqProdRamsey r, fun _ hN ↦ by
    rw [sumEqProdRamsey_def]; exact Nat.sInf_le hN⟩

/-- Threshold characterization of `sumEqProdRamsey r`. -/
@[simp, grind =]
theorem sumEqProdRamsey_le_iff {r N : ℕ} :
    sumEqProdRamsey r ≤ N ↔ IsSumEqProdRamsey N r :=
  ⟨fun h ↦ (isSumEqProdRamsey_sumEqProdRamsey r).mono h, fun h ↦ by
    rw [sumEqProdRamsey_def]; exact Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `sumEqProdRamsey r`. -/
theorem lt_sumEqProdRamsey_iff {r N : ℕ} :
    N < sumEqProdRamsey r ↔ ¬ IsSumEqProdRamsey N r := by
  rw [← not_le, sumEqProdRamsey_le_iff]

/-- Explicit Ramsey upper bound for unrestricted sum-equals-product configurations (`1 ≤ x, y`):
every `r`-coloring of `{1, ..., R(3; r ^ R(3; r)) ^ R(3; r)}` satisfies
`HasMonoSumEqProdUnrestricted`. -/
theorem isSumEqProdUnrestrictedRamsey_ramsey_pow (r : ℕ) :
    IsSumEqProdUnrestrictedRamsey
      (cliqueRamseySymm 3 (r ^ cliqueRamseySymm 3 r) ^ cliqueRamseySymm 3 r) r := by
  rw [isSumEqProdUnrestrictedRamsey_iff]; intro c; rw [hasMonoSumEqProdUnrestricted_iff]
  have hgen := exists_mono_general_sum_eq_prod (m := 2) (n := 2) (by decide) (by decide) r c
  rw [hasMonoGeneralSumEqProd_iff] at hgen
  obtain ⟨col, a, x, heq, hsub, hcol⟩ := hgen
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at heq
  exact ⟨col, a 0, a 1, x 0, x 1, heq,
    Finset.Subset.trans (sumEqProdSet_subset_generalSumEqProdSet a x) hsub,
    fun z hz ↦ hcol z (sumEqProdSet_subset_generalSumEqProdSet a x hz)⟩

/-- Finiteness of the unrestricted sum-equals-product Ramsey threshold. -/
theorem exists_isSumEqProdUnrestrictedRamsey (r : ℕ) :
    ∃ N : ℕ, IsSumEqProdUnrestrictedRamsey N r :=
  ⟨_, isSumEqProdUnrestrictedRamsey_ramsey_pow r⟩

/-- Attainment: `sumEqProdUnrestrictedRamsey r` satisfies
`IsSumEqProdUnrestrictedRamsey (sumEqProdUnrestrictedRamsey r) r`. -/
theorem isSumEqProdUnrestrictedRamsey_sumEqProdUnrestrictedRamsey (r : ℕ) :
    IsSumEqProdUnrestrictedRamsey (sumEqProdUnrestrictedRamsey r) r := by
  rw [sumEqProdUnrestrictedRamsey_def]
  exact Nat.sInf_mem
    (show {N : ℕ | IsSumEqProdUnrestrictedRamsey N r}.Nonempty from
      exists_isSumEqProdUnrestrictedRamsey r)

/-- `sumEqProdUnrestrictedRamsey r` is the least integer `N` satisfying
`IsSumEqProdUnrestrictedRamsey N r`. -/
theorem isLeast_sumEqProdUnrestrictedRamsey (r : ℕ) :
    IsLeast {N : ℕ | IsSumEqProdUnrestrictedRamsey N r} (sumEqProdUnrestrictedRamsey r) :=
  ⟨isSumEqProdUnrestrictedRamsey_sumEqProdUnrestrictedRamsey r, fun _ hN ↦ by
    rw [sumEqProdUnrestrictedRamsey_def]; exact Nat.sInf_le hN⟩

/-- Threshold characterization of `sumEqProdUnrestrictedRamsey r`. -/
@[simp, grind =]
theorem sumEqProdUnrestrictedRamsey_le_iff {r N : ℕ} :
    sumEqProdUnrestrictedRamsey r ≤ N ↔ IsSumEqProdUnrestrictedRamsey N r :=
  ⟨fun h ↦ (isSumEqProdUnrestrictedRamsey_sumEqProdUnrestrictedRamsey r).mono h, fun h ↦ by
    rw [sumEqProdUnrestrictedRamsey_def]; exact Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `sumEqProdUnrestrictedRamsey r`. -/
theorem lt_sumEqProdUnrestrictedRamsey_iff {r N : ℕ} :
    N < sumEqProdUnrestrictedRamsey r ↔ ¬ IsSumEqProdUnrestrictedRamsey N r := by
  rw [← not_le, sumEqProdUnrestrictedRamsey_le_iff]

/-- The unrestricted Ramsey threshold is bounded above by the non-unit threshold `sumEqProdRamsey`
for every `r : ℕ`. -/
theorem sumEqProdUnrestrictedRamsey_le_sumEqProdRamsey (r : ℕ) :
    sumEqProdUnrestrictedRamsey r ≤ sumEqProdRamsey r :=
  sumEqProdUnrestrictedRamsey_le_iff.mpr (isSumEqProdRamsey_sumEqProdRamsey r).to_unrestricted

private lemma four_mul_le_pow_two_mul {r : ℕ} (hr : 2 ≤ r) : 4 * r ≤ r ^ (2 * r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hmono : 4 * (2 + d) ≤ (2 + d + 1) ^ (2 * (2 + d)) :=
      le_trans (ih (by omega)) (Nat.pow_le_pow_left (by omega) _)
    have hsq : 2 ≤ (2 + d + 1) ^ 2 :=
      le_trans (by decide : 2 ≤ 3 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    rw [show 2 * (2 + d + 1) = 2 * (2 + d) + 2 by omega, pow_add]
    have hmul := Nat.mul_le_mul hmono hsq
    omega

/-- Height-four exponential tower bound on the dilated triangle-Ramsey expression: for every
`2 ≤ r`, `(2 * R(3; r ^ R(3; r))) ^ R(3; r) < r ^ (r ^ (r ^ (3 * r)))`. -/
theorem two_mul_ramsey_pow_lt_tower {r : ℕ} (hr : 2 ≤ r) :
    (2 * cliqueRamseySymm 3 (r ^ cliqueRamseySymm 3 r)) ^ cliqueRamseySymm 3 r <
      r ^ (r ^ (r ^ (3 * r))) := by
  let M := cliqueRamseySymm 3 r
  have hM6 : 6 ≤ M := by
    calc 6 = cliqueRamseySymm 3 2 := cliqueRamseySymm_three_two.symm
      _ ≤ M := cliqueRamseySymm_mono_right 3 (by decide) hr
  have hrM2 : 2 ≤ r ^ M := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ r ^ 1 := Nat.pow_le_pow_left hr 1
      _ ≤ r ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_le : M ≤ r ^ (2 * r) := cliqueRamseySymm_three_le_pow_two_mul hr
  have hrM_le : r ^ M ≤ r ^ (r ^ (2 * r)) := Nat.pow_le_pow_right (by omega) hM_le
  have hRM_le : cliqueRamseySymm 3 (r ^ M) ≤ r ^ (M * (2 * r ^ M)) := by
    calc cliqueRamseySymm 3 (r ^ M)
        ≤ (r ^ M) ^ (2 * r ^ M) := cliqueRamseySymm_three_le_pow_two_mul hrM2
      _ = r ^ (M * (2 * r ^ M)) := (pow_mul r M (2 * r ^ M)).symm
  have hbase_le : 2 * cliqueRamseySymm 3 (r ^ M) ≤ r ^ (1 + M * (2 * r ^ M)) := by
    calc 2 * cliqueRamseySymm 3 (r ^ M)
        ≤ r * r ^ (M * (2 * r ^ M)) := Nat.mul_le_mul hr hRM_le
      _ = r ^ 1 * r ^ (M * (2 * r ^ M)) := by rw [pow_one]
      _ = r ^ (1 + M * (2 * r ^ M)) := (pow_add r 1 _).symm
  have hpow_le : (2 * cliqueRamseySymm 3 (r ^ M)) ^ M ≤ r ^ ((1 + M * (2 * r ^ M)) * M) := by
    calc (2 * cliqueRamseySymm 3 (r ^ M)) ^ M
        ≤ (r ^ (1 + M * (2 * r ^ M))) ^ M := Nat.pow_le_pow_left hbase_le M
      _ = r ^ ((1 + M * (2 * r ^ M)) * M) := (pow_mul r _ M).symm
  have hE_le : (1 + M * (2 * r ^ M)) * M ≤ r ^ (2 + 4 * r + r ^ (2 * r)) := by
    have h3_le : 3 ≤ r ^ 2 := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left hr 2)
    have h1_le : 1 ≤ M * r ^ M := le_trans (by decide : 1 ≤ 6 * 2) (Nat.mul_le_mul hM6 hrM2)
    have hlin : 1 + M * (2 * r ^ M) ≤ r ^ 2 * (M * r ^ M) := by
      have htri : 1 + M * (2 * r ^ M) ≤ 3 * (M * r ^ M) := by
        rw [show M * (2 * r ^ M) = 2 * (M * r ^ M) by ring]; omega
      exact le_trans htri (Nat.mul_le_mul_right _ h3_le)
    calc (1 + M * (2 * r ^ M)) * M
        ≤ r ^ 2 * (M * r ^ M) * M := Nat.mul_le_mul_right M hlin
      _ = r ^ 2 * M * M * r ^ M := by ring
      _ ≤ r ^ 2 * r ^ (2 * r) * r ^ (2 * r) * r ^ (r ^ (2 * r)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM_le) hM_le) hrM_le
      _ = r ^ (2 + 4 * r + r ^ (2 * r)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hexp_lt : 2 + 4 * r + r ^ (2 * r) < r ^ (3 * r) := by
    have h16 : 16 ≤ r ^ (2 * r) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ r ^ 4 := Nat.pow_le_pow_left hr 4
        _ ≤ r ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4r : 4 * r ≤ r ^ (2 * r) := four_mul_le_pow_two_mul hr
    have hrr : 4 ≤ r ^ r :=
      le_trans (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hr 2))
        (Nat.pow_le_pow_right (by omega) hr)
    have h3r : 4 * r ^ (2 * r) ≤ r ^ (3 * r) := by
      calc 4 * r ^ (2 * r) ≤ r ^ r * r ^ (2 * r) := Nat.mul_le_mul_right _ hrr
        _ = r ^ (r + 2 * r) := (pow_add r r (2 * r)).symm
        _ = r ^ (3 * r) := by congr 1; omega
    omega
  have hE_lt : (1 + M * (2 * r ^ M)) * M < r ^ (r ^ (3 * r)) :=
    lt_of_le_of_lt hE_le (Nat.pow_lt_pow_right (by omega) hexp_lt)
  exact lt_of_le_of_lt hpow_le (Nat.pow_lt_pow_right (by omega) hE_lt)

/-- Exponential tower upper bound `sumEqProdRamsey r < r ^ (r ^ (r ^ (3 * r)))` for all `2 ≤ r`. -/
theorem sumEqProdRamsey_lt_tower {r : ℕ} (hr : 2 ≤ r) :
    sumEqProdRamsey r < r ^ (r ^ (r ^ (3 * r))) :=
  lt_of_le_of_lt
    (sumEqProdRamsey_le_iff.mpr (isSumEqProdRamsey_two_mul_ramsey_pow r))
    (two_mul_ramsey_pow_lt_tower hr)

/-- Exponential tower upper bound `sumEqProdUnrestrictedRamsey r < r ^ (r ^ (r ^ (3 * r)))` for all
`2 ≤ r`. -/
theorem sumEqProdUnrestrictedRamsey_lt_tower {r : ℕ} (hr : 2 ≤ r) :
    sumEqProdUnrestrictedRamsey r < r ^ (r ^ (r ^ (3 * r))) :=
  lt_of_le_of_lt
    (sumEqProdUnrestrictedRamsey_le_sumEqProdRamsey r)
    (sumEqProdRamsey_lt_tower hr)

end Papers.arxiv_2408_11591
