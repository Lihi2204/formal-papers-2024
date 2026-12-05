module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Folding
public import PaperLib.Algebra.ContinuedFractions.SymmetricFolding
public import Papers.arxiv_2412_17930.EndPositions

/-!
# Continued Fractions of Kempner-Type Paperfolding Numbers

Formalizes the continued-fraction folding lemma and the finite and infinite simple continued
fractions of Kempner-type numbers `α(ε₂, …, εₙ)` and `α(ε₂, ε₃, …)` in terms of paperfolding
run lengths (`arXiv:2412.17930`, `arxiv2.tex`, Section 5):

1. **Continued-fraction folding lemma** (Lemma 12, `arxiv2.tex:803-809`):
   `cf_folding_lemma`, `cf_folding_lemma_real`, `cf_folding_lemma_convergent`, and
   `cf_folding_lemma_rat` for odd-length continued fractions `[0; a₁, …, aₜ]`, together with
   `not_cf_folding_lemma_singleton_one_neg_one` illustrating the totalized `0⁻¹ = 0` boundary at
   `t = 1, a₁ = 1, ε = -1`.
2. **Kempner-type sums, unfolding encodings, and continued-fraction digits**: `kempnerFinite`,
   `kempnerFiniteRat`, `kempnerInf` (with `summable_kempnerTerm` and `tendsto_kempnerFinite`),
   finite and infinite unfolding encodings `kempnerUnfoldingList` and `kempnerUnfoldingSeq`,
   last-entry increment `incLast`, and the corresponding continued-fraction lists `kempnerCFList`
   and infinite partial quotient sequence `kempnerCFSeq`.
3. **Continued-fraction expansion, irrationality, and uncountability**
   (Theorem 11, `arxiv2.tex:771-789`): exact continuant
   `GenContFract.continuant (kempnerCFList ε n) = 2 ^ (2 ^ n)` (`continuant_kempnerCFList`),
   finite identity `kempnerFinite ε n = GenContFract.finEvalList 0 (kempnerCFList ε n)`
   (`kempnerFinite_eq_finEvalList`), canonical rational simple continued fraction
   `GenContFract.regularCF (kempnerFiniteRat ε n) = 0 :: (kempnerCFList ε n).map Nat.cast`
   (`regularCF_kempnerFiniteRat`), infinite limit identity `kempnerInf_eq_infEvalInt`, canonical
   partial quotients `cfDigit_kempnerInf` and Mathlib bridge `cfPartQuotNat_kempnerInf` (via
   `Dynamics.cfPartQuotNat`), irrationality `irrational_kempnerInf`, injectivity and
   uncountability (`kempnerInf_eq_iff`, `uncountable_kempnerInf`), the explicit length-`5`
   worked example `kempner_example_5`, and the regular paperfolding specialization
   (`regular_kempnerInf_eq`, `cfPartQuotNat_regular_kempnerInf`).

## Main declarations

- `cf_folding_lemma`, `cf_folding_lemma_real`, `cf_folding_lemma_convergent`,
  `cf_folding_lemma_rat`, `not_cf_folding_lemma_singleton_one_neg_one`.
- `kempnerFinite`, `kempnerFiniteRat`, `kempnerInf`, `summable_kempnerTerm`,
  `tendsto_kempnerFinite`.
- `kempnerUnfoldingList`, `kempnerUnfoldingSeq`, `incLast`, `kempnerCFList`, `kempnerCFSeq`.
- `continuant_kempnerCFList`, `kempnerFinite_eq_finEvalList`, `regularCF_kempnerFiniteRat`,
  `kempnerInf_eq_infEvalInt`, `cfDigit_kempnerInf`, `cfPartQuotNat_kempnerInf`,
  `irrational_kempnerInf`, `kempnerInf_eq_iff`, `uncountable_kempnerInf`, `kempner_example_5`,
  `regular_kempnerInf_eq`, `cfPartQuotNat_regular_kempnerInf`.

## Source correspondence

Corresponds to `arxiv2.tex`, Section 5 (`arXiv:2412.17930v2`,
`arxiv2.tex:763-862`):
- Regular paperfolding specialization (`arxiv2.tex:765-768`): `regular_kempnerInf_eq`,
  `cfPartQuotNat_regular_kempnerInf`.
- Lemma 12 (`\label{lem1}`, `arxiv2.tex:803-809`): `cf_folding_lemma`, `cf_folding_lemma_real`,
  `cf_folding_lemma_convergent`, `cf_folding_lemma_rat`,
  `not_cf_folding_lemma_singleton_one_neg_one`.
- Theorem 11 (`\label{bba}`, `arxiv2.tex:771-789`, `817-861`): `kempnerFinite`,
  `kempnerFiniteRat`, `kempnerInf`, `kempnerCFList`, `kempnerCFSeq`, `continuant_kempnerCFList`,
  `kempnerFinite_eq_finEvalList`, `regularCF_kempnerFiniteRat`, `kempnerInf_eq_infEvalInt`,
  `cfDigit_kempnerInf`, `cfPartQuotNat_kempnerInf`, `irrational_kempnerInf`, `kempnerInf_eq_iff`,
  `uncountable_kempnerInf`.
- Worked example (`arxiv2.tex:797-800`): `kempner_example_5`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2412_17930

section FoldingLemma

/-- Continued-fraction folding identity for odd-length integer simple continued fractions
`[0; u, x]`: if every entry of `u` is at least `1`, `u.length` is even, `1 ≤ x`, `ε ∈ {-1, 1}`,
and `u = [] → (x : ℤ) + ε ≠ 0`, then
`[0; u, x - ε, x + ε, u^rev] = [0; u, x] + ε / K(u ++ [x])^2`. -/
theorem cf_folding_lemma {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) (he : Even u.length)
    {x : ℕ} (hx : 1 ≤ x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hne : u = [] → (x : ℤ) + ε ≠ 0) :
    GenContFract.finEvalList 0
        (u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse) =
      GenContFract.finEvalList 0 (u ++ [x]) +
        (ε : ℝ) / ((GenContFract.continuant (u ++ [x]) : ℕ) : ℝ) ^ 2 :=
  GenContFract.finEvalList_folding_of_even 0 hu he hx hε hne

/-- Real-valued continued-fraction folding identity for `GenContFract.finEvalTail` on even-length
strictly positive prefixes `u`, `1 ≤ x`, `ε ∈ {-1, 1}`, and `u = [] → x + ε ≠ 0`. -/
theorem cf_folding_lemma_real {u : List ℝ} (hu : ∀ b ∈ u, 0 < b) (he : Even u.length)
    {x ε : ℝ} (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1) (hne : u = [] → x + ε ≠ 0) :
    GenContFract.finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      GenContFract.finEvalTail (u ++ [x]) + ε / GenContFract.continuant (u ++ [x]) ^ 2 :=
  GenContFract.finEvalTail_folding_of_even hu he hx hε hne

private lemma finEvalList_zero_append_singleton_eq_div {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b)
    {x : ℕ} (hx : 1 ≤ x) :
    ∃ P : ℕ,
      Nat.Coprime P (GenContFract.continuant (u ++ [x])) ∧
      GenContFract.finEvalList 0 (u ++ [x]) =
        (P : ℝ) / ((GenContFract.continuant (u ++ [x]) : ℕ) : ℝ) ∧
      GenContFract.continuantMatrix (u.map (Nat.cast : ℕ → ℤ) ++ [(x : ℤ)]) 1 0 = (P : ℤ) := by
  have hux : ∀ b ∈ u ++ [x], 1 ≤ b := fun b hb ↦ by
    rcases List.mem_append.mp hb with hbu | hbx
    · exact hu b hbu
    · rw [List.mem_singleton.mp hbx]
      exact hx
  have hcons : ∃ a w, u ++ [x] = a :: w := by
    cases u with
    | nil => exact ⟨x, [], rfl⟩
    | cons a u' => exact ⟨a, u' ++ [x], rfl⟩
  obtain ⟨a, w, haw⟩ := hcons
  have hcastZ : ∀ v : List ℕ, ((GenContFract.continuant v : ℕ) : ℤ) =
      GenContFract.continuant (v.map (Nat.cast : ℕ → ℤ)) := fun v ↦ by
    simpa [Function.comp_def] using GenContFract.map_continuant (Nat.castRingHom ℤ) v
  have hcastR : ∀ v : List ℕ, ((GenContFract.continuant v : ℕ) : ℝ) =
      GenContFract.continuant (v.map (Nat.cast : ℕ → ℝ)) := fun v ↦ by
    simpa [Function.comp_def] using GenContFract.map_continuant (Nat.castRingHom ℝ) v
  refine ⟨GenContFract.continuant w, ?_, ?_, ?_⟩
  · set P := GenContFract.continuant w
    set Q := GenContFract.continuant (u ++ [x])
    have hc : IsCoprime ((Q : ℕ) : ℤ) ((P : ℕ) : ℤ) := by
      rw [hcastZ (u ++ [x]), hcastZ w, haw, List.map_cons]
      exact GenContFract.isCoprime_continuant_cons (a : ℤ) (w.map (Nat.cast : ℕ → ℤ))
    obtain ⟨r, s, hrs⟩ := hc
    set d := P.gcd Q
    have hdP : (d : ℤ) ∣ (P : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left P Q)
    have hdQ : (d : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right P Q)
    have hd1 : (d : ℤ) ∣ 1 :=
      hrs ▸ dvd_add (dvd_mul_of_dvd_right hdQ r) (dvd_mul_of_dvd_right hdP s)
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1))
  · rw [GenContFract.finEvalList_eq_div_continuant 0 hux, ← hcastR (u ++ [x]), haw,
      List.map_cons, GenContFract.continuant_cons_cons, Int.cast_zero, zero_mul, zero_add,
      ← hcastR w]
  · have hmap : u.map (Nat.cast : ℕ → ℤ) ++ [(x : ℤ)] = (u ++ [x]).map (Nat.cast : ℕ → ℤ) := by
      rw [List.map_append, List.map_singleton]
    rw [hmap, haw, List.map_cons, GenContFract.continuantMatrix_one_zero, ← hcastZ w]

/-- Convergent-matrix ratio form of the continued-fraction folding identity, holding
unconditionally for every even-length positive prefix `u`, `1 ≤ x`, and `ε ∈ {-1, 1}`:
the folded transfer matrix `M = continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse)` over `ℤ`
has denominator `M 0 0 = K(u ++ [x])^2` and ratio
`M 1 0 / M 0 0 = [0; u, x] + ε / K(u ++ [x])^2`. -/
theorem cf_folding_lemma_convergent {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) (he : Even u.length)
    {x : ℕ} (hx : 1 ≤ x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    let l : List ℤ :=
      u.map Nat.cast ++ [(x : ℤ) - ε, (x : ℤ) + ε] ++ (u.map Nat.cast).reverse
    GenContFract.continuantMatrix l 0 0 =
        ((GenContFract.continuant (u ++ [x]) : ℕ) : ℤ) ^ 2 ∧
      ((GenContFract.continuantMatrix l 1 0 : ℤ) : ℝ) /
          ((GenContFract.continuantMatrix l 0 0 : ℤ) : ℝ) =
        GenContFract.finEvalList 0 (u ++ [x]) +
          (ε : ℝ) / ((GenContFract.continuant (u ++ [x]) : ℕ) : ℝ) ^ 2 := by
  intro l
  obtain ⟨P, _, heval, hm10_base⟩ := finEvalList_zero_append_singleton_eq_div hu hx
  set Q := GenContFract.continuant (u ++ [x])
  have hux : ∀ b ∈ u ++ [x], 1 ≤ b := fun b hb ↦ by
    rcases List.mem_append.mp hb with hbu | hbx
    · exact hu b hbu
    · rw [List.mem_singleton.mp hbx]
      exact hx
  have hQ1 : 1 ≤ Q := GenContFract.one_le_continuant (R := ℕ) hux
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hQ_Z : GenContFract.continuant (u.map (Nat.cast : ℕ → ℤ) ++ [(x : ℤ)]) = (Q : ℤ) := by
    rw [← List.map_singleton (f := (Nat.cast : ℕ → ℤ)), ← List.map_append]
    simpa [Function.comp_def, Q] using
      (GenContFract.map_continuant (Nat.castRingHom ℤ) (u ++ [x])).symm
  have hm00 : GenContFract.continuantMatrix l 0 0 = (Q : ℤ) ^ 2 := by
    rw [GenContFract.continuantMatrix_folding_zero_zero (u.map Nat.cast) hε2, hQ_Z]
  have hm10 : GenContFract.continuantMatrix l 1 0 = (Q : ℤ) * (P : ℤ) + ε := by
    rw [GenContFract.continuantMatrix_folding_one_zero (u.map Nat.cast) hε2, hQ_Z, hm10_base,
      List.length_map, he.neg_one_pow, one_mul]
  refine ⟨hm00, ?_⟩
  rw [hm10, hm00, heval]
  push_cast
  field_simp [hQ_ne]

/-- Reduced-fraction form of the continued-fraction folding identity: if `p` and `q` are
coprime natural numbers with `0 < q` and `(p : ℝ) / q = [0; u, x]` for an even-length list `u`
of positive partial quotients, `1 ≤ x`, `ε ∈ {-1, 1}`, and `u = [] → (x : ℤ) + ε ≠ 0`
(automatic whenever `2 ≤ x` or `u ≠ []`), then `q = GenContFract.continuant (u ++ [x])` and
`(p : ℝ) / q + ε / q^2 = [0; u, x - ε, x + ε, u^rev]`. -/
theorem cf_folding_lemma_rat {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) (he : Even u.length)
    {x : ℕ} (hx : 1 ≤ x) {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hpq : (p : ℝ) / (q : ℝ) = GenContFract.finEvalList 0 (u ++ [x]))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hne : u = [] → (x : ℤ) + ε ≠ 0) :
    q = GenContFract.continuant (u ++ [x]) ∧
      (p : ℝ) / (q : ℝ) + (ε : ℝ) / (q : ℝ) ^ 2 =
        GenContFract.finEvalList 0
          (u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse) := by
  obtain ⟨P, hcopPQ, heval, _⟩ := finEvalList_zero_append_singleton_eq_div hu hx
  set Q := GenContFract.continuant (u ++ [x])
  have hux : ∀ b ∈ u ++ [x], 1 ≤ b := fun b hb ↦ by
    rcases List.mem_append.mp hb with hbu | hbx
    · exact hu b hbu
    · rw [List.mem_singleton.mp hbx]
      exact hx
  have hQ1 : 1 ≤ Q := GenContFract.one_le_continuant (R := ℕ) hux
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (p : ℝ) / (q : ℝ) = (P : ℝ) / (Q : ℝ) := hpq.trans heval
  have hmul_real : (p : ℝ) * (Q : ℝ) = (P : ℝ) * (q : ℝ) :=
    (div_eq_div_iff hq_ne hQ_ne).mp hdiv
  have hmul : p * Q = P * q := by exact_mod_cast hmul_real
  have hq_dvd_Q : q ∣ Q :=
    hcop.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left q P)
  have hQ_dvd_q : Q ∣ q :=
    hcopPQ.symm.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_left Q p)
  have hqQ : q = Q := Nat.dvd_antisymm hq_dvd_Q hQ_dvd_q
  refine ⟨hqQ, ?_⟩
  rw [hpq, hqQ, ← cf_folding_lemma hu he hx hε hne]

/-- Counterexample showing sharpness of the singleton guard `u = [] → (x : ℤ) + ε ≠ 0`:
for `t = 1`, `a₁ = 1`, `ε = -1`, the folded expression `[0; 2, 0] = 1 / 2` disagrees with
`[0; 1] + (-1) / K([1])^2 = 0`. -/
theorem not_cf_folding_lemma_singleton_one_neg_one :
    GenContFract.finEvalList 0
        (([] : List ℕ) ++ [((1 : ℤ) - (-1)).toNat, ((1 : ℤ) + (-1)).toNat] ++
          ([] : List ℕ).reverse) ≠
      GenContFract.finEvalList 0 (([] : List ℕ) ++ [1]) +
        ((-1 : ℤ) : ℝ) / ((GenContFract.continuant (([] : List ℕ) ++ [1]) : ℕ) : ℝ) ^ 2 := by
  norm_num [GenContFract.finEvalList_cons, GenContFract.finEvalList_nil,
    GenContFract.continuant_singleton]

end FoldingLemma

section KempnerDefinitions

/-- Finite Kempner-type paperfolding sum
`α(ε₂, …, εₙ) = 1 / 2 + 1 / 4 + ∑_{i=2}^n εᵢ · 2^(-2^i)`. -/
noncomputable def kempnerFinite (ε : ℕ → ℤ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 4 : ℝ) +
    ∑ i ∈ Finset.Icc 2 n, (ε i : ℝ) * (2 : ℝ) ^ (-(2 ^ i : ℤ))

lemma kempnerFinite_def (ε : ℕ → ℤ) (n : ℕ) :
    kempnerFinite ε n =
      (1 / 2 : ℝ) + (1 / 4 : ℝ) +
        ∑ i ∈ Finset.Icc 2 n, (ε i : ℝ) * (2 : ℝ) ^ (-(2 ^ i : ℤ)) := rfl

/-- Exact rational finite Kempner-type paperfolding sum
`α_ℚ(ε₂, …, εₙ) = 1 / 2 + 1 / 4 + ∑_{i=2}^n εᵢ · 2^(-2^i)`. -/
def kempnerFiniteRat (ε : ℕ → ℤ) (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) + (1 / 4 : ℚ) +
    ∑ i ∈ Finset.Icc 2 n, (ε i : ℚ) * (2 : ℚ) ^ (-(2 ^ i : ℤ))

lemma kempnerFiniteRat_def (ε : ℕ → ℤ) (n : ℕ) :
    kempnerFiniteRat ε n =
      (1 / 2 : ℚ) + (1 / 4 : ℚ) +
        ∑ i ∈ Finset.Icc 2 n, (ε i : ℚ) * (2 : ℚ) ^ (-(2 ^ i : ℤ)) := rfl

@[simp] lemma cast_kempnerFiniteRat (ε : ℕ → ℤ) (n : ℕ) :
    ((kempnerFiniteRat ε n : ℚ) : ℝ) = kempnerFinite ε n := by
  rw [kempnerFiniteRat_def, kempnerFinite_def]
  push_cast
  rfl

@[simp, grind =] lemma kempnerFinite_two (ε : ℕ → ℤ) :
    kempnerFinite ε 2 = (1 / 2 : ℝ) + (1 / 4 : ℝ) + (ε 2 : ℝ) / 16 := by
  rw [kempnerFinite_def, Finset.Icc_self, Finset.sum_singleton]
  norm_num [div_eq_mul_inv]

lemma kempnerFinite_succ (ε : ℕ → ℤ) {n : ℕ} (hn : 2 ≤ n) :
    kempnerFinite ε (n + 1) =
      kempnerFinite ε n + (ε (n + 1) : ℝ) * (2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ)) := by
  rw [kempnerFinite_def, kempnerFinite_def]
  have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
  rw [hIcc, Finset.sum_insert hnot]
  ring

/-- Infinite Kempner-type paperfolding series
`α(ε₂, ε₃, …) = 1 / 2 + 1 / 4 + ∑_{i=2}^∞ εᵢ · 2^(-2^i)`. -/
noncomputable def kempnerInf (ε : ℕ → ℤ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 4 : ℝ) +
    ∑' i : ℕ, (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ))

lemma kempnerInf_def (ε : ℕ → ℤ) :
    kempnerInf ε =
      (1 / 2 : ℝ) + (1 / 4 : ℝ) +
        ∑' i : ℕ, (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)) := rfl

/-- Summability of the Kempner-type series terms `ε(i + 2) · 2^(-2^(i + 2))` for `ε ∈ {-1, 1}`. -/
theorem summable_kempnerTerm {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) :
    Summable fun i : ℕ ↦ (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)) := by
  have hgeom : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.of_norm_bounded fun i ↦ ?_
  have hsign : |(ε (i + 2) : ℝ)| = 1 := by
    rcases hε (i + 2) (by omega) with h | h <;> simp [h]
  have hle : i ≤ 2 ^ (i + 2) := by
    calc i ≤ 2 ^ i := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Real.norm_eq_abs, abs_mul, hsign, one_mul, abs_of_pos (by positivity)]
  rw [show (-(2 ^ (i + 2) : ℤ)) = -((2 ^ (i + 2) : ℕ) : ℤ) by push_cast; rfl,
    zpow_neg, zpow_natCast, ← inv_pow, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

/-- The finite Kempner-type sums `kempnerFinite ε n` converge to `kempnerInf ε` as `n → ∞`. -/
theorem tendsto_kempnerFinite {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) :
    Tendsto (kempnerFinite ε) atTop (𝓝 (kempnerInf ε)) := by
  have hsum : Tendsto
      (fun m ↦ ∑ i ∈ Finset.range m, (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)))
      atTop (𝓝 (∑' i : ℕ, (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)))) :=
    (summable_kempnerTerm hε).hasSum.tendsto_sum_nat
  have hshift : Tendsto
      (fun n ↦ ∑ i ∈ Finset.Icc 2 n, (ε i : ℝ) * (2 : ℝ) ^ (-(2 ^ i : ℤ)))
      atTop (𝓝 (∑' i : ℕ, (ε (i + 2) : ℝ) * (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)))) := by
    have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    refine (hsum.comp hsub).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    have himg : Finset.Icc 2 n =
        (Finset.range (n - 1)).map ⟨(· + 2), add_left_injective 2⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h2, hn'⟩
        exact ⟨x - 2, by omega, by omega⟩
      · rintro ⟨y, hy, hyx⟩
        omega
    rw [himg, Finset.sum_map]
    rfl
  rw [kempnerInf_def]
  exact (hshift.const_add ((1 / 2 : ℝ) + (1 / 4 : ℝ))).congr
    (fun n ↦ (kempnerFinite_def ε n).symm)

/-- Finite unfolding instruction list `[1, ε₂, …, εₙ]` of length `n` (`n ≥ 1`). -/
def kempnerUnfoldingList (ε : ℕ → ℤ) (n : ℕ) : List ℤ :=
  1 :: (List.range (n - 1)).map (fun i ↦ ε (i + 2))

lemma kempnerUnfoldingList_def (ε : ℕ → ℤ) (n : ℕ) :
    kempnerUnfoldingList ε n = 1 :: (List.range (n - 1)).map (fun i ↦ ε (i + 2)) := rfl

@[simp, grind =] lemma length_kempnerUnfoldingList (ε : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (kempnerUnfoldingList ε n).length = n := by
  rw [kempnerUnfoldingList_def, List.length_cons, List.length_map, List.length_range]
  omega

@[simp, grind =] lemma kempnerUnfoldingList_two (ε : ℕ → ℤ) :
    kempnerUnfoldingList ε 2 = [1, ε 2] := rfl

lemma kempnerUnfoldingList_succ (ε : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    kempnerUnfoldingList ε (n + 1) = kempnerUnfoldingList ε n ++ [ε (n + 1)] := by
  rw [kempnerUnfoldingList_def, kempnerUnfoldingList_def,
    show n + 1 - 1 = (n - 1) + 1 by omega, List.range_succ, List.map_append,
    List.map_singleton, List.cons_append, show n - 1 + 2 = n + 1 by omega]

lemma isUnfoldingList_kempnerUnfoldingList {ε : ℕ → ℤ} {n : ℕ}
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) :
    IsUnfoldingList (kempnerUnfoldingList ε n) := by
  rw [kempnerUnfoldingList_def, isUnfoldingList_cons]
  refine ⟨Or.inl rfl, ?_⟩
  rw [isUnfoldingList_iff]
  intro a ha
  rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
  have hi_lt : i < n - 1 := List.mem_range.mp hi
  exact hε (i + 2) (by omega) (by omega)

private lemma kempnerUnfoldingList_ne_nil (ε : ℕ → ℤ) (n : ℕ) :
    kempnerUnfoldingList ε n ≠ [] := by
  rw [kempnerUnfoldingList_def]
  exact List.cons_ne_nil _ _

private lemma kempnerUnfoldingList_getElem_zero (ε : ℕ → ℤ) (n : ℕ) :
    (kempnerUnfoldingList ε n)[0]'(List.length_pos_of_ne_nil
      (kempnerUnfoldingList_ne_nil ε n)) = 1 := rfl

/-- Infinite unfolding instruction sequence `1, ε₂, ε₃, …` (`0 ↦ 1`, `k + 1 ↦ ε (k + 2)`). -/
def kempnerUnfoldingSeq (ε : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => ε (k + 2)

lemma kempnerUnfoldingSeq_def (ε : ℕ → ℤ) (k : ℕ) :
    kempnerUnfoldingSeq ε k = match k with | 0 => 1 | j + 1 => ε (j + 2) := by
  cases k <;> rfl

@[simp, grind =] lemma kempnerUnfoldingSeq_zero (ε : ℕ → ℤ) :
    kempnerUnfoldingSeq ε 0 = 1 := rfl

@[simp, grind =] lemma kempnerUnfoldingSeq_succ (ε : ℕ → ℤ) (k : ℕ) :
    kempnerUnfoldingSeq ε (k + 1) = ε (k + 2) := rfl

lemma seqPrefix_kempnerUnfoldingSeq (ε : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqPrefix (kempnerUnfoldingSeq ε) n = kempnerUnfoldingList ε n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [seqPrefix_cons, kempnerUnfoldingSeq_zero, kempnerUnfoldingList_def,
    show m + 1 - 1 = m by omega]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [length_seqPrefix] at hi
  rw [getElem_seqPrefix]
  simp [kempnerUnfoldingSeq_succ]

lemma isUnfoldingSeq_kempnerUnfoldingSeq {ε : ℕ → ℤ}
    (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) :
    IsUnfoldingSeq (kempnerUnfoldingSeq ε) := by
  rw [isUnfoldingSeq_iff]
  intro k
  cases k with
  | zero => left; rfl
  | succ j => exact hε (j + 2) (by omega)

/-- Increments the last entry of a nonempty `List ℕ` by `1`, leaving `[]` unchanged. -/
def incLast : List ℕ → List ℕ
  | [] => []
  | [x] => [x + 1]
  | x :: xs => x :: incLast xs

lemma incLast_def (l : List ℕ) :
    incLast l = match l with
      | [] => []
      | [x] => [x + 1]
      | x :: xs => x :: incLast xs := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rfl

@[simp, grind =] lemma incLast_nil : incLast [] = [] := rfl
@[simp, grind =] lemma incLast_singleton (x : ℕ) : incLast [x] = [x + 1] := rfl
@[simp, grind =] lemma incLast_cons_cons (x y : ℕ) (xs : List ℕ) :
    incLast (x :: y :: xs) = x :: incLast (y :: xs) := rfl

@[simp, grind =] lemma incLast_append_singleton (l : List ℕ) (x : ℕ) :
    incLast (l ++ [x]) = l ++ [x + 1] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest => exact congrArg (a :: ·) ih

@[simp, grind =] lemma length_incLast (l : List ℕ) : (incLast l).length = l.length := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, x, h⟩
  · rfl
  · have happ : l = u ++ [x] := by simpa [List.concat_eq_append] using h
    subst happ
    simp

private lemma mem_incLast_pos {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c) {b : ℕ}
    (hb : b ∈ incLast l) : 1 ≤ b := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, x, h⟩
  · simp at hb
  · have happ : l = u ++ [x] := by simpa [List.concat_eq_append] using h
    subst happ
    rw [incLast_append_singleton, List.mem_append, List.mem_singleton] at hb
    rcases hb with hbu | rfl
    · exact hl b (List.mem_append_left _ hbu)
    · have hx : 1 ≤ x := hl x (List.mem_append_right _ List.mem_cons_self)
      omega

/-- Finite continued-fraction partial quotients `[1, (2 * R_{1, ε₂, …, εₙ})']`, where the prime
increments the final run entry by `1`. -/
def kempnerCFList (ε : ℕ → ℤ) (n : ℕ) : List ℕ :=
  1 :: incLast ((pfRuns (kempnerUnfoldingList ε n)).map (2 * ·))

lemma kempnerCFList_def (ε : ℕ → ℤ) (n : ℕ) :
    kempnerCFList ε n = 1 :: incLast ((pfRuns (kempnerUnfoldingList ε n)).map (2 * ·)) := rfl

lemma length_kempnerCFList {ε : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) :
    (kempnerCFList ε n).length = 2 ^ (n - 1) + 1 := by
  rw [kempnerCFList_def, List.length_cons, length_incLast, List.length_map,
    length_pfRuns (isUnfoldingList_kempnerUnfoldingList hε) (kempnerUnfoldingList_ne_nil ε n),
    length_kempnerUnfoldingList ε hn]

lemma mem_kempnerCFList_pos (ε : ℕ → ℤ) (n : ℕ) {b : ℕ} (hb : b ∈ kempnerCFList ε n) :
    1 ≤ b := by
  rw [kempnerCFList_def, List.mem_cons] at hb
  rcases hb with rfl | hb'
  · exact le_rfl
  · have hpos : ∀ c ∈ (pfRuns (kempnerUnfoldingList ε n)).map (2 * ·), 1 ≤ c := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩
      rw [pfRuns_def] at hk
      have hk1 : 1 ≤ k := mem_runLengths_pos hk
      omega
    exact mem_incLast_pos hpos hb'

/-- Infinite `1`-indexed continued-fraction partial-quotient sequence `[0; 1, 2 * R₁, 2 * R₂, …]`
for `α(ε₂, ε₃, …)`, returning `0` at index `0`, `1` at index `1`, and `2 * R_{k+1}` at `k + 2`. -/
def kempnerCFSeq (ε : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * infPfRunLen (kempnerUnfoldingSeq ε) (k + 1)

lemma kempnerCFSeq_def (ε : ℕ → ℤ) (k : ℕ) :
    kempnerCFSeq ε k = match k with
      | 0 => 0
      | 1 => 1
      | j + 2 => 2 * infPfRunLen (kempnerUnfoldingSeq ε) (j + 1) := by
  rcases k with _ | _ | j <;> rfl

@[simp, grind =] lemma kempnerCFSeq_zero (ε : ℕ → ℤ) : kempnerCFSeq ε 0 = 0 := rfl
@[simp, grind =] lemma kempnerCFSeq_one (ε : ℕ → ℤ) : kempnerCFSeq ε 1 = 1 := rfl
@[simp, grind =] lemma kempnerCFSeq_add_two (ε : ℕ → ℤ) (k : ℕ) :
    kempnerCFSeq ε (k + 2) = 2 * infPfRunLen (kempnerUnfoldingSeq ε) (k + 1) := rfl

lemma one_le_kempnerCFSeq {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ kempnerCFSeq ε k := by
  rcases k with _ | _ | j
  · omega
  · simp
  · rw [kempnerCFSeq_add_two]
    have hrun := (isUnfoldingSeq_kempnerUnfoldingSeq hε).one_le_infPfRunLen (n := j + 1)
      (by omega)
    omega

end KempnerDefinitions

section KempnerContinuedFractions

private lemma pfRuns_one_one : pfRuns [1, 1] = [2, 1] := by decide
private lemma pfRuns_one_neg_one : pfRuns [1, -1] = [1, 2] := by decide

private lemma kempner_step_decomp {ε : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1)
    (he_step : ε (n + 1) = 1 ∨ ε (n + 1) = -1) :
    ∃ (v : List ℕ) (x b₁ : ℕ) (pre : List ℕ),
      (∀ b ∈ v, 1 ≤ b) ∧ Even v.length ∧ 1 ≤ x ∧ (v = [] → (x : ℤ) + ε (n + 1) ≠ 0) ∧
      kempnerCFList ε n = v ++ [x] ∧
      v ++ [((x : ℤ) - ε (n + 1)).toNat, ((x : ℤ) + ε (n + 1)).toNat] ++ v.reverse =
        pre ++ [2 * b₁, 1] ∧
      kempnerCFList ε (n + 1) = pre ++ [2 * b₁ + 1] := by
  set f := kempnerUnfoldingList ε n
  set r := pfRuns f
  have hf_uf : IsUnfoldingList f := isUnfoldingList_kempnerUnfoldingList hε
  have hf_len : f.length = n := length_kempnerUnfoldingList ε (by omega)
  have hf_ne : f ≠ [] := kempnerUnfoldingList_ne_nil ε n
  have hr_ne : r ≠ [] := pfRuns_ne_nil hf_ne
  have hr_len : r.length = 2 ^ (n - 1) := by rw [length_pfRuns hf_uf hf_ne, hf_len]
  have h2pow : 2 ≤ 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.pow_succ] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ m + 1)
  set u := r.dropLast
  set k := r.getLast hr_ne
  have hr_eq : r = u ++ [k] := (List.dropLast_append_getLast hr_ne).symm
  have hu_len : u.length = 2 ^ (n - 1) - 1 := by rw [List.length_dropLast, hr_len]
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  set b₁ := u.head hu_ne
  set u' := u.tail
  have hu_eq : u = b₁ :: u' := (List.cons_head_tail hu_ne).symm
  set v := 1 :: u.map (2 * ·)
  set x := 2 * k + 1
  set e := ε (n + 1)
  set pre := v ++ [((x : ℤ) - e).toNat, ((x : ℤ) + e).toNat] ++ (u'.map (2 * ·)).reverse
  refine ⟨v, x, b₁, pre, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact le_rfl
    · rcases List.mem_map.mp hb' with ⟨c, hc, rfl⟩
      have hc' : c ∈ r := List.dropLast_subset r hc
      dsimp only [r] at hc'
      rw [pfRuns_def] at hc'
      have hc1 : 1 ≤ c := mem_runLengths_pos hc'
      omega
  · have hv_len : v.length = 2 ^ (n - 1) := by
      simp only [v, List.length_cons, List.length_map, hu_len]
      omega
    rw [hv_len]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 1)
    rw [hm, pow_succ']
    exact even_two_mul _
  · intro hv_nil
    simp [v] at hv_nil
  · rw [kempnerCFList_def]
    change 1 :: incLast (r.map (2 * ·)) = (1 :: u.map (2 * ·)) ++ [2 * k + 1]
    rw [hr_eq, List.map_append, List.map_singleton, incLast_append_singleton, List.cons_append]
  · have hv_rev : v.reverse = (u'.map (2 * ·)).reverse ++ [2 * b₁, 1] := by
      have hu_map : u.map (2 * ·) = (2 * b₁) :: u'.map (2 * ·) := by rw [hu_eq, List.map_cons]
      simp only [v, hu_map, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hv_rev]
    simp only [pre, List.append_assoc]
  · have hpf_step := pfRuns_append_singleton_of_ge_two hf_uf (by omega) he_step
    dsimp only at hpf_step
    have hf0 : f[0]'(by omega) = 1 := kempnerUnfoldingList_getElem_zero ε n
    rw [hf0] at hpf_step
    have hmap_rev : (u.map (2 * ·)).reverse = (u'.map (2 * ·)).reverse ++ [2 * b₁] := by
      rw [hu_eq, List.map_cons, List.reverse_cons]
    have hr_dl : (pfRuns f).dropLast = u := rfl
    have hr_gl : (pfRuns f).getLast (pfRuns_ne_nil hf_ne) = k := rfl
    have hrun_next : (pfRuns (kempnerUnfoldingList ε (n + 1))).map (2 * ·) =
        (u.map (2 * ·) ++ [((x : ℤ) - e).toNat, ((x : ℤ) + e).toNat] ++
          (u'.map (2 * ·)).reverse) ++ [2 * b₁] := by
      rw [kempnerUnfoldingList_succ ε (by omega)]
      change (pfRuns (f ++ [ε (n + 1)])).map (2 * ·) = _
      rw [hpf_step, hr_dl, hr_gl]
      rcases he_step with he1 | he1
      · have hm1 : ((x : ℤ) - 1).toNat = 2 * k := by dsimp only [x]; omega
        have hp1 : ((x : ℤ) + 1).toNat = 2 * (k + 1) := by dsimp only [x]; omega
        simp only [he1, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
          hm1, hp1, hmap_rev, List.append_assoc]
      · have hm1 : ((x : ℤ) - e).toNat = 2 * (k + 1) := by rw [he1]; dsimp only [x]; omega
        have hp1 : ((x : ℤ) + e).toNat = 2 * k := by rw [he1]; dsimp only [x]; omega
        have hne1 : e ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
          hm1, hp1, hmap_rev, List.append_assoc]
    rw [kempnerCFList_def, hrun_next, incLast_append_singleton]
    simp only [pre, v, List.cons_append, List.append_assoc]

private lemma kempnerFinite_joint : ∀ {n : ℕ} {ε : ℕ → ℤ},
    2 ≤ n → (∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) →
    GenContFract.continuant (kempnerCFList ε n) = 2 ^ (2 ^ n) ∧
      kempnerFinite ε n = GenContFract.finEvalList 0 (kempnerCFList ε n) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro ε hn hε
    rcases eq_or_lt_of_le hn with h2 | hgt
    · obtain rfl : n = 1 := by omega
      have hε2 : ε 2 = 1 ∨ ε 2 = -1 := hε 2 (by omega) (by omega)
      rw [kempnerCFList_def, kempnerUnfoldingList_two, kempnerFinite_two]
      rcases hε2 with he | he <;> rw [he]
      · rw [pfRuns_one_one]
        constructor
        · norm_num [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
            GenContFract.continuant_nil]
        · norm_num [GenContFract.finEvalList_cons, GenContFract.finEvalList_nil]
      · rw [pfRuns_one_neg_one]
        constructor
        · norm_num [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
            GenContFract.continuant_nil]
        · norm_num [GenContFract.finEvalList_cons, GenContFract.finEvalList_nil]
    · have hn_ge : 2 ≤ n := by omega
      have hε_prev : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1 :=
        fun i hi1 hi2 ↦ hε i hi1 (by omega)
      have he_step : ε (n + 1) = 1 ∨ ε (n + 1) = -1 := hε (n + 1) (by omega) le_rfl
      obtain ⟨ih_K, ih_E⟩ := ih hn_ge hε_prev
      obtain ⟨v, x, b₁, pre, hv_pos, hv_even, hx_pos, hne, hCF_n, hfold_eq, hCF_succ⟩ :=
        kempner_step_decomp hn_ge hε_prev he_step
      have hK_succ : GenContFract.continuant (kempnerCFList ε (n + 1)) = 2 ^ (2 ^ (n + 1)) := by
        have hK_nat : GenContFract.continuant (kempnerCFList ε (n + 1)) =
            GenContFract.continuant
              (v ++ [((x : ℤ) - ε (n + 1)).toNat, ((x : ℤ) + ε (n + 1)).toNat] ++ v.reverse) := by
          rw [hCF_succ, ← GenContFract.continuant_append_collapse pre (2 * b₁), hfold_eq]
        have hcast : ∀ l : List ℕ, ((GenContFract.continuant l : ℕ) : ℤ) =
            GenContFract.continuant (l.map (Nat.cast : ℕ → ℤ)) := fun l ↦ by
          simpa [Function.comp_def] using GenContFract.map_continuant (Nat.castRingHom ℤ) l
        have hK_int : ((GenContFract.continuant (kempnerCFList ε (n + 1)) : ℕ) : ℤ) =
            ((GenContFract.continuant (kempnerCFList ε n) : ℕ) : ℤ) ^ 2 := by
          rw [hK_nat, hcast]
          have hm : 0 ≤ (x : ℤ) - ε (n + 1) := by
            rcases he_step with h | h <;> simp [h] <;> omega
          have hp : 0 ≤ (x : ℤ) + ε (n + 1) := by
            rcases he_step with h | h <;> simp [h] <;> omega
          have h1 : (((((x : ℤ) - ε (n + 1)).toNat : ℕ) : ℤ)) = (x : ℤ) - ε (n + 1) :=
            Int.toNat_of_nonneg hm
          have h2 : (((((x : ℤ) + ε (n + 1)).toNat : ℕ) : ℤ)) = (x : ℤ) + ε (n + 1) :=
            Int.toNat_of_nonneg hp
          have hmap : ((v ++ [((x : ℤ) - ε (n + 1)).toNat, ((x : ℤ) + ε (n + 1)).toNat] ++
              v.reverse).map (Nat.cast : ℕ → ℤ)) =
              v.map (Nat.cast : ℕ → ℤ) ++ [(x : ℤ) - ε (n + 1), (x : ℤ) + ε (n + 1)] ++
                (v.map (Nat.cast : ℕ → ℤ)).reverse := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse, h1, h2]
          have hsq : ε (n + 1) ^ 2 = 1 := by rcases he_step with h | h <;> simp [h]
          rw [hmap, GenContFract.continuant_folding (v.map (Nat.cast : ℕ → ℤ)) hsq,
            ← List.map_singleton (f := (Nat.cast : ℕ → ℤ)), ← List.map_append,
            ← hcast, ← hCF_n]
        have hK_eq : GenContFract.continuant (kempnerCFList ε (n + 1)) =
            GenContFract.continuant (kempnerCFList ε n) ^ 2 := by
          exact_mod_cast hK_int
        rw [hK_eq, ih_K, ← pow_mul, ← pow_succ]
      refine ⟨hK_succ, ?_⟩
      have hpow_real : (2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ)) =
          1 / ((GenContFract.continuant (v ++ [x]) : ℕ) : ℝ) ^ 2 := by
        rw [show (-(2 ^ (n + 1) : ℤ)) = -((2 ^ (n + 1) : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, ← hCF_n, ih_K, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
          one_div, pow_mul]
      rw [kempnerFinite_succ ε hn_ge, ih_E, hCF_n, hpow_real, mul_one_div]
      rw [← cf_folding_lemma hv_pos hv_even hx_pos he_step hne, hfold_eq,
        GenContFract.finEvalList_append_collapse, hCF_succ]

/-- For `n ≥ 2` and `εᵢ ∈ {-1, 1}` (`2 ≤ i ≤ n`), the Euler continuant of the finite Kempner
continued-fraction list `kempnerCFList ε n` equals `2 ^ (2 ^ n)`. -/
theorem continuant_kempnerCFList {ε : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) :
    GenContFract.continuant (kempnerCFList ε n) = 2 ^ (2 ^ n) :=
  (kempnerFinite_joint hn hε).1

/-- For `n ≥ 2` and `εᵢ ∈ {-1, 1}` (`2 ≤ i ≤ n`), the finite Kempner-type sum
`kempnerFinite ε n` equals the finite simple continued fraction
`[0; 1, (2 * R_{1, ε₂, …, εₙ})']`. -/
theorem kempnerFinite_eq_finEvalList {ε : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) :
    kempnerFinite ε n = GenContFract.finEvalList 0 (kempnerCFList ε n) :=
  (kempnerFinite_joint hn hε).2

private lemma cast_evalCF_cons_map_eq_finEvalList (l : List ℕ) (a₀ : ℤ) :
    ((GenContFract.evalCF ((a₀ : ℚ) :: l.map (Nat.cast : ℕ → ℚ)) : ℚ) : ℝ) =
      GenContFract.finEvalList a₀ l := by
  induction l generalizing a₀ with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, GenContFract.evalCF_cons_cons, GenContFract.finEvalList_cons,
      Rat.cast_add, Rat.cast_intCast, Rat.cast_inv]
    simpa using congrArg (fun t : ℝ ↦ (a₀ : ℝ) + t⁻¹) (ih (b : ℤ))

/-- For `n ≥ 2` and `εᵢ ∈ {-1, 1}` (`2 ≤ i ≤ n`), the canonical regular continued-fraction
expansion `GenContFract.regularCF (kempnerFiniteRat ε n)` over `ℚ` equals
`0 :: (kempnerCFList ε n).map Nat.cast`. -/
theorem regularCF_kempnerFiniteRat {ε : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hε : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1) :
    GenContFract.regularCF (kempnerFiniteRat ε n) =
      0 :: (kempnerCFList ε n).map Nat.cast := by
  rw [GenContFract.regularCF_eq_iff, GenContFract.isRegularCF_cons_iff]
  refine ⟨⟨fun x hx ↦ ?_, fun hne ↦ ?_⟩, ?_⟩
  · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have hb1 : 1 ≤ b := mem_kempnerCFList_pos ε n hb
    omega
  · set r := pfRuns (kempnerUnfoldingList ε n)
    have hr_ne : r ≠ [] := pfRuns_ne_nil (kempnerUnfoldingList_ne_nil ε n)
    set x_last := r.getLast hr_ne
    have hk1 : 1 ≤ x_last := by
      have hmem : x_last ∈ pfRuns (kempnerUnfoldingList ε n) := List.getLast_mem hr_ne
      rw [pfRuns_def] at hmem
      exact mem_runLengths_pos hmem
    have hsplit : (kempnerCFList ε n).map (Nat.cast : ℕ → ℤ) =
        ((1 :: r.dropLast.map (2 * ·)).map (Nat.cast : ℕ → ℤ)) ++
          [((2 * x_last + 1 : ℕ) : ℤ)] := by
      have hcf : kempnerCFList ε n =
          (1 :: r.dropLast.map (2 * ·)) ++ [2 * x_last + 1] := by
        rw [kempnerCFList_def]
        change 1 :: incLast (r.map (2 * ·)) = _
        conv_lhs => rw [← List.dropLast_append_getLast hr_ne]
        simp only [List.map_append, List.map_singleton, incLast_append_singleton, List.cons_append,
          x_last]
      rw [hcf, List.map_append, List.map_singleton]
    have hlast : ((kempnerCFList ε n).map (Nat.cast : ℕ → ℤ)).getLast hne =
        ((2 * x_last + 1 : ℕ) : ℤ) := by
      have hne' : ((1 :: r.dropLast.map (2 * ·)).map (Nat.cast : ℕ → ℤ)) ++
          [((2 * x_last + 1 : ℕ) : ℤ)] ≠ [] := by simp
      have hcongr : ((kempnerCFList ε n).map (Nat.cast : ℕ → ℤ)).getLast hne =
          (((1 :: r.dropLast.map (2 * ·)).map (Nat.cast : ℕ → ℤ)) ++
            [((2 * x_last + 1 : ℕ) : ℤ)]).getLast hne' := by
        congr 1
      rw [hcongr, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ [])]
      rfl
    rw [hlast]
    omega
  · have hmap : ((0 :: (kempnerCFList ε n).map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℚ)) =
        (0 : ℚ) :: (kempnerCFList ε n).map (Nat.cast : ℕ → ℚ) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    have hev0 : ((GenContFract.evalCF
          ((0 : ℚ) :: (kempnerCFList ε n).map (Nat.cast : ℕ → ℚ)) : ℚ) : ℝ) =
        GenContFract.finEvalList 0 (kempnerCFList ε n) := by
      simpa using cast_evalCF_cons_map_eq_finEvalList (kempnerCFList ε n) 0
    have hreal : ((GenContFract.evalCF
          ((0 : ℚ) :: (kempnerCFList ε n).map (Nat.cast : ℕ → ℚ)) : ℚ) : ℝ) =
        ((kempnerFiniteRat ε n : ℚ) : ℝ) := by
      rw [hev0, ← kempnerFinite_eq_finEvalList hn hε, cast_kempnerFiniteRat]
    exact_mod_cast hreal

private lemma kempnerCFList_eq_prefix_append_singleton {ε : ℕ → ℤ}
    (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ last : ℕ, 1 ≤ last ∧
      kempnerCFList ε n = ((List.range (2 ^ (n - 1))).map (fun i ↦ kempnerCFSeq ε (i + 1))) ++
        [last] := by
  have hε_n : ∀ i, 2 ≤ i → i ≤ n → ε i = 1 ∨ ε i = -1 := fun i hi _ ↦ hε i hi
  set f := kempnerUnfoldingList ε n
  set r := pfRuns f
  have hf_uf : IsUnfoldingList f := isUnfoldingList_kempnerUnfoldingList hε_n
  have hf_ne : f ≠ [] := kempnerUnfoldingList_ne_nil ε n
  have hr_ne : r ≠ [] := pfRuns_ne_nil hf_ne
  have hr_len : r.length = 2 ^ (n - 1) := by
    rw [length_pfRuns hf_uf hf_ne, length_kempnerUnfoldingList ε (by omega)]
  set last := 2 * r.getLast hr_ne + 1
  refine ⟨last, by omega, ?_⟩
  have hcf_split : kempnerCFList ε n = (1 :: (r.dropLast).map (2 * ·)) ++ [last] := by
    rw [kempnerCFList_def]
    change 1 :: incLast (r.map (2 * ·)) = _
    conv_lhs => rw [← List.dropLast_append_getLast hr_ne]
    simp only [List.map_append, List.map_singleton, incLast_append_singleton, List.cons_append,
      last]
  rw [hcf_split]
  congr 1
  refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
  · simp only [List.length_cons, List.length_map, List.length_dropLast, hr_len, List.length_range]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  · rw [List.length_cons, List.length_map, List.length_dropLast, hr_len] at hj1
    rw [List.length_map, List.length_range] at hj2
    cases j with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_dropLast,
        List.getElem_range, kempnerCFSeq_add_two]
      have hstab := (isUnfoldingSeq_kempnerUnfoldingSeq hε).infPfRunLen_eq_pfRunLenAt (m := n)
        (n := k + 1) (by omega) (by omega)
      rw [seqPrefix_kempnerUnfoldingSeq ε (by omega),
        pfRunLenAt_eq_getElem (by omega) (by rw [hr_len]; omega)] at hstab
      change 2 * r[k] = 2 * infPfRunLen (kempnerUnfoldingSeq ε) (k + 1)
      rw [hstab]
      rfl

/-- For every `ε : ℕ → ℤ` taking values in `{-1, 1}` on `i ≥ 2`, the infinite Kempner-type
number `kempnerInf ε` equals the infinite simple continued fraction `[0; 1, 2 * R₁, 2 * R₂, …]`. -/
theorem kempnerInf_eq_infEvalInt {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) :
    kempnerInf ε = GenContFract.infEvalInt 0 (kempnerCFSeq ε) := by
  have ha : ∀ k, 1 ≤ k → 1 ≤ kempnerCFSeq ε k := fun k hk ↦ one_le_kempnerCFSeq hε hk
  have h1 : Tendsto (fun m ↦ kempnerFinite ε (m + 2)) atTop (𝓝 (kempnerInf ε)) :=
    (tendsto_kempnerFinite hε).comp (tendsto_add_atTop_nat 2)
  have hpow : Tendsto (fun m : ℕ ↦ 2 ^ (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.lt_two_pow_self.le) (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m ↦ GenContFract.finEvalInt 0 (kempnerCFSeq ε) (2 ^ (m + 1)))
      atTop (𝓝 (GenContFract.infEvalInt 0 (kempnerCFSeq ε))) :=
    (GenContFract.tendsto_finEvalInt 0 ha).comp hpow
  have hdiff_zero : Tendsto
      (fun m ↦ kempnerFinite ε (m + 2) -
        GenContFract.finEvalInt 0 (kempnerCFSeq ε) (2 ^ (m + 1)))
      atTop (𝓝 0) := by
    have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    refine squeeze_zero_norm (fun m ↦ ?_) hhalf
    have hε_m : ∀ i, 2 ≤ i → i ≤ m + 2 → ε i = 1 ∨ ε i = -1 := fun i hi _ ↦ hε i hi
    obtain ⟨last, hlast, hsplit⟩ := kempnerCFList_eq_prefix_append_singleton hε (n := m + 2)
      (by omega)
    set p := (List.range (2 ^ (m + 2 - 1))).map (fun i ↦ kempnerCFSeq ε (i + 1))
    have hp : ∀ b ∈ p, 1 ≤ b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact ha (i + 1) (by omega)
    have hgap := GenContFract.abs_finEvalList_append_singleton_sub_self 0 hp hlast
    have hk_p : 1 ≤ GenContFract.continuant p :=
      GenContFract.one_le_continuant (R := ℕ) hp
    have hK_full : GenContFract.continuant (p ++ [last]) = 2 ^ (2 ^ (m + 2)) := by
      rw [← hsplit]
      exact continuant_kempnerCFList (by omega) hε_m
    rw [Real.norm_eq_abs, kempnerFinite_eq_finEvalList (by omega) hε_m, hsplit,
      show m + 1 = m + 2 - 1 by omega, GenContFract.finEvalInt_def]
    change |GenContFract.finEvalList 0 (p ++ [last]) - GenContFract.finEvalList 0 p| ≤ _
    rw [hgap, hK_full]
    have hle_exp : m + 2 ≤ 2 ^ (m + 2) := Nat.lt_two_pow_self.le
    have hden_ge : (2 : ℝ) ^ (m + 2) ≤
        ((2 ^ (2 ^ (m + 2)) : ℕ) : ℝ) * ((GenContFract.continuant p : ℕ) : ℝ) := by
      have h1_le : (1 : ℝ) ≤ ((GenContFract.continuant p : ℕ) : ℝ) := by exact_mod_cast hk_p
      have h2_le : (2 : ℝ) ^ (m + 2) ≤ ((2 ^ (2 ^ (m + 2)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hle_exp
      nlinarith
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hden_ge
  have hsub := h1.sub h2
  have heq : kempnerInf ε - GenContFract.infEvalInt 0 (kempnerCFSeq ε) = 0 :=
    tendsto_nhds_unique hsub hdiff_zero
  linarith

/-- Every canonical continued-fraction partial quotient (`k ≥ 1`) of `kempnerInf ε` agrees
with `kempnerCFSeq ε k`. -/
theorem cfDigit_kempnerInf {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1)
    {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.cfDigit (kempnerInf ε) k = kempnerCFSeq ε k := by
  rw [kempnerInf_eq_infEvalInt hε]
  exact GenContFract.cfDigit_infEvalInt_zero (fun i hi ↦ one_le_kempnerCFSeq hε hi) hk

/-- Every canonical Mathlib continued-fraction partial quotient `Dynamics.cfPartQuotNat` (`k ≥ 1`)
of `kempnerInf ε` agrees with `kempnerCFSeq ε k`. -/
theorem cfPartQuotNat_kempnerInf {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1)
    {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.cfPartQuotNat (kempnerInf ε) k = kempnerCFSeq ε k := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ kempnerCFSeq ε i := fun i hi ↦ one_le_kempnerCFSeq hε hi
  have hx : kempnerInf ε ∈ Set.Ico 0 1 := by
    rw [kempnerInf_eq_infEvalInt hε]
    exact ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← GenContFract.cfDigit_eq_cfPartQuotNat hx, cfDigit_kempnerInf hε hk]

/-- For every `ε : ℕ → ℤ` taking values in `{-1, 1}` on `i ≥ 2`, `kempnerInf ε` is irrational. -/
theorem irrational_kempnerInf {ε : ℕ → ℤ} (hε : ∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) :
    Irrational (kempnerInf ε) := by
  rw [kempnerInf_eq_infEvalInt hε]
  exact GenContFract.irrational_infEvalInt 0 (fun i hi ↦ one_le_kempnerCFSeq hε hi)

/-- Two sign sequences `ε₁, ε₂` taking values in `{-1, 1}` for `i ≥ 2` yield the same infinite
Kempner-type sum `kempnerInf` if and only if they agree for every `i ≥ 2`. -/
theorem kempnerInf_eq_iff {ε₁ ε₂ : ℕ → ℤ}
    (hε₁ : ∀ i, 2 ≤ i → ε₁ i = 1 ∨ ε₁ i = -1)
    (hε₂ : ∀ i, 2 ≤ i → ε₂ i = 1 ∨ ε₂ i = -1) :
    kempnerInf ε₁ = kempnerInf ε₂ ↔ ∀ i, 2 ≤ i → ε₁ i = ε₂ i := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hrun : ∀ n, 1 ≤ n →
        infPfRunLen (kempnerUnfoldingSeq ε₁) n = infPfRunLen (kempnerUnfoldingSeq ε₂) n := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h1 := cfDigit_kempnerInf hε₁ (k := k + 2) (by omega)
      have h2 := cfDigit_kempnerInf hε₂ (k := k + 2) (by omega)
      rw [heq, h2, kempnerCFSeq_add_two, kempnerCFSeq_add_two] at h1
      omega
    have haug : ∀ n : ℕ,
        augPf (assocSeq (kempnerUnfoldingSeq ε₁)) n =
          augPf (assocSeq (kempnerUnfoldingSeq ε₂)) n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        have hr1 := (isUnfoldingSeq_kempnerUnfoldingSeq hε₁).two_mul_infPfRunLen
          (n := k + 1) (by omega)
        have hr2 := (isUnfoldingSeq_kempnerUnfoldingSeq hε₂).two_mul_infPfRunLen
          (n := k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hr1 hr2
        have hr_eq := hrun (k + 1) (by omega)
        omega
    have hassoc : ∀ m : ℕ,
        assocSeq (kempnerUnfoldingSeq ε₁) m = assocSeq (kempnerUnfoldingSeq ε₂) m := by
      intro m
      have hm := haug (2 ^ m)
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [augPf_of_one_le _ h1, augPf_of_one_le _ h1, infPfWord_two_pow, infPfWord_two_pow] at hm
      exact hm
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    cases d with
    | zero =>
      have h0 := hassoc 0
      simpa [assocSeq_zero] using h0
    | succ j =>
      have hj := hassoc (j + 1)
      simp only [assocSeq_succ, kempnerUnfoldingSeq_zero, kempnerUnfoldingSeq_succ] at hj
      rw [show 2 + (j + 1) = j + 1 + 2 by omega]
      omega
  · rw [kempnerInf_def, kempnerInf_def]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [h (j + 2) (by omega)]

/-- The family of irrational Kempner-type paperfolding numbers `kempnerInf ε` (`εᵢ ∈ {-1, 1}` for
`i ≥ 2`) is uncountable. -/
theorem uncountable_kempnerInf :
    ¬ ({α : ℝ | ∃ ε : ℕ → ℤ,
      (∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) ∧ α = kempnerInf ε}).Countable := by
  intro hcount
  set S := {w : ℕ → ℤ | ∃ f, IsUnfoldingSeq f ∧ w = infPfWord f}
  let ψ : (ℕ → ℤ) → ℝ := fun w ↦ kempnerInf (fun i ↦ w (2 ^ (i - 2)))
  have hsub : ψ '' S ⊆ {α : ℝ | ∃ ε : ℕ → ℤ,
      (∀ i, 2 ≤ i → ε i = 1 ∨ ε i = -1) ∧ α = kempnerInf ε} := by
    rintro _ ⟨w, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨fun i ↦ infPfWord f (2 ^ (i - 2)), fun i _ ↦ ?_, rfl⟩
    dsimp only
    rw [infPfWord_two_pow]
    exact hf (i - 2)
  have hinj : Set.InjOn ψ S := by
    rintro w₁ ⟨f₁, hf₁, rfl⟩ w₂ ⟨f₂, hf₂, rfl⟩ heq
    have hε₁ : ∀ i, 2 ≤ i → infPfWord f₁ (2 ^ (i - 2)) = 1 ∨
        infPfWord f₁ (2 ^ (i - 2)) = -1 := fun i _ ↦ by
      rw [infPfWord_two_pow]; exact hf₁ (i - 2)
    have hε₂ : ∀ i, 2 ≤ i → infPfWord f₂ (2 ^ (i - 2)) = 1 ∨
        infPfWord f₂ (2 ^ (i - 2)) = -1 := fun i _ ↦ by
      rw [infPfWord_two_pow]; exact hf₂ (i - 2)
    have hagree := (kempnerInf_eq_iff hε₁ hε₂).mp heq
    have hf_eq : f₁ = f₂ := by
      funext k
      have hk := hagree (k + 2) (by omega)
      simpa only [Nat.add_sub_cancel, infPfWord_two_pow] using hk
    rw [hf_eq]
  exact uncountable_infPfWords
    (Set.countable_of_injective_of_countable_image hinj (hcount.mono hsub))

/-- Worked example (`(ε₂, ε₃, ε₄, ε₅) = (1, -1, -1, 1)`): verifies the paperfolding run
sequence, the resulting continued-fraction list of length `17`, and the exact rational value
`3472818177 / 2 ^ 32`. -/
theorem kempner_example_5 :
    let ε : ℕ → ℤ := fun i ↦ match i with | 2 => 1 | 3 => -1 | 4 => -1 | 5 => 1 | _ => 1
    pfRuns [1, 1, -1, -1, 1] = [2, 2, 1, 3, 2, 1, 2, 2, 3, 2, 1, 2, 3, 1, 2, 2] ∧
      kempnerCFList ε 5 = [1, 4, 4, 2, 6, 4, 2, 4, 4, 6, 4, 2, 4, 6, 2, 4, 5] ∧
      kempnerFinite ε 5 = (3472818177 : ℝ) / (2 : ℝ) ^ 32 ∧
      GenContFract.finEvalList 0
          [1, 4, 4, 2, 6, 4, 2, 4, 4, 6, 4, 2, 4, 6, 2, 4, 5] =
        (3472818177 : ℝ) / (2 : ℝ) ^ 32 := by
  let ε : ℕ → ℤ := fun i ↦ match i with | 2 => 1 | 3 => -1 | 4 => -1 | 5 => 1 | _ => 1
  have h2 : pfRuns ([1, 1] : List ℤ) = [2, 1] := pfRuns_one_one
  have h3 : pfRuns ([1, 1, -1] : List ℤ) = [2, 2, 1, 2] := by
    have hstep := pfRuns_append_singleton_of_ge_two (f := [1, 1]) (by decide) (by decide)
      (a := -1) (Or.inr rfl)
    simpa [h2] using hstep
  have h4 : pfRuns ([1, 1, -1, -1] : List ℤ) = [2, 2, 1, 3, 2, 1, 2, 2] := by
    have hstep := pfRuns_append_singleton_of_ge_two (f := [1, 1, -1]) (by decide) (by decide)
      (a := -1) (Or.inr rfl)
    simpa [h3] using hstep
  have h5 : pfRuns ([1, 1, -1, -1, 1] : List ℤ) =
      [2, 2, 1, 3, 2, 1, 2, 2, 3, 2, 1, 2, 3, 1, 2, 2] := by
    have hstep := pfRuns_append_singleton_of_ge_two (f := [1, 1, -1, -1]) (by decide) (by decide)
      (a := 1) (Or.inl rfl)
    simpa [h4] using hstep
  have hcf : kempnerCFList ε 5 = [1, 4, 4, 2, 6, 4, 2, 4, 4, 6, 4, 2, 4, 6, 2, 4, 5] := by
    rw [kempnerCFList_def, show kempnerUnfoldingList ε 5 = [1, 1, -1, -1, 1] from rfl, h5]
    rfl
  have hfin : kempnerFinite ε 5 = (3472818177 : ℝ) / (2 : ℝ) ^ 32 := by
    rw [kempnerFinite_def, show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [ε]
  have hε5 : ∀ i, 2 ≤ i → i ≤ 5 → ε i = 1 ∨ ε i = -1 := by
    intro i hi1 hi2
    interval_cases i <;> simp [ε]
  have heval : GenContFract.finEvalList 0
      [1, 4, 4, 2, 6, 4, 2, 4, 4, 6, 4, 2, 4, 6, 2, 4, 5] =
      (3472818177 : ℝ) / (2 : ℝ) ^ 32 := by
    rw [← hcf, ← kempnerFinite_eq_finEvalList (ε := ε) (n := 5) (by omega) hε5, hfin]
  exact ⟨h5, hcf, hfin, heval⟩

/-- For the constant `+1` sign sequence, `kempnerUnfoldingSeq (fun _ ↦ 1)` equals
`regularUnfolding`. -/
lemma kempnerUnfoldingSeq_const_one :
    kempnerUnfoldingSeq (fun _ ↦ 1) = regularUnfolding := by
  funext k
  cases k <;> rfl

/-- Regular paperfolding specialization (`arxiv2.tex:765-768`):
`∑_{i ≥ 0} 2^(-2^i) = kempnerInf (fun _ ↦ 1)` equals
`GenContFract.infEvalInt 0 (kempnerCFSeq (fun _ ↦ 1))`. -/
theorem regular_kempnerInf_eq :
    (∑' i : ℕ, (2 : ℝ) ^ (-(2 ^ i : ℤ))) = kempnerInf (fun _ ↦ 1) ∧
      (∑' i : ℕ, (2 : ℝ) ^ (-(2 ^ i : ℤ))) =
        GenContFract.infEvalInt 0 (kempnerCFSeq (fun _ ↦ 1)) := by
  have hfirst : (∑' i : ℕ, (2 : ℝ) ^ (-(2 ^ i : ℤ))) = kempnerInf (fun _ ↦ 1) := by
    have hsum2 : Summable fun i : ℕ ↦ (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)) :=
      (summable_kempnerTerm (ε := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl)).congr fun i ↦ by
        simp only [Int.cast_one, one_mul]
    have hsum0 : Summable fun i : ℕ ↦ (2 : ℝ) ^ (-(2 ^ i : ℤ)) :=
      (summable_nat_add_iff (f := fun i : ℕ ↦ (2 : ℝ) ^ (-(2 ^ i : ℤ))) 2).mp hsum2
    have h01 : (∑ i ∈ Finset.range 2, (2 : ℝ) ^ (-(2 ^ i : ℤ))) = (1 / 2 : ℝ) + (1 / 4 : ℝ) := by
      rw [show Finset.range 2 = {0, 1} by decide, Finset.sum_insert (by decide),
        Finset.sum_singleton]
      norm_num
    have htail :
        (∑' i : ℕ, (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ))) =
          ∑' i : ℕ, (((fun _ : ℕ ↦ (1 : ℤ)) (i + 2)) : ℝ) *
            (2 : ℝ) ^ (-(2 ^ (i + 2) : ℤ)) :=
      tsum_congr fun i ↦ by simp only [Int.cast_one, one_mul]
    rw [← hsum0.sum_add_tsum_nat_add 2, h01, htail, kempnerInf_def]
  exact ⟨hfirst, hfirst.trans (kempnerInf_eq_infEvalInt (ε := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl))⟩

/-- Canonical Mathlib continued-fraction partial quotients of `∑_{i ≥ 0} 2^(-2^i)`
(`arxiv2.tex:765-768`): `1` at `k = 1` and `2 * infPfRunLen regularUnfolding (j + 1)` at
`k = j + 2`. -/
theorem cfPartQuotNat_regular_kempnerInf {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.cfPartQuotNat (∑' i : ℕ, (2 : ℝ) ^ (-(2 ^ i : ℤ))) k =
      if k = 1 then 1 else 2 * infPfRunLen regularUnfolding (k - 1) := by
  rw [regular_kempnerInf_eq.1,
    cfPartQuotNat_kempnerInf (ε := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl) hk]
  rcases k with _ | _ | j
  · omega
  · simp
  · rw [kempnerCFSeq_add_two, kempnerUnfoldingSeq_const_one]
    split_ifs
    · omega
    · exact congrArg (2 * infPfRunLen regularUnfolding ·) (by omega)

end KempnerContinuedFractions

end Papers.arxiv_2412_17930
