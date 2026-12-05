module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00074.ReservoirTransition
public import Papers.arxiv_2411_00074.ReservoirSampler

/-!
# Source-Errata Counterexamples for Algorithm 2, Property 5, and Section 4 Complexity

Formalizes explicit counterexamples on genuine `DataStream`, `PMF`, and Lebesgue-probability
carriers for compiled-source discrepancies in `arXiv:2411.00074v1`:

1. `tex/analysis.tex:41` (`prop:Soundness`): the printed denominator has the free variable
   $\varphi_j$ inside the sum $\sum_{\varphi \in \mathcal{L}} G_m^\varepsilon(\varphi_j,
   \mathcal{D})$, giving $1 / |\mathcal{L}(\mathcal{D})| = 1 / 3 \neq 1 / 2$ on `D_area`.
2. `tex/myalgo.tex:17, 34, 45` (`alg:spasx` line 1): empty initialization `S ← ∅` leaves zero
   `nᵣ`-element subsets to remove via `getPatternsToRemove(S, n_r)` for `nᵣ ≥ 1`.
3. `tex/myalgo.tex:29-32` (`alg:spasx` lines 6–7): literal acceptance test `p > x` coupled with
   `1 + arg_{n_r}[I_p(n_r, k - n_r) = x]` fails `prop:Step1Soundness` and `prop:Soundness` for
   `k ≥ 2`, `0 < p < 1`: on `twoBatchCounterStream` (`k = 3`, `p = 1 / 2`), reused `x` yields
   slot probability `5 / 12 ≠ 1 / 2`, while independent fresh `x'` yields `(p + (k - 1) p²) / k`
   (`1 / 3 ≠ 1 / 2`).
4. `tex/analysis.tex:56-60` (Section 4 complexity claims): expected post-initialization
   insertions fail $O(k^2 \log(|D|/k))$ (and accepted batches fail $O(k \log(|D|/k))$) on both
   damped unit-weight streams ($\varepsilon > 0$, $\Omega(k |D|)$) and growing-weight landmark
   streams ($\varepsilon = 0$, $w_i = 2^i$, $\Omega(k |D|)$), while equal-weight landmark streams
   have negative $\log(|D|/k)$ for $|D| < k$ and $k(H_n - 1) = \Theta(k \log |D|)$ without the
   extra $k$ factor.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_00074.D_area`,
  `Papers.arxiv_2411_00074.counterexample_prop_soundness_denom_typo` — counterexample to the
  literal printed denominator in `prop:Soundness`.
* `Papers.arxiv_2411_00074.counterexample_alg2_empty_init_removal` — obstruction from
  `S ← ∅` in `alg:spasx` line 1 when calling `getPatternsToRemove(S, n_r)`.
* `Papers.arxiv_2411_00074.alg2CountReusedX`, `Papers.arxiv_2411_00074.alg2SlotProbReusedX`,
  `Papers.arxiv_2411_00074.alg2CountPMFFresh`, `Papers.arxiv_2411_00074.alg2SlotProbFresh`,
  `Papers.arxiv_2411_00074.alg2SlotProbFresh_eq_closed_form`,
  `Papers.arxiv_2411_00074.twoBatchCounterStream`,
  `Papers.arxiv_2411_00074.counterexample_alg2_reused_x`,
  `Papers.arxiv_2411_00074.counterexample_alg2_fresh_x` — counterexamples to literal
  `alg:spasx` lines 6–7 under both reused `x` and independent fresh `x'`.
* `Papers.arxiv_2411_00074.unitSeqStream`, `Papers.arxiv_2411_00074.expWeightStream`,
  `Papers.arxiv_2411_00074.counterexample_complexity_damped`,
  `Papers.arxiv_2411_00074.counterexample_complexity_growing_weights`,
  `Papers.arxiv_2411_00074.counterexample_complexity_landmark_spurious_k` — counterexamples
  to the Section 4 stream-level complexity claims.

## Source correspondence

* `tex/analysis.tex:41` — printed denominator in Property 5 (`prop:Soundness`).
* `tex/myalgo.tex:17, 29-35, 45` — literal Algorithm 2 (`alg:spasx`) lines 1, 5–8.
* `tex/analysis.tex:56-60` — Section 4 insertion and pattern-selection complexity remarks.
-/

public section

namespace Papers.arxiv_2411_00074

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn
  exact Fin.sum_univ_one f

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_two⟩ + f ⟨1, hn ▸ Nat.one_lt_two⟩ := by
  subst hn
  exact Fin.sum_univ_two f

section DenomTypo

/-- Minimal 1-batch unweighted stream over `Fin 2` with single transaction `⟨{0, 1}⟩` at time
`1`, witnessing the denominator typo in `prop:Soundness` (`tex/analysis.tex:41`). -/
def D_area : DataStream (Fin 2) where
  batches := [⟨1, [.unweighted ⟨[⟨{0, 1}, by simp⟩], by simp⟩]⟩]
  strictMono_time a b hab := by
    rcases Fin.eq_zero a with rfl
    rcases Fin.eq_zero b with rfl
    exact absurd hab (lt_irrefl _)

lemma D_area_def :
    D_area =
      { batches := [⟨1, [.unweighted ⟨[⟨{0, 1}, by simp⟩], by simp⟩]⟩]
        strictMono_time := fun a b hab ↦ by
          rcases Fin.eq_zero a with rfl
          rcases Fin.eq_zero b with rfl
          exact absurd hab (lt_irrefl _) } := by
  rw [D_area]

@[simp]
lemma D_area_batches :
    D_area.batches = [⟨1, [.unweighted ⟨[⟨{0, 1}, by simp⟩], by simp⟩]⟩] := by
  rw [D_area]

private lemma pattern_le_singleton_of_fin2 {ψ : Pattern (Fin 2)} {X : Itemset (Fin 2)} {hnn} :
    ψ ≤ (⟨[X], hnn⟩ : Pattern (Fin 2)) ↔ ∃ Y : Itemset (Fin 2), ψ.toList = [Y] ∧ Y ≤ X := by
  rw [Pattern.le_def]
  constructor
  · intro h
    obtain ⟨Y, L, hL⟩ := List.exists_cons_of_ne_nil ψ.ne_nil
    rw [hL] at h
    cases h with
    | cons hYX hL' =>
      have hlen : L.length ≤ 0 := by simpa using patternLeList_length_le hL'
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      exact ⟨Y, hL, hYX⟩
    | skip _ h' =>
      have hlen := patternLeList_length_le h'
      simp at hlen
  · rintro ⟨Y, hψ, hYX⟩
    rw [hψ]
    exact .cons hYX (.nil [])

private lemma D_area_language_eq :
    let ψ₀ : Pattern (Fin 2) := ⟨[⟨{0}, by simp⟩], by simp⟩
    let ψ₁ : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    let φ : Pattern (Fin 2) := ⟨[⟨{0, 1}, by simp⟩], by simp⟩
    D_area.language = {ψ₀, ψ₁, φ} := by
  intro ψ₀ ψ₁ φ
  ext ψ
  simp only [DataStream.mem_language_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hle⟩
    have hi0 : i = 0 := by
      have : i < 1 := hi
      omega
    subst hi0
    have hj0 : j = 0 := by
      have : j < 1 := hj
      omega
    subst hj0
    change ψ ≤ (StreamInstance.unweighted φ).toPattern at hle
    rw [StreamInstance.toPattern_unweighted] at hle
    obtain ⟨Y, hψ, hYX⟩ := pattern_le_singleton_of_fin2.1 hle
    rw [Itemset.le_iff] at hYX
    by_cases h0 : (0 : Fin 2) ∈ Y.support <;> by_cases h1 : (1 : Fin 2) ∈ Y.support
    · right; right
      ext1
      rw [hψ]
      congr 1
      ext a
      fin_cases a <;> simp [h0, h1]
    · left
      ext1
      rw [hψ]
      congr 1
      ext a
      fin_cases a <;> simp [h0, h1]
    · right; left
      ext1
      rw [hψ]
      congr 1
      ext a
      fin_cases a <;> simp [h0, h1]
    · exfalso
      obtain ⟨a, ha⟩ := Y.nonempty
      fin_cases a
      · exact h0 ha
      · exact h1 ha
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      change ψ₀ ≤ (StreamInstance.unweighted φ).toPattern
      rw [StreamInstance.toPattern_unweighted]
      refine pattern_le_singleton_of_fin2.2 ⟨⟨{0}, by simp⟩, rfl, ?_⟩
      rw [Itemset.le_iff]
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      simp
    · refine ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      change ψ₁ ≤ (StreamInstance.unweighted φ).toPattern
      rw [StreamInstance.toPattern_unweighted]
      refine pattern_le_singleton_of_fin2.2 ⟨⟨{1}, by simp⟩, rfl, ?_⟩
      rw [Itemset.le_iff]
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      simp
    · refine ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      change φ ≤ (StreamInstance.unweighted φ).toPattern
      rw [StreamInstance.toPattern_unweighted]

/-- Counterexample to the literal denominator printed in `prop:Soundness` (`tex/analysis.tex:41`):
when `φ_j` appears free inside the denominator sum `∑ ψ ∈ L(D), G_m^ε(φ_j, D)`, the printed
ratio equals `1 / |L(D_area)| = 1 / 3` rather than `targetPatternProb NormUtility.area 0 D_area φ
= 1 / 2`. -/
theorem counterexample_prop_soundness_denom_typo :
    let φ : Pattern (Fin 2) := ⟨[⟨{0, 1}, by simp⟩], by simp⟩
    (D_area.language).card = 3 ∧
    targetPatternProb NormUtility.area 0 D_area φ = 1 / 2 ∧
    globalUtilityDamped NormUtility.area 0 φ D_area /
        ∑ _ψ ∈ D_area.language, globalUtilityDamped NormUtility.area 0 φ D_area = 1 / 3 ∧
    (1 / 3 : ℝ) ≠ 1 / 2 := by
  intro φ
  let ψ₀ : Pattern (Fin 2) := ⟨[⟨{0}, by simp⟩], by simp⟩
  let ψ₁ : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
  have hlang : D_area.language = {ψ₀, ψ₁, φ} := D_area_language_eq
  have h01 : ψ₀ ≠ ψ₁ := by
    intro h
    have hm : (0 : Fin 2) ∈ (⟨{1}, by simp⟩ : Itemset (Fin 2)).support := by
      have := congrArg (fun p : Pattern (Fin 2) ↦ (0 : Fin 2) ∈ (p.toList.head p.ne_nil).support) h
      simp [ψ₀, ψ₁] at this
    simp at hm
  have h0φ : ψ₀ ≠ φ := by
    intro h
    have hm : (1 : Fin 2) ∈ (⟨{0}, by simp⟩ : Itemset (Fin 2)).support := by
      have := congrArg (fun p : Pattern (Fin 2) ↦ (1 : Fin 2) ∈ (p.toList.head p.ne_nil).support) h
      simp [ψ₀, φ] at this
    simp at hm
  have h1φ : ψ₁ ≠ φ := by
    intro h
    have hm : (0 : Fin 2) ∈ (⟨{1}, by simp⟩ : Itemset (Fin 2)).support := by
      have := congrArg (fun p : Pattern (Fin 2) ↦ (0 : Fin 2) ∈ (p.toList.head p.ne_nil).support) h
      simp [ψ₁, φ] at this
    simp at hm
  have hcard : (D_area.language).card = 3 := by
    rw [hlang, Finset.card_insert_of_notMem (by simp [h01, h0φ]),
      Finset.card_insert_of_notMem (by simp [h1φ]), Finset.card_singleton]
  have hnorm0 : ψ₀.norm = 1 := by simp [ψ₀, Pattern.norm_def, Itemset.card_def]
  have hnorm1 : ψ₁.norm = 1 := by simp [ψ₁, Pattern.norm_def, Itemset.card_def]
  have hnormφ : φ.norm = 2 := by
    have h01' : (0 : Fin 2) ≠ 1 := by decide
    simp [φ, Pattern.norm_def, Itemset.card_def, Finset.card_pair h01']
  have hle0 : ψ₀ ≤ φ := by
    refine pattern_le_singleton_of_fin2.2 ⟨⟨{0}, by simp⟩, rfl, ?_⟩
    rw [Itemset.le_iff]
    intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha
    simp
  have hle1 : ψ₁ ≤ φ := by
    refine pattern_le_singleton_of_fin2.2 ⟨⟨{1}, by simp⟩, rfl, ?_⟩
    rw [Itemset.le_iff]
    intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha
    simp
  have hG : ∀ ψ : Pattern (Fin 2), ψ ≤ φ →
      globalUtilityDamped NormUtility.area 0 ψ D_area = (ψ.norm : ℝ) := by
    intro ψ hle
    rw [globalUtilityDamped_zero_eq_globalUtility, globalUtility_def,
      sum_fin_one (by simp [D_area_batches]), batchMeasure_def,
      sum_fin_one (by simp [D_area_batches])]
    change NormUtility.area.measure ψ (.unweighted φ) = (ψ.norm : ℝ)
    exact NormUtility.measure_area_unweighted hle
  have hGφ : globalUtilityDamped NormUtility.area 0 φ D_area = 2 := by
    rw [hG φ le_rfl, hnormφ]
    norm_num
  have hG0 : globalUtilityDamped NormUtility.area 0 ψ₀ D_area = 1 := by
    rw [hG ψ₀ hle0, hnorm0]
    norm_num
  have hG1 : globalUtilityDamped NormUtility.area 0 ψ₁ D_area = 1 := by
    rw [hG ψ₁ hle1, hnorm1]
    norm_num
  have htarget : targetPatternProb NormUtility.area 0 D_area φ = 1 / 2 := by
    rw [targetPatternProb_def, hlang,
      Finset.sum_insert (by simp [h01, h0φ]), Finset.sum_insert (by simp [h1φ]),
      Finset.sum_singleton, hG0, hG1, hGφ]
    norm_num
  have hprinted :
      globalUtilityDamped NormUtility.area 0 φ D_area /
          ∑ _ψ ∈ D_area.language, globalUtilityDamped NormUtility.area 0 φ D_area =
        1 / 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hGφ]
    norm_num
  exact ⟨hcard, htarget, hprinted, by norm_num⟩

end DenomTypo

section EmptyInitRemoval

/-- Counterexample to `alg:spasx` line 1 (`S ← ∅`) paired with line 8 (`getPatternsToRemove(S,
n_r)`) (`tex/myalgo.tex:17, 34, 45`): an empty reservoir has no `nᵣ`-element subsets of indices
for any `nᵣ ≥ 1`. -/
theorem counterexample_alg2_empty_init_removal {nᵣ : ℕ} (hn : 1 ≤ nᵣ) :
    (Finset.univ : Finset (Fin 0)).powersetCard nᵣ = ∅ ∧
    (∅ : Finset (Fin 3)).powersetCard nᵣ = ∅ := by
  constructor
  · rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
    exact hn
  · rw [Finset.powersetCard_eq_empty, Finset.card_empty]
    exact hn

end EmptyInitRemoval

section Alg2Counterexamples

/-- Two-batch unweighted stream over `Fin 2` with `B₁ = [⟨{0}⟩]` at `t₁ = 1` and `B₂ = [⟨{1}⟩]`
at `t₂ = 2`, witnessing the failure of literal `alg:spasx` lines 6–7 (`tex/myalgo.tex:29-32`). -/
def twoBatchCounterStream : DataStream (Fin 2) where
  batches :=
    [ ⟨1, [.unweighted ⟨[⟨{0}, by simp⟩], by simp⟩]⟩,
      ⟨2, [.unweighted ⟨[⟨{1}, by simp⟩], by simp⟩]⟩ ]
  strictMono_time a b hab := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have ha' : a < 2 := ha
    have hb' : b < 2 := hb
    have hlt : a < b := hab
    have h0 : a = 0 := by omega
    have h1 : b = 1 := by omega
    subst h0 h1
    norm_num

lemma twoBatchCounterStream_def :
    twoBatchCounterStream =
      { batches :=
          [ ⟨1, [.unweighted ⟨[⟨{0}, by simp⟩], by simp⟩]⟩,
            ⟨2, [.unweighted ⟨[⟨{1}, by simp⟩], by simp⟩]⟩ ]
        strictMono_time := fun a b hab ↦ by
          rcases a with ⟨a, ha⟩
          rcases b with ⟨b, hb⟩
          have ha' : a < 2 := ha
          have hb' : b < 2 := hb
          have h0 : a = 0 := by change a < b at hab; omega
          have h1 : b = 1 := by change a < b at hab; omega
          subst h0 h1
          norm_num } := by
  rw [twoBatchCounterStream]

@[simp]
lemma twoBatchCounterStream_batches :
    twoBatchCounterStream.batches =
      [ ⟨1, [.unweighted ⟨[⟨{0}, by simp⟩], by simp⟩]⟩,
        ⟨2, [.unweighted ⟨[⟨{1}, by simp⟩], by simp⟩]⟩ ] := by
  rw [twoBatchCounterStream]

private lemma le_singleton_item_iff {e : Fin 2} {hne} {hnn} {ψ : Pattern (Fin 2)} :
    ψ ≤ (⟨[⟨{e}, hne⟩], hnn⟩ : Pattern (Fin 2)) ↔ ψ = ⟨[⟨{e}, hne⟩], hnn⟩ := by
  constructor
  · intro h
    obtain ⟨Y, hψ, hYX⟩ := pattern_le_singleton_of_fin2.1 h
    rw [Itemset.le_iff] at hYX
    ext1
    rw [hψ]
    congr 1
    ext a
    constructor
    · intro ha
      exact hYX ha
    · intro ha
      rw [Finset.mem_singleton] at ha
      rw [ha]
      obtain ⟨b, hb⟩ := Y.nonempty
      have hbe : b = e := Finset.mem_singleton.1 (hYX hb)
      rwa [← hbe]
  · rintro rfl
    exact le_rfl

private lemma subpatterns_singleton_item {e : Fin 2} {hne} {hnn} :
    subpatterns (⟨[⟨{e}, hne⟩], hnn⟩ : Pattern (Fin 2)) = {⟨[⟨{e}, hne⟩], hnn⟩} := by
  ext ψ
  simp only [mem_subpatterns_iff, Finset.mem_singleton]
  exact le_singleton_item_iff

private lemma instanceWeight_freq_singleton_item {e : Fin 2} {hne} {hnn} :
    instanceWeight NormUtility.freq (.unweighted ⟨[⟨{e}, hne⟩], hnn⟩) = 1 := by
  rw [instanceWeight_def, StreamInstance.toPattern_unweighted, subpatterns_singleton_item,
    Finset.sum_singleton, NormUtility.measure_freq_unweighted le_rfl]

private lemma twoBatchCounterStream_language_eq :
    let φ_A : Pattern (Fin 2) := ⟨[⟨{0}, by simp⟩], by simp⟩
    let φ_B : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    twoBatchCounterStream.language = {φ_A, φ_B} := by
  intro φ_A φ_B
  ext ψ
  simp only [DataStream.mem_language_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hle⟩
    have hi2 : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hj1 : j < 1 := hj
      have hj0 : j = 0 := by omega
      subst hj0
      change ψ ≤ (StreamInstance.unweighted φ_A).toPattern at hle
      rw [StreamInstance.toPattern_unweighted] at hle
      exact Or.inl (le_singleton_item_iff.1 hle)
    · have hj1 : j < 1 := hj
      have hj0 : j = 0 := by omega
      subst hj0
      change ψ ≤ (StreamInstance.unweighted φ_B).toPattern at hle
      rw [StreamInstance.toPattern_unweighted] at hle
      exact Or.inr (le_singleton_item_iff.1 hle)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      change φ_A ≤ (StreamInstance.unweighted φ_A).toPattern
      rw [StreamInstance.toPattern_unweighted]
    · refine ⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      change φ_B ≤ (StreamInstance.unweighted φ_B).toPattern
      rw [StreamInstance.toPattern_unweighted]

/-- Batch 2 of `twoBatchCounterStream` under `NormUtility.freq` and `ε = 0` has exact SWTP
acceptance probability `1 / 2`. -/
theorem twoBatchCounterStream_batch2_acceptProb :
    batchAcceptProbSWTP NormUtility.freq 0
      (normConst NormUtility.freq 0 (twoBatchCounterStream.batches.take 1))
      twoBatchCounterStream.batches[1] = 1 / 2 := by
  have hnorm : normConst NormUtility.freq 0 (twoBatchCounterStream.batches.take 1) = 1 := by
    rw [normConst_zero_damping, sum_fin_one (by simp [twoBatchCounterStream_batches]),
      batchWeight_def, sum_fin_one (by simp [twoBatchCounterStream_batches])]
    change instanceWeight NormUtility.freq (.unweighted ⟨[⟨{0}, by simp⟩], by simp⟩) = 1
    exact instanceWeight_freq_singleton_item
  rw [batchAcceptProbSWTP_def, hnorm, batchWeight_def,
    sum_fin_one (by simp [twoBatchCounterStream_batches])]
  simp only [zero_mul, Real.exp_zero, mul_one]
  change instanceWeight NormUtility.freq (.unweighted ⟨[⟨{1}, by simp⟩], by simp⟩) /
    (1 + instanceWeight NormUtility.freq (.unweighted ⟨[⟨{1}, by simp⟩], by simp⟩)) = 1 / 2
  rw [instanceWeight_freq_singleton_item]
  norm_num

/-- Target sampling probability of `φ_B = ⟨[{1}]⟩` on `twoBatchCounterStream` under
`NormUtility.freq` and `ε = 0` is `1 / 2`. -/
theorem twoBatchCounterStream_targetProb :
    let φ_B : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    targetPatternProb NormUtility.freq 0 twoBatchCounterStream φ_B = 1 / 2 := by
  intro φ_B
  let φ_A : Pattern (Fin 2) := ⟨[⟨{0}, by simp⟩], by simp⟩
  have hAB : φ_A ≠ φ_B := by
    intro h
    have hm : (0 : Fin 2) ∈ (⟨{1}, by simp⟩ : Itemset (Fin 2)).support := by
      have := congrArg (fun p : Pattern (Fin 2) ↦ (0 : Fin 2) ∈ (p.toList.head p.ne_nil).support) h
      simp [φ_A, φ_B] at this
    simp at hm
  have hnotBA : ¬ φ_B ≤ φ_A := by
    intro hle
    exact hAB (le_singleton_item_iff.1 hle).symm
  have hnotAB : ¬ φ_A ≤ φ_B := by
    intro hle
    exact hAB (le_singleton_item_iff.1 hle)
  have hGA : globalUtilityDamped NormUtility.freq 0 φ_A twoBatchCounterStream = 1 := by
    rw [globalUtilityDamped_zero_eq_globalUtility, globalUtility_def,
      sum_fin_two (by simp [twoBatchCounterStream_batches]), batchMeasure_def,
      sum_fin_one (by simp [twoBatchCounterStream_batches]), batchMeasure_def,
      sum_fin_one (by simp [twoBatchCounterStream_batches])]
    change NormUtility.freq.measure φ_A (.unweighted φ_A) +
      NormUtility.freq.measure φ_A (.unweighted φ_B) = 1
    rw [NormUtility.measure_freq_unweighted le_rfl,
      NormUtility.measure_eq_zero_of_not_le _ (by simpa using hnotAB), add_zero]
  have hGB : globalUtilityDamped NormUtility.freq 0 φ_B twoBatchCounterStream = 1 := by
    rw [globalUtilityDamped_zero_eq_globalUtility, globalUtility_def,
      sum_fin_two (by simp [twoBatchCounterStream_batches]), batchMeasure_def,
      sum_fin_one (by simp [twoBatchCounterStream_batches]), batchMeasure_def,
      sum_fin_one (by simp [twoBatchCounterStream_batches])]
    change NormUtility.freq.measure φ_B (.unweighted φ_A) +
      NormUtility.freq.measure φ_B (.unweighted φ_B) = 1
    rw [NormUtility.measure_eq_zero_of_not_le _ (by simpa using hnotBA),
      NormUtility.measure_freq_unweighted le_rfl, zero_add]
  rw [targetPatternProb_def, twoBatchCounterStream_language_eq,
    Finset.sum_insert (Finset.mem_singleton.not.2 hAB), Finset.sum_singleton, hGA, hGB]
  norm_num

/-- Step 3 pattern selection on batch 2 of `twoBatchCounterStream` deterministically draws `φ_B`.
-/
theorem twoBatchCounterStream_batch2_sampleOne :
    let B₂ := twoBatchCounterStream.batches[1].batch
    let φ_B : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    have hpos : 0 < batchWeight NormUtility.freq B₂ := by
      rw [batchWeight_def, sum_fin_one (by simp [B₂, twoBatchCounterStream_batches])]
      change 0 < instanceWeight NormUtility.freq (.unweighted φ_B)
      rw [instanceWeight_freq_singleton_item]
      exact zero_lt_one
    sampleOne NormUtility.freq B₂ hpos = PMF.pure φ_B := by
  intro B₂ φ_B hpos
  ext ψ
  rw [sampleOne_apply, PMF.pure_apply]
  have hwB : batchWeight NormUtility.freq B₂ = 1 := by
    rw [batchWeight_def, sum_fin_one (by simp [B₂, twoBatchCounterStream_batches])]
    change instanceWeight NormUtility.freq (.unweighted φ_B) = 1
    exact instanceWeight_freq_singleton_item
  rw [hwB, div_one, batchMeasure_def, sum_fin_one (by simp [B₂, twoBatchCounterStream_batches])]
  change ENNReal.ofReal (NormUtility.freq.measure ψ (.unweighted φ_B)) = _
  by_cases hψ : ψ = φ_B
  · subst hψ
    rw [NormUtility.measure_freq_unweighted le_rfl, ENNReal.ofReal_one, ite_eq_left rfl]
  · have hnot : ¬ ψ ≤ (StreamInstance.unweighted φ_B).toPattern := by
      simpa using fun hle ↦ hψ (le_singleton_item_iff.1 hle)
    rw [NormUtility.measure_eq_zero_of_not_le _ hnot, ENNReal.ofReal_zero, ite_eq_right hψ]

/-- Literal insertion count `n_r` from `alg:spasx` lines 6–7 (`tex/myalgo.tex:30-32`) when the
same uniform `x ∈ [0, 1)` is reused in both `if p > x` and `1 + arg_{n_r}[I_p(n_r, k - n_r) = x]`.
-/
noncomputable def alg2CountReusedX (k : ℕ) (p x : ℝ) : ℕ :=
  if x < p then 1 + invIBFCount (k - 1) p x else 0

lemma alg2CountReusedX_def (k : ℕ) (p x : ℝ) :
    alg2CountReusedX k p x = if x < p then 1 + invIBFCount (k - 1) p x else 0 := by
  rw [alg2CountReusedX]

/-- Expected per-slot insertion probability `E[n_r / k]` of literal `alg:spasx` lines 6–7 under
reused `x ~ Uniform[0, 1)`. -/
noncomputable def alg2SlotProbReusedX (k : ℕ) (p : ℝ) : ℝ :=
  ∑ r ∈ Finset.Iic k,
    ((r : ℝ) / k) *
      (MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX k p x = r}).toReal

lemma alg2SlotProbReusedX_def (k : ℕ) (p : ℝ) :
    alg2SlotProbReusedX k p =
      ∑ r ∈ Finset.Iic k, ((r : ℝ) / k) *
        (MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX k p x = r}).toReal := by
  rw [alg2SlotProbReusedX]

private lemma alg2CountReusedX_preimage_succ (k s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX k p x = s + 1} =
      Set.Ico (cbpd (s + 1) (k - 1) p) (min p (cbpd s (k - 1) p)) := by
  have h1 :
      {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX k p x = s + 1} =
        {x ∈ Set.Ico (0 : ℝ) 1 | invIBFCount (k - 1) p x = s} ∩ Set.Iio p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq, Set.mem_Ico,
      alg2CountReusedX_def]
    constructor
    · rintro ⟨hx, hcnt⟩
      by_cases hxp : x < p
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxp h)] at hcnt
        exact ⟨⟨hx, by omega⟩, hxp⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxp)] at hcnt
        omega
    · rintro ⟨⟨hx, hcnt⟩, hxp⟩
      refine ⟨hx, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxp h)]
      omega
  rw [h1, invIBFCount_preimage_eq_Ico (k - 1) s hp0 hp1, Set.Ico_inter_Iio, min_comm]

/-- Counterexample to literal `alg:spasx` lines 6–7 (`tex/myalgo.tex:30-32`) under reused `x`:
for `k = 3` and `p = 1 / 2` (the exact acceptance probability at batch 2 of
`twoBatchCounterStream`), `alg2SlotProbReusedX 3 (1 / 2) = 5 / 12 ≠ 1 / 2`. -/
theorem counterexample_alg2_reused_x :
    let φ_B : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    let p := batchAcceptProbSWTP NormUtility.freq 0
      (normConst NormUtility.freq 0 (twoBatchCounterStream.batches.take 1))
      twoBatchCounterStream.batches[1]
    p = 1 / 2 ∧
    alg2SlotProbReusedX 3 (1 / 2) = 5 / 12 ∧
    (5 / 12 : ℝ) ≠ 1 / 2 ∧
    alg2SlotProbReusedX 3 p ≠ targetPatternProb NormUtility.freq 0 twoBatchCounterStream φ_B := by
  intro φ_B p
  have hp : p = 1 / 2 := twoBatchCounterStream_batch2_acceptProb
  have ht : targetPatternProb NormUtility.freq 0 twoBatchCounterStream φ_B = 1 / 2 :=
    twoBatchCounterStream_targetProb
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcbpd0 : cbpd 0 2 (1 / 2) = 1 := cbpd_zero 2 (1 / 2)
  have hcbpd1 : cbpd 1 2 (1 / 2) = 3 / 4 := by
    rw [cbpd_one_eq]
    norm_num
  have hcbpd2 : cbpd 2 2 (1 / 2) = 1 / 4 := by
    rw [cbpd_def, show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]
    norm_num
  have hcbpd3 : cbpd 3 2 (1 / 2) = 0 := cbpd_of_gt (by decide) (1 / 2)
  have hv1 :
      (MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX 3 (1 / 2) x = 1}).toReal =
        0 := by
    rw [alg2CountReusedX_preimage_succ 3 0 hp0 hp1, hcbpd1, hcbpd0, Real.volume_Ico,
      show min (1 / 2 : ℝ) 1 - 3 / 4 = -(1 / 4) by norm_num,
      ENNReal.ofReal_of_nonpos (by norm_num), ENNReal.toReal_zero]
  have hv2 :
      (MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX 3 (1 / 2) x = 2}).toReal =
        1 / 4 := by
    rw [alg2CountReusedX_preimage_succ 3 1 hp0 hp1, hcbpd2, hcbpd1, Real.volume_Ico]
    norm_num
  have hv3 :
      (MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | alg2CountReusedX 3 (1 / 2) x = 3}).toReal =
        1 / 4 := by
    rw [alg2CountReusedX_preimage_succ 3 2 hp0 hp1, hcbpd3, hcbpd2, Real.volume_Ico]
    norm_num
  have hprob : alg2SlotProbReusedX 3 (1 / 2) = 5 / 12 := by
    rw [alg2SlotProbReusedX_def, show Finset.Iic 3 = {0, 1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_zero,
      zero_div, zero_mul, zero_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hv1, hv2, hv3]
    norm_num
  refine ⟨hp, hprob, by norm_num, ?_⟩
  rw [hp, hprob, ht]
  norm_num

/-- Literal insertion count distribution from `alg:spasx` lines 6–7 (`tex/myalgo.tex:30-32`)
when an independent fresh uniform `x' ~ Uniform[0, 1)` is used in line 7 after line 6 accepts
with probability `p`. -/
noncomputable def alg2CountPMFFresh (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF ℕ :=
  (bernoulliBoolPMF p hp0 hp1).bind fun accept ↦
    if accept then (binomialCountPMF (k - 1) p hp0 hp1).map (· + 1) else PMF.pure 0

lemma alg2CountPMFFresh_def (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    alg2CountPMFFresh k p hp0 hp1 =
      (bernoulliBoolPMF p hp0 hp1).bind fun accept ↦
        if accept then (binomialCountPMF (k - 1) p hp0 hp1).map (· + 1) else PMF.pure 0 := by
  rw [alg2CountPMFFresh]

@[simp]
lemma alg2CountPMFFresh_apply_zero (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    alg2CountPMFFresh k p hp0 hp1 0 = ENNReal.ofReal (1 - p) := by
  rw [alg2CountPMFFresh_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliBoolPMF_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply, mul_one,
    PMF.map_apply]
  have hzero : (∑' a : ℕ, if 0 = a + 1 then binomialCountPMF (k - 1) p hp0 hp1 a else 0) = 0 := by
    rw [tsum_eq_zero_iff]
    intro a
    exact ite_eq_right (Nat.zero_ne_add_one a)
  rw [show (∑' a : ℕ, _) = (0 : ENNReal) from by convert hzero, mul_zero, zero_add]

@[simp]
lemma alg2CountPMFFresh_apply_succ (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    alg2CountPMFFresh k p hp0 hp1 (r + 1) =
      ENNReal.ofReal (p * (((k - 1).choose r : ℝ) * p ^ r * (1 - p) ^ (k - 1 - r))) := by
  rw [alg2CountPMFFresh_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliBoolPMF_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply]
  rw [ite_eq_right (Nat.succ_ne_zero r), mul_zero, add_zero, PMF.map_apply, tsum_eq_single r]
  · rw [ite_eq_left rfl, binomialCountPMF_apply, ENNReal.ofReal_mul hp0]
  · intro a ha
    exact ite_eq_right fun h ↦ absurd (Nat.succ.inj h).symm ha

/-- Expected per-slot insertion probability `E[n_r / k]` of literal `alg:spasx` lines 6–7 under
independent fresh `x' ~ Uniform[0, 1)`. -/
noncomputable def alg2SlotProbFresh (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ∑ r ∈ Finset.Iic k, ((r : ℝ) / k) * (alg2CountPMFFresh k p hp0 hp1 r).toReal

lemma alg2SlotProbFresh_def (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    alg2SlotProbFresh k p hp0 hp1 =
      ∑ r ∈ Finset.Iic k, ((r : ℝ) / k) * (alg2CountPMFFresh k p hp0 hp1 r).toReal := by
  rw [alg2SlotProbFresh]

private lemma sum_Iic_mul_choose_mul_pow (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.Iic n, (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = (n : ℝ) * p := by
  cases n with
  | zero =>
    rw [show (Finset.Iic 0 : Finset ℕ) = {0} by decide, Finset.sum_singleton]
    simp
  | succ m =>
    have hIic : Finset.Iic (m + 1) = Finset.range (m + 2) := by
      ext r
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    rw [hIic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hrewrite :
        ∑ j ∈ Finset.range (m + 1),
            ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) *
              p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) =
          ((m + 1 : ℕ) : ℝ) * p *
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hchoose :
          ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (Nat.mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq m j).symm
      have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      rw [hsub, pow_succ', mul_assoc ((j + 1 : ℕ) : ℝ), ← mul_assoc ((j + 1 : ℕ) : ℝ), hchoose]
      ring
    have hcbpd :
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
      have hIcc : Finset.range (m + 1) = Finset.Icc 0 m := by
        ext j
        simp only [Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hIcc, ← cbpd_def, cbpd_zero]
    rw [hrewrite, hcbpd, mul_one]

/-- Closed-form expected per-slot insertion probability `(p + (k - 1) * p^2) / k` under literal
`alg:spasx` lines 6–7 with independent fresh `x'`. -/
theorem alg2SlotProbFresh_eq_closed_form {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    alg2SlotProbFresh k p hp0 hp1 = (p + (k - 1 : ℝ) * p ^ 2) / k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [alg2SlotProbFresh_def]
  have hIic : Finset.Iic (m + 1) = Finset.range (m + 2) := by
    ext r
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [hIic, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hrng : Finset.range (m + 1) = Finset.Iic m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_Iic]
    omega
  have hshift :
      ∑ i ∈ Finset.range (m + 1),
          (((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ)) *
            (alg2CountPMFFresh (m + 1) p hp0 hp1 (i + 1)).toReal =
        (p / ((m + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.Iic m,
            ((i : ℝ) + 1) * (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) := by
    rw [hrng, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alg2CountPMFFresh_apply_succ, Nat.add_sub_cancel]
    have hnn : 0 ≤ p * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) :=
      mul_nonneg hp0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
        (pow_nonneg (sub_nonneg.2 hp1) (m - i)))
    rw [ENNReal.toReal_ofReal hnn]
    push_cast
    ring
  have hsplit :
      ∑ i ∈ Finset.Iic m, ((i : ℝ) + 1) * (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) =
        (∑ i ∈ Finset.Iic m, (i : ℝ) * (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) +
          ∑ i ∈ Finset.Iic m, (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hIicIcc : Finset.Iic m = Finset.Icc 0 m := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_Icc]
    omega
  have h1 :
      ∑ i ∈ Finset.Iic m, (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) = 1 := by
    rw [hIicIcc, ← cbpd_def, cbpd_zero]
  rw [hshift, hsplit, sum_Iic_mul_choose_mul_pow m p, h1]
  push_cast
  ring

/-- For every `k ≥ 2` and `0 < p < 1`, the expected slot probability under literal `alg:spasx`
lines 6–7 with fresh `x'` is strictly less than `p` (and hence never equals `p`). -/
theorem alg2SlotProbFresh_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    alg2SlotProbFresh k p hp0.le hp1.le ≠ p := by
  rw [alg2SlotProbFresh_eq_closed_form (by omega) hp0.le hp1.le]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hgap : 0 < ((k : ℝ) - 1) * p * (1 - p) :=
    mul_pos (mul_pos hk1 hp0) (sub_pos.2 hp1)
  have hdiff : (p + (k - 1 : ℝ) * p ^ 2) / k < p := by
    rw [div_lt_iff₀ hkpos]
    linarith
  exact hdiff.ne

/-- Counterexample to literal `alg:spasx` lines 6–7 (`tex/myalgo.tex:30-32`) under independent
fresh `x'`: for `k = 3` and `p = 1 / 2` (batch 2 of `twoBatchCounterStream`), `alg2SlotProbFresh 3
(1 / 2) = 1 / 3 ≠ 1 / 2`. -/
theorem counterexample_alg2_fresh_x :
    let φ_B : Pattern (Fin 2) := ⟨[⟨{1}, by simp⟩], by simp⟩
    let p := batchAcceptProbSWTP NormUtility.freq 0
      (normConst NormUtility.freq 0 (twoBatchCounterStream.batches.take 1))
      twoBatchCounterStream.batches[1]
    p = 1 / 2 ∧
    alg2SlotProbFresh 3 (1 / 2) (by norm_num) (by norm_num) = 1 / 3 ∧
    (1 / 3 : ℝ) ≠ 1 / 2 ∧
    alg2SlotProbFresh 3 (1 / 2) (by norm_num) (by norm_num) ≠
      targetPatternProb NormUtility.freq 0 twoBatchCounterStream φ_B := by
  intro φ_B p
  have hp : p = 1 / 2 := twoBatchCounterStream_batch2_acceptProb
  have ht : targetPatternProb NormUtility.freq 0 twoBatchCounterStream φ_B = 1 / 2 :=
    twoBatchCounterStream_targetProb
  have hprob : alg2SlotProbFresh 3 (1 / 2) (by norm_num) (by norm_num) = 1 / 3 := by
    rw [alg2SlotProbFresh_eq_closed_form (by omega)]
    norm_num
  refine ⟨hp, hprob, by norm_num, ?_⟩
  rw [hprob, ht]
  norm_num

end Alg2Counterexamples

section ComplexityCounterexamples

private def unitItemsetFin1 : Itemset (Fin 1) := ⟨{0}, by simp⟩

private def unitSingletonFin1 : Pattern (Fin 1) := Pattern.singleton unitItemsetFin1

private lemma pattern_le_singleton_zero_fin1 {φ : Pattern (Fin 1)} :
    φ ≤ unitSingletonFin1 ↔ φ = unitSingletonFin1 := by
  constructor
  · intro h
    rw [unitSingletonFin1, Pattern.le_def, Pattern.toList_singleton] at h
    obtain ⟨Y, L, hL⟩ := List.exists_cons_of_ne_nil φ.ne_nil
    rw [hL] at h
    cases h with
    | cons hYX hL' =>
      have hlen : L.length ≤ 0 := by simpa using patternLeList_length_le hL'
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      have hY : Y = unitItemsetFin1 := by
        apply Itemset.ext
        ext x
        have hx0 : x = 0 := Fin.eq_zero x
        subst hx0
        obtain ⟨y, hy⟩ := Y.nonempty
        have hy0 : y = 0 := Fin.eq_zero y
        subst hy0
        simp [unitItemsetFin1, hy]
      apply Pattern.ext
      simp [hL, hY, unitSingletonFin1]
    | skip _ h' =>
      have hlen := patternLeList_length_le h'
      simp at hlen
  · intro h
    subst h
    exact le_rfl

private lemma singleton_zero_fin1_subpatterns :
    subpatterns unitSingletonFin1 = {unitSingletonFin1} := by
  ext ψ
  simp [mem_subpatterns_iff, pattern_le_singleton_zero_fin1]

/-- Unit-weight batch over `Fin 1` with single unweighted singleton pattern `⟨{0}⟩`. -/
def unitSeqBatch : Batch (Fin 1) :=
  [.unweighted unitSingletonFin1]

lemma unitSeqBatch_weight : batchWeight NormUtility.freq unitSeqBatch = 1 := by
  have hlen1 : unitSeqBatch.length = 1 := by simp [unitSeqBatch]
  rw [batchWeight_def, sum_fin_one hlen1, instanceWeight_def]
  simp only [Fin.getElem_fin, unitSeqBatch, List.getElem_singleton,
    StreamInstance.toPattern_unweighted, singleton_zero_fin1_subpatterns,
    Finset.sum_singleton, NormUtility.measure_freq_unweighted le_rfl]

/-- `n`-batch unit-weight sequential stream over `Fin 1` at timestamps `t_i = i + 1`
(`1 ≤ i + 1 ≤ n`). -/
def unitSeqStream (n : ℕ) : DataStream (Fin 1) where
  batches := List.ofFn fun i : Fin n ↦ ⟨(i.1 : ℝ) + 1, unitSeqBatch⟩
  strictMono_time a b hab := by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    linarith [show (a.1 : ℝ) < b.1 from Nat.cast_lt.2 hab]

@[simp]
lemma unitSeqStream_batches_length (n : ℕ) : (unitSeqStream n).batches.length = n := by
  simp [unitSeqStream]

lemma unitSeqStream_batch_time (n : ℕ) (i : ℕ) (hi : i < n) :
    ((unitSeqStream n).batches[i]'(by simpa using hi)).time = (i : ℝ) + 1 := by
  simp [unitSeqStream]

lemma unitSeqStream_batchWeight (n : ℕ) (i : Fin (unitSeqStream n).batches.length) :
    batchWeight NormUtility.freq (unitSeqStream n).batches[i].batch = 1 := by
  simp only [Fin.getElem_fin]
  simp [unitSeqStream, unitSeqBatch_weight]

/-- Exponentially growing-weight `n`-batch stream over `Fin 1` with batch weight `2^i` at
timestamp `t_i = i + 1`. -/
noncomputable def expWeightStream (n : ℕ) : DataStream (Fin 1) where
  batches := List.ofFn fun i : Fin n ↦
    ⟨(i.1 : ℝ) + 1,
      [.weighted ⟨unitItemsetFin1, fun _ ↦ (2 : ℝ) ^ i.1, fun _ _ ↦ by positivity⟩]⟩
  strictMono_time a b hab := by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    linarith [show (a.1 : ℝ) < b.1 from Nat.cast_lt.2 hab]

@[simp]
lemma expWeightStream_batches_length (n : ℕ) : (expWeightStream n).batches.length = n := by
  simp [expWeightStream]

lemma expWeightStream_batchWeight (n : ℕ) (i : Fin (expWeightStream n).batches.length) :
    batchWeight NormUtility.freq (expWeightStream n).batches[i].batch = (2 : ℝ) ^ i.1 := by
  have hlen1 : ((expWeightStream n).batches[i].batch).length = 1 := by
    simp only [Fin.getElem_fin]
    simp [expWeightStream]
  rw [batchWeight_def, sum_fin_one hlen1, instanceWeight_def]
  simp only [Fin.getElem_fin]
  simp only [expWeightStream, List.getElem_ofFn, List.getElem_singleton,
    StreamInstance.toPattern_weighted]
  let tx : WeightedItemset (Fin 1) :=
    ⟨unitItemsetFin1, fun _ ↦ (2 : ℝ) ^ i.1, fun _ _ ↦ by positivity⟩
  change ∑ φ ∈ subpatterns unitSingletonFin1, NormUtility.freq.measure φ (.weighted tx) =
    (2 : ℝ) ^ i.1
  rw [singleton_zero_fin1_subpatterns, Finset.sum_singleton, NormUtility.measure_hui_weighted,
    StreamInstance.unitUtility_weighted]
  simp [unitSingletonFin1, unitItemsetFin1, tx]

private lemma sum_fin_ite_pos_const {n : ℕ} (c : ℝ) :
    (∑ i : Fin n, (if 0 < i.1 then c else 0)) = ((n - 1 : ℕ) : ℝ) * c := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp

private lemma sum_fin_rev_pow (m : ℕ) (r : ℝ) :
    (∑ j : Fin (m + 1), r ^ (m - j.1)) = ∑ j ∈ Finset.range (m + 1), r ^ j := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Equiv.sum_comp Fin.revPerm fun j : Fin (m + 1) ↦ r ^ (m - j.1)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

private lemma pow_le_self_of_nonneg_le_one {x : ℝ} {k : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hk : 1 ≤ k) : x ^ k ≤ x := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk) with ⟨m, rfl⟩
  rw [pow_succ]
  exact mul_le_of_le_one_left hx0 (pow_le_one₀ hx0 hx1)

lemma unitSeqStream_damped_stepAcceptProb_gt {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (i : Fin (unitSeqStream n).batches.length) :
    1 - Real.exp (-ε) < stepAcceptProb NormUtility.freq ε (unitSeqStream n) i := by
  rw [stepAcceptProb_eq_div_sum, unitSeqStream_batchWeight]
  let r : ℝ := Real.exp (-ε)
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - r := sub_pos.2 hrlt
  have hsum_eq :
      (∑ j : Fin (i.1 + 1),
          batchWeight NormUtility.freq (unitSeqStream n).batches[j.1].batch *
            damping ε (unitSeqStream n).batches[i].time (unitSeqStream n).batches[j.1].time) =
        ∑ j ∈ Finset.range (i.1 + 1), r ^ j := by
    calc
      (∑ j : Fin (i.1 + 1),
          batchWeight NormUtility.freq (unitSeqStream n).batches[j.1].batch *
            damping ε (unitSeqStream n).batches[i].time (unitSeqStream n).batches[j.1].time)
        = ∑ j : Fin (i.1 + 1), r ^ (i.1 - j.1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjD : j.1 < (unitSeqStream n).batches.length :=
            lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)
          have hbw := unitSeqStream_batchWeight n ⟨j.1, hjD⟩
          simp only [Fin.getElem_fin] at hbw
          rw [hbw, one_mul]
          have hi_n : i.1 < n := by simpa using i.isLt
          have hj_n : j.1 < n := by simpa using hjD
          have hti : (unitSeqStream n).batches[i].time = (i.1 : ℝ) + 1 :=
            unitSeqStream_batch_time n i.1 hi_n
          have htj : (unitSeqStream n).batches[j.1].time = (j.1 : ℝ) + 1 :=
            unitSeqStream_batch_time n j.1 hj_n
          have hjle : j.1 ≤ i.1 := Nat.le_of_lt_succ j.isLt
          rw [damping_def, hti, htj]
          rw [show -(((i.1 : ℝ) + 1) - ((j.1 : ℝ) + 1)) * ε = ((i.1 - j.1 : ℕ) : ℝ) * (-ε) by
            rw [Nat.cast_sub hjle]; ring, Real.exp_nat_mul]
      _ = ∑ j ∈ Finset.range (i.1 + 1), r ^ j := sum_fin_rev_pow i.1 r
  have hgeom : (1 - r) * (∑ j ∈ Finset.range (i.1 + 1), r ^ j) = 1 - r ^ (i.1 + 1) := by
    have hmul := geom_sum_mul r (i.1 + 1)
    nlinarith
  have hsum_pos : 0 < ∑ j ∈ Finset.range (i.1 + 1), r ^ j := by
    have hge : 1 ≤ ∑ j ∈ Finset.range (i.1 + 1), r ^ j := by
      have h0 : r ^ 0 ≤ ∑ j ∈ Finset.range (i.1 + 1), r ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg hrpos.le j) (Finset.mem_range.2 (Nat.succ_pos _))
      simpa using h0
    linarith
  have hlt_inv : ∑ j ∈ Finset.range (i.1 + 1), r ^ j < 1 / (1 - r) := by
    rw [lt_div_iff₀ h1r, mul_comm, hgeom]
    linarith [pow_pos hrpos (i.1 + 1)]
  rw [hsum_eq]
  change 1 - r < 1 / ∑ j ∈ Finset.range (i.1 + 1), r ^ j
  rw [lt_div_iff₀ hsum_pos]
  rw [lt_div_iff₀ h1r] at hlt_inv
  linarith

lemma unitSeqStream_damped_insertions_ge (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((n - 1 : ℕ) : ℝ) * (k : ℝ) * (1 - Real.exp (-ε)) ≤
      expectedPostInitInsertions NormUtility.freq ε k (unitSeqStream n) := by
  rw [expectedPostInitInsertions_def]
  calc
    ((n - 1 : ℕ) : ℝ) * (k : ℝ) * (1 - Real.exp (-ε))
      = ((n - 1 : ℕ) : ℝ) * ((k : ℝ) * (1 - Real.exp (-ε))) := by ring
    _ = ∑ i : Fin (unitSeqStream n).batches.length,
          (if 0 < i.1 then (k : ℝ) * (1 - Real.exp (-ε)) else 0) := by
        rw [sum_fin_ite_pos_const, unitSeqStream_batches_length]
    _ ≤ ∑ i : Fin (unitSeqStream n).batches.length,
          (if 0 < i.1 then (k : ℝ) * stepAcceptProb NormUtility.freq ε (unitSeqStream n) i
          else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · exact mul_le_mul_of_nonneg_left
            (unitSeqStream_damped_stepAcceptProb_gt hε i).le (Nat.cast_nonneg k)
        · exact le_rfl

lemma unitSeqStream_damped_acceptedBatches_ge (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ((n - 1 : ℕ) : ℝ) * (1 - Real.exp (-ε)) ≤
      expectedPostInitAcceptedBatches NormUtility.freq ε k (unitSeqStream n) := by
  rw [expectedPostInitAcceptedBatches_def]
  calc
    ((n - 1 : ℕ) : ℝ) * (1 - Real.exp (-ε))
      = ∑ i : Fin (unitSeqStream n).batches.length, (if 0 < i.1 then 1 - Real.exp (-ε) else 0) := by
        rw [sum_fin_ite_pos_const, unitSeqStream_batches_length]
    _ ≤ ∑ i : Fin (unitSeqStream n).batches.length,
          (if 0 < i.1 then 1 - (1 - stepAcceptProb NormUtility.freq ε (unitSeqStream n) i) ^ k
          else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have hp1 := stepAcceptProb_le_one NormUtility.freq ε (unitSeqStream n) i
          have hpow : (1 - stepAcceptProb NormUtility.freq ε (unitSeqStream n) i) ^ k ≤
              1 - stepAcceptProb NormUtility.freq ε (unitSeqStream n) i :=
            pow_le_self_of_nonneg_le_one (sub_nonneg.2 hp1)
              (sub_le_self _ (stepAcceptProb_nonneg NormUtility.freq ε (unitSeqStream n) i)) hk
          linarith [unitSeqStream_damped_stepAcceptProb_gt hε i]
        · exact le_rfl

private lemma expWeightStream_sum_pow (m : ℕ) :
    (∑ j : Fin (m + 1), (2 : ℝ) ^ j.1) = (2 : ℝ) ^ (m + 1) - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul (2 : ℝ) (m + 1)
  linarith

lemma expWeightStream_stepAcceptProb_gt (n : ℕ) (i : Fin (expWeightStream n).batches.length) :
    (1 / 2 : ℝ) < stepAcceptProb NormUtility.freq 0 (expWeightStream n) i := by
  rw [stepAcceptProb_eq_div_sum, expWeightStream_batchWeight]
  have hsum :
      (∑ j : Fin (i.1 + 1),
          batchWeight NormUtility.freq (expWeightStream n).batches[j.1].batch *
            damping 0 (expWeightStream n).batches[i].time
              (expWeightStream n).batches[j.1].time) = (2 : ℝ) ^ (i.1 + 1) - 1 := by
    calc
      (∑ j : Fin (i.1 + 1),
          batchWeight NormUtility.freq (expWeightStream n).batches[j.1].batch *
            damping 0 (expWeightStream n).batches[i].time
              (expWeightStream n).batches[j.1].time)
        = ∑ j : Fin (i.1 + 1), (2 : ℝ) ^ j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjD : j.1 < (expWeightStream n).batches.length :=
            lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)
          rw [damping_zero_factor, mul_one]
          exact expWeightStream_batchWeight n ⟨j.1, hjD⟩
      _ = (2 : ℝ) ^ (i.1 + 1) - 1 := expWeightStream_sum_pow i.1
  rw [hsum]
  have hden : 0 < (2 : ℝ) ^ (i.1 + 1) - 1 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
      have : (2 : ℕ) ≤ 2 ^ (i.1 + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_pos i.1)
      exact_mod_cast this
    linarith
  rw [lt_div_iff₀ hden]
  have hpow2 : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by ring
  linarith

lemma expWeightStream_insertions_ge (n k : ℕ) :
    ((n - 1 : ℕ) : ℝ) * ((k : ℝ) / 2) ≤
      expectedPostInitInsertions NormUtility.freq 0 k (expWeightStream n) := by
  rw [expectedPostInitInsertions_def]
  calc
    ((n - 1 : ℕ) : ℝ) * ((k : ℝ) / 2)
      = ∑ i : Fin (expWeightStream n).batches.length, (if 0 < i.1 then (k : ℝ) / 2 else 0) := by
        rw [sum_fin_ite_pos_const, expWeightStream_batches_length]
    _ ≤ ∑ i : Fin (expWeightStream n).batches.length,
          (if 0 < i.1 then (k : ℝ) * stepAcceptProb NormUtility.freq 0 (expWeightStream n) i
          else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have h := (expWeightStream_stepAcceptProb_gt n i).le
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        · exact le_rfl

lemma expWeightStream_acceptedBatches_ge (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((n - 1 : ℕ) : ℝ) / 2 ≤
      expectedPostInitAcceptedBatches NormUtility.freq 0 k (expWeightStream n) := by
  rw [expectedPostInitAcceptedBatches_def]
  calc
    ((n - 1 : ℕ) : ℝ) / 2
      = ((n - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by ring
    _ = ∑ i : Fin (expWeightStream n).batches.length, (if 0 < i.1 then (1 / 2 : ℝ) else 0) := by
        rw [sum_fin_ite_pos_const, expWeightStream_batches_length]
    _ ≤ ∑ i : Fin (expWeightStream n).batches.length,
          (if 0 < i.1 then 1 - (1 - stepAcceptProb NormUtility.freq 0 (expWeightStream n) i) ^ k
          else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have hp1 := stepAcceptProb_le_one NormUtility.freq 0 (expWeightStream n) i
          have hpow : (1 - stepAcceptProb NormUtility.freq 0 (expWeightStream n) i) ^ k ≤
              1 - stepAcceptProb NormUtility.freq 0 (expWeightStream n) i :=
            pow_le_self_of_nonneg_le_one (sub_nonneg.2 hp1)
              (sub_le_self _ (stepAcceptProb_nonneg NormUtility.freq 0 (expWeightStream n) i)) hk
          linarith [expWeightStream_stepAcceptProb_gt n i]
        · exact le_rfl

private lemma sq_le_two_pow_sub_one {m : ℕ} (hm : 5 ≤ m) : m ^ 2 ≤ 2 ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h2 : 2 * t + 1 ≤ t ^ 2 := by nlinarith
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    calc
      (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) := by ring
      _ ≤ 2 * t ^ 2 := by omega
      _ ≤ 2 * (2 ^ t - 1) := by omega
      _ ≤ 2 ^ (t + 1) - 1 := by
        rw [pow_succ']
        omega

private lemma exists_two_pow_beats_log_pair {k : ℕ} (hk : 1 ≤ k)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (B₁ B₂ : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let n : ℕ := k * 2 ^ m
      k < n ∧
      B₁ * Real.log ((n : ℝ) / k) < ((n - 1 : ℕ) : ℝ) * a₁ ∧
      B₂ * Real.log ((n : ℝ) / k) < ((n - 1 : ℕ) : ℝ) * a₂ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (B₁ / a₁) (B₂ / a₂))
  let m : ℕ := max K 5
  have hm5 : 5 ≤ m := le_max_right K 5
  have hm1 : 1 ≤ m := by omega
  have hKm : K ≤ m := le_max_left K 5
  refine ⟨m, hm1, ?_⟩
  dsimp only
  have h2m : 2 ≤ 2 ^ m := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
    simpa using this
  have hkn : k < k * 2 ^ m := lt_mul_of_one_lt_right hk (by omega)
  have hdiv : ((k * 2 ^ m : ℕ) : ℝ) / (k : ℝ) = (2 : ℝ) ^ m := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    push_cast
    field_simp [hk0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_eq : Real.log (((k * 2 ^ m : ℕ) : ℝ) / k) = (m : ℝ) * Real.log 2 := by
    rw [hdiv, Real.log_pow]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlog_nonneg : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 hlog2_pos.le
  have hlog_le_m : (m : ℝ) * Real.log 2 ≤ m := by nlinarith
  have hsq : (m : ℝ) ^ 2 ≤ ((k * 2 ^ m - 1 : ℕ) : ℝ) := by
    have hm_le : m ^ 2 ≤ k * 2 ^ m - 1 := by
      have hk1 : 2 ^ m ≤ k * 2 ^ m := Nat.le_mul_of_pos_left (2 ^ m) hk
      exact (sq_le_two_pow_sub_one hm5).trans (Nat.sub_le_sub_right hk1 1)
    exact_mod_cast hm_le
  have hratio_m : ∀ {B a : ℝ}, 0 < a → B / a < K → B * ((m : ℝ) * Real.log 2) <
      ((k * 2 ^ m - 1 : ℕ) : ℝ) * a := by
    intro B a ha hBa
    have hBm : (B / a) * (m : ℝ) < (m : ℝ) ^ 2 := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hBK : B / a < (m : ℝ) := lt_of_lt_of_le hBa (by exact_mod_cast hKm)
      nlinarith
    have hB_le : (B / a) * ((m : ℝ) * Real.log 2) < ((k * 2 ^ m - 1 : ℕ) : ℝ) := by
      by_cases hB0 : 0 ≤ B
      · have hBa0 : 0 ≤ B / a := div_nonneg hB0 ha.le
        have h1 : (B / a) * ((m : ℝ) * Real.log 2) ≤ (B / a) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_m hBa0
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hBm hsq)
      · push Not at hB0
        have h1 : (B / a) * ((m : ℝ) * Real.log 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hB0.le ha.le) hlog_nonneg
        have h2 : (0 : ℝ) < ((k * 2 ^ m - 1 : ℕ) : ℝ) := by
          have : 0 < k * 2 ^ m - 1 := by omega
          exact_mod_cast this
        exact lt_of_le_of_lt h1 h2
    calc
      B * ((m : ℝ) * Real.log 2) = ((B / a) * ((m : ℝ) * Real.log 2)) * a := by
        field_simp [ha.ne']
      _ < ((k * 2 ^ m - 1 : ℕ) : ℝ) * a := mul_lt_mul_of_pos_right hB_le ha
  refine ⟨hkn, ?_, ?_⟩
  · rw [hlog_eq]
    exact hratio_m ha₁ (lt_of_le_of_lt (le_max_left _ _) hK)
  · rw [hlog_eq]
    exact hratio_m ha₂ (lt_of_le_of_lt (le_max_right _ _) hK)

/-- Counterexample to `tex/analysis.tex:56-60` under damped windows (`ε > 0`): for any `0 < ε`,
`k ≥ 1`, and constant `C`, `unitSeqStream n` satisfies every positivity assumption while its
expected insertions and accepted batches grow linearly (`Ω(k |D|)` and `Ω(|D|)`), exceeding
`C * k^2 * log(|D|/k)` and `C * k * log(|D|/k)`. -/
theorem counterexample_complexity_damped {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ D : DataStream (Fin 1),
      k < D.batches.length ∧
      (∀ i : Fin D.batches.length, 0 < batchWeight NormUtility.freq D.batches[i].batch) ∧
      C * ((k : ℝ) ^ 2 * Real.log ((D.batches.length : ℝ) / k)) <
        expectedPostInitInsertions NormUtility.freq ε k D ∧
      C * ((k : ℝ) * Real.log ((D.batches.length : ℝ) / k)) <
        expectedPostInitAcceptedBatches NormUtility.freq ε k D := by
  have h1e : 0 < 1 - Real.exp (-ε) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha₁ : 0 < (k : ℝ) * (1 - Real.exp (-ε)) := mul_pos hkpos h1e
  obtain ⟨m, _, hkn, hlt₁, hlt₂⟩ := exists_two_pow_beats_log_pair hk ha₁ h1e
    (C * (k : ℝ) ^ 2) (C * (k : ℝ))
  let n : ℕ := k * 2 ^ m
  refine ⟨unitSeqStream n, by simpa using hkn, fun i ↦ by rw [unitSeqStream_batchWeight]; norm_num,
    ?_, ?_⟩
  · simp only [unitSeqStream_batches_length]
    calc
      C * ((k : ℝ) ^ 2 * Real.log ((n : ℝ) / k))
        = (C * (k : ℝ) ^ 2) * Real.log ((n : ℝ) / k) := by ring
      _ < ((n - 1 : ℕ) : ℝ) * ((k : ℝ) * (1 - Real.exp (-ε))) := hlt₁
      _ ≤ expectedPostInitInsertions NormUtility.freq ε k (unitSeqStream n) := by
          have h := unitSeqStream_damped_insertions_ge n k hε
          linarith
  · simp only [unitSeqStream_batches_length]
    calc
      C * ((k : ℝ) * Real.log ((n : ℝ) / k))
        = (C * (k : ℝ)) * Real.log ((n : ℝ) / k) := by ring
      _ < ((n - 1 : ℕ) : ℝ) * (1 - Real.exp (-ε)) := hlt₂
      _ ≤ expectedPostInitAcceptedBatches NormUtility.freq ε k (unitSeqStream n) :=
          unitSeqStream_damped_acceptedBatches_ge n hk hε

/-- Counterexample to `tex/analysis.tex:56-60` under landmark windows (`ε = 0`) with growing
weights: `expWeightStream n` has strictly positive batch weights `2^i > 0`, yet its expected
insertions and accepted batches grow linearly (`Ω(k |D|)` and `Ω(|D|)`), exceeding
`C * k^2 * log(|D|/k)` and `C * k * log(|D|/k)`. -/
theorem counterexample_complexity_growing_weights {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ D : DataStream (Fin 1),
      k < D.batches.length ∧
      (∀ i : Fin D.batches.length, 0 < batchWeight NormUtility.freq D.batches[i].batch) ∧
      C * ((k : ℝ) ^ 2 * Real.log ((D.batches.length : ℝ) / k)) <
        expectedPostInitInsertions NormUtility.freq 0 k D ∧
      C * ((k : ℝ) * Real.log ((D.batches.length : ℝ) / k)) <
        expectedPostInitAcceptedBatches NormUtility.freq 0 k D := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha₁ : 0 < (k : ℝ) / 2 := by positivity
  have ha₂ : 0 < (1 : ℝ) / 2 := by norm_num
  obtain ⟨m, _, hkn, hlt₁, hlt₂⟩ := exists_two_pow_beats_log_pair hk ha₁ ha₂
    (C * (k : ℝ) ^ 2) (C * (k : ℝ))
  let n : ℕ := k * 2 ^ m
  refine ⟨expWeightStream n, by simpa using hkn, fun i ↦ by
    rw [expWeightStream_batchWeight]
    positivity, ?_, ?_⟩
  · simp only [expWeightStream_batches_length]
    calc
      C * ((k : ℝ) ^ 2 * Real.log ((n : ℝ) / k))
        = (C * (k : ℝ) ^ 2) * Real.log ((n : ℝ) / k) := by ring
      _ < ((n - 1 : ℕ) : ℝ) * ((k : ℝ) / 2) := hlt₁
      _ ≤ expectedPostInitInsertions NormUtility.freq 0 k (expWeightStream n) :=
          expWeightStream_insertions_ge n k
  · simp only [expWeightStream_batches_length]
    calc
      C * ((k : ℝ) * Real.log ((n : ℝ) / k))
        = (C * (k : ℝ)) * Real.log ((n : ℝ) / k) := by ring
      _ < ((n - 1 : ℕ) : ℝ) * (1 / 2) := hlt₂
      _ = ((n - 1 : ℕ) : ℝ) / 2 := by ring
      _ ≤ expectedPostInitAcceptedBatches NormUtility.freq 0 k (expWeightStream n) :=
          expWeightStream_acceptedBatches_ge n hk

/-- Discrepancies on equal-weight landmark streams (`ε = 0`, constant unit weight) for the
`k^2 log(|D|/k)` formula at `tex/analysis.tex:56-60`:
1. When `|D| = 2 < k = 3`, `k^2 log(|D|/k) < 0` while expected insertions equal `3 / 2 > 0`.
2. Even when `|D| = k^2 > k`, `k^2 log(|D|/k)` overestimates the true `Θ(k log |D|)` rate
   (`k (H_n - 1)`) by an arbitrarily large factor `M` as `k` grows. -/
theorem counterexample_complexity_landmark_spurious_k (M : ℝ) :
    (let D₂ := unitSeqStream 2
     (∀ i : Fin D₂.batches.length, 0 < batchWeight NormUtility.freq D₂.batches[i].batch) ∧
     expectedPostInitInsertions NormUtility.freq 0 3 D₂ = 3 / 2 ∧
     (3 : ℝ) ^ 2 * Real.log ((D₂.batches.length : ℝ) / 3) < 0) ∧
    (∃ k : ℕ, 2 ≤ k ∧
      let D := unitSeqStream (k ^ 2)
      k < D.batches.length ∧
      (∀ i : Fin D.batches.length, 0 < batchWeight NormUtility.freq D.batches[i].batch) ∧
      0 < expectedPostInitInsertions NormUtility.freq 0 k D ∧
      M * expectedPostInitInsertions NormUtility.freq 0 k D <
        (k : ℝ) ^ 2 * Real.log ((D.batches.length : ℝ) / k)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i ↦ by rw [unitSeqStream_batchWeight]; norm_num, ?_, ?_⟩
    · have hne : (unitSeqStream 2).batches ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, unitSeqStream_batches_length]
        norm_num
      have h := (expectedPostInitInsertions_landmark_const NormUtility.freq 3 (unitSeqStream 2)
        hne (by norm_num : (0 : ℝ) < 1) (unitSeqStream_batchWeight 2)).1
      simp only [unitSeqStream_batches_length] at h
      have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
        norm_num [harmonic_succ, harmonic_zero]
      rw [h, hh2]
      norm_num
    · simp only [unitSeqStream_batches_length]
      have hlog : Real.log ((2 : ℝ) / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
  · obtain ⟨k0, hk0⟩ := exists_nat_gt (2 * M)
    let k : ℕ := max k0 2
    have hk2 : 2 ≤ k := le_max_right k0 2
    have hkk0 : k0 ≤ k := le_max_left k0 2
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2M : 2 * M < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast hkk0)
    let D := unitSeqStream (k ^ 2)
    have hklt : k < D.batches.length := by
      simp only [D, unitSeqStream_batches_length]
      nlinarith
    have hne : D.batches ≠ [] := by
      rw [← List.length_pos_iff_ne_nil]
      omega
    have hmark := expectedPostInitInsertions_landmark_const NormUtility.freq k D hne
      (by norm_num : (0 : ℝ) < 1) (unitSeqStream_batchWeight (k ^ 2))
    have hlen : (D.batches.length : ℝ) = (k : ℝ) ^ 2 := by
      simp [D]
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hpos_ins : 0 < expectedPostInitInsertions NormUtility.freq 0 k D := by
      have hi1 : 1 < D.batches.length := by
        simp only [D, unitSeqStream_batches_length]
        nlinarith
      let idx : Fin D.batches.length := ⟨1, hi1⟩
      have hterm : (k : ℝ) * stepAcceptProb NormUtility.freq 0 D idx ≤
          expectedPostInitInsertions NormUtility.freq 0 k D := by
        rw [expectedPostInitInsertions_def]
        have hle := Finset.single_le_sum (f := fun i : Fin D.batches.length ↦
          if 0 < i.1 then (k : ℝ) * stepAcceptProb NormUtility.freq 0 D i else 0)
          (fun i _ ↦ by
            split_ifs
            · exact mul_nonneg (Nat.cast_nonneg k) (stepAcceptProb_nonneg _ _ _ _)
            · exact le_rfl)
          (Finset.mem_univ idx)
        simpa [idx] using hle
      have hstep : stepAcceptProb NormUtility.freq 0 D idx = 1 / 2 := by
        rw [stepAcceptProb_landmark_eq_inv (by norm_num : (0 : ℝ) < 1)
          (unitSeqStream_batchWeight (k ^ 2)) idx]
        norm_num [idx]
      rw [hstep] at hterm
      linarith
    have hup : expectedPostInitInsertions NormUtility.freq 0 k D ≤ 2 * (k : ℝ) * Real.log k := by
      have h2 := hmark.2.2
      rw [hlen, Real.log_pow] at h2
      push_cast at h2
      linarith
    have hrhs : (k : ℝ) ^ 2 * Real.log ((D.batches.length : ℝ) / k) =
        (k : ℝ) ^ 2 * Real.log k := by
      rw [hlen, show (k : ℝ) ^ 2 / (k : ℝ) = k by field_simp [hkpos.ne']]
    refine ⟨k, hk2, hklt, fun i ↦ by rw [unitSeqStream_batchWeight]; norm_num, hpos_ins, ?_⟩
    rw [hrhs]
    by_cases hM0 : 0 ≤ M
    · have h1 : M * expectedPostInitInsertions NormUtility.freq 0 k D ≤
          M * (2 * (k : ℝ) * Real.log k) := mul_le_mul_of_nonneg_left hup hM0
      have h2 : M * (2 * (k : ℝ) * Real.log k) < (k : ℝ) ^ 2 * Real.log k := by
        calc
          M * (2 * (k : ℝ) * Real.log k) = (2 * M) * ((k : ℝ) * Real.log k) := by ring
          _ < (k : ℝ) * ((k : ℝ) * Real.log k) :=
              mul_lt_mul_of_pos_right h2M (mul_pos hkpos hlogk)
          _ = (k : ℝ) ^ 2 * Real.log k := by ring
      exact lt_of_le_of_lt h1 h2
    · push Not at hM0
      have hneg : M * expectedPostInitInsertions NormUtility.freq 0 k D < 0 :=
        mul_neg_of_neg_of_pos hM0 hpos_ins
      have hrpos : 0 < (k : ℝ) ^ 2 * Real.log k := mul_pos (sq_pos_of_pos hkpos) hlogk
      exact hneg.trans hrpos

end ComplexityCounterexamples

end Papers.arxiv_2411_00074
