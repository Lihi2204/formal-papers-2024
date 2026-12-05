module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Explicit construction of recurrent neural networks effectively approximating discrete
   dynamical systems", arXiv:2409.19278 (v1), https://arxiv.org/abs/2409.19278. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19278.Discretization

/-!
# Key-Value Dictionary, Symbolic Trajectory Rollout, and Lyapunov Error Estimate

Formalizes Section 2 (lines 229–321) of Nakayama--Yoneda (`arXiv:2409.19278v1`):

- Finite key-value dictionary $\{(\sigma_n^K, a_{k(n)}^K)\}_{n=1}^N$ (eqs. (6) and (7)) enumerating
  all distinct length-$L$ quantized patterns $(\bar{y}_K(t-1), \dots, \bar{y}_K(t-L))$ appearing
  for $t \in \mathbb{Z}_{\le 0}$, proving $1 \le N \le K^L$.
- Well-definedness of the inductive symbolic time series $y^*(t)$ ($t \ge -L$, lines 259–273),
  using backward recursivity (`IsRecursiveTimeSeries L y`) and initial midpoint avoidance
  (`ValidGrid.not_midpoint`, eq. (4)) to show that every length-$L$ lookback window
  $(y^*(t-1), \dots, y^*(t-L))$ for $t \ge 0$ lies in the dictionary.
- One-step delay-vector matching (eq. (8), lines 287–296) and inductive Lyapunov stability bound
  (`abs_symbolicSeries_sub_le`, lines 298–320):
  $|y^*(t) - y(t)| \le \|Y^*_t - Y_t\|_2 \le (2t + 1) e^{\lambda t} \sqrt{L}\,\delta$ for all
  $t \ge 0$.

## Source correspondence

- `main.tex` Section 2, eqs. (6) and (7) (lines 229–254): `ValidGrid.dictSize`, `ValidGrid.keyIdx`,
  `ValidGrid.keyReal`, `ValidGrid.valIdx`, `ValidGrid.valReal`, `ValidGrid.dictSize_pos`,
  `ValidGrid.dictSize_le`, `ValidGrid.exists_keyIdx_eq_trainPatternIdx`,
  `ValidGrid.exists_trainTime_of_keyIdx`.
- `main.tex` Section 2 (lines 259–273):
  `ValidGrid.symbolicSeries`, `ValidGrid.symbolicDictIdx`,
  `ValidGrid.symbolicSeries_eq_quantizeSeries_of_nonpos`, `ValidGrid.symbolicSeries_nonneg_eq`,
  `ValidGrid.symbolicSeries_lookback_eq`.
- `main.tex` Section 2, eq. (8) (lines 275–320): `ValidGrid.exists_step_window_match`,
  `ValidGrid.norm_delayVec_symbolicSeries_sub_le`, `ValidGrid.abs_symbolicSeries_sub_le`.
-/

public section

open Filter Set

namespace Papers.arxiv_2409_19278

section Dictionary

/-- The quantized length-$L$ lookback pattern index
$l \mapsto \mathrm{quantizeIdx}(\bar{y}_K(t - (l + 1)))$ at time $t \in \mathbb{Z}$. -/
noncomputable def ValidGrid.trainPatternIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (t : ℤ) : Fin L → Fin K :=
  fun l ↦ G.quantizeIdx hK (y (t - (l.1 + 1 : ℕ)))

/-- Real-valued quantized length-$L$ lookback pattern $\ell \mapsto \bar{y}_K(t - \ell)$
($\ell = 1, \dots, L$) at time $t \in \mathbb{Z}$. -/
noncomputable def ValidGrid.trainPattern {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (t : ℤ) : Fin L → ℝ :=
  fun l ↦ G.pts (G.trainPatternIdx hK t l)

/-- Set of all quantized length-$L$ patterns realized at non-positive times $t \le 0$. -/
def ValidGrid.realizedPatternSet {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) : Set (Fin L → Fin K) :=
  {p | ∃ t : ℤ, t ≤ 0 ∧ G.trainPatternIdx hK t = p}

/-- Finite set of distinct quantized length-$L$ patterns realized at times $t \le 0$. -/
noncomputable def ValidGrid.realizedPatterns {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) : Finset (Fin L → Fin K) :=
  (Set.toFinite (G.realizedPatternSet hK)).toFinset

/-- Number $N$ of distinct dictionary patterns realized on $t \in \mathbb{Z}_{\le 0}$. -/
noncomputable def ValidGrid.dictSize {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) : ℕ :=
  (G.realizedPatterns hK).card

/-- Every training pattern at $t \le 0$ belongs to `G.realizedPatterns hK`. -/
lemma ValidGrid.trainPatternIdx_mem_realizedPatterns {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {t : ℤ} (ht : t ≤ 0) :
    G.trainPatternIdx hK t ∈ G.realizedPatterns hK := by
  rw [ValidGrid.realizedPatterns, Set.Finite.mem_toFinset]
  exact ⟨t, ht, rfl⟩

/-- Every element of `G.realizedPatterns hK` is realized at some time $t \le 0$. -/
lemma ValidGrid.exists_trainTime_of_mem_realizedPatterns {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {p : Fin L → Fin K}
    (hp : p ∈ G.realizedPatterns hK) :
    ∃ t : ℤ, t ≤ 0 ∧ G.trainPatternIdx hK t = p := by
  rw [ValidGrid.realizedPatterns, Set.Finite.mem_toFinset] at hp
  exact hp

/-- At least one dictionary pattern is realized ($1 \le N$), witnessed at $t = 0$. -/
theorem ValidGrid.dictSize_pos {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    1 ≤ G.dictSize hK := by
  have hmem : G.trainPatternIdx hK 0 ∈ G.realizedPatterns hK :=
    G.trainPatternIdx_mem_realizedPatterns hK le_rfl
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- The dictionary size satisfies $N \le K^L$. -/
theorem ValidGrid.dictSize_le {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    G.dictSize hK ≤ K ^ L := by
  have hle := Finset.card_le_univ (G.realizedPatterns hK)
  simpa [ValidGrid.dictSize, Fintype.card_fun, Fintype.card_fin] using hle

/-- Canonical enumeration `realizedPatterns ≃ Fin N` of the dictionary keys. -/
noncomputable def ValidGrid.patternEquiv {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    G.realizedPatterns hK ≃ Fin (G.dictSize hK) :=
  (G.realizedPatterns hK).equivFin

/-- Grid-index representation of the $n$-th dictionary key $\sigma_n^K$. -/
noncomputable def ValidGrid.keyIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) : Fin L → Fin K :=
  ((G.patternEquiv hK).symm n).1

/-- Real-valued $n$-th dictionary key $\sigma_n^K(\ell) \in \{a_1^K, \dots, a_K^K\}$
($\ell = 1, \dots, L$, indexed by `Fin L`). -/
noncomputable def ValidGrid.keyReal {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) : ℝ :=
  G.pts (G.keyIdx hK n l)

/-- Definitional formula for `ValidGrid.keyReal`. -/
lemma ValidGrid.keyReal_def {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) :
    G.keyReal hK n l = G.pts (G.keyIdx hK n l) := by
  rfl

/-- Distinct dictionary indices give distinct index patterns `keyIdx`. -/
lemma ValidGrid.keyIdx_injective {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Function.Injective (G.keyIdx hK) := by
  intro n₁ n₂ heq
  apply (G.patternEquiv hK).symm.injective
  exact Subtype.ext heq

/-- Distinct dictionary indices give distinct real-valued patterns `keyReal`. -/
theorem ValidGrid.keyReal_injective {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Function.Injective (G.keyReal hK) := by
  intro n₁ n₂ heq
  apply G.keyIdx_injective hK
  funext l
  exact G.strictMono.injective (congrFun heq l)

/-- Every entry $\sigma_n^K(\ell)$ of a dictionary key is nonzero. -/
lemma ValidGrid.keyReal_ne_zero {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) :
    G.keyReal hK n l ≠ 0 :=
  G.ne_zero _

/-- Non-degeneracy across distinct dictionary keys: for $i \ne j$,
$\sum_{\ell=1}^L \sigma_j^K(\ell) / \sigma_i^K(\ell) \ne L$. -/
theorem ValidGrid.keyReal_sum_div_ne {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {i j : Fin (G.dictSize hK)} (hij : i ≠ j) :
    ∑ l : Fin L, G.keyReal hK j l / G.keyReal hK i l ≠ (L : ℝ) :=
  G.sum_div_ne _ _ (fun h ↦ hij (G.keyIdx_injective hK h))

/-- First condition of `\eqref{all patterns}`: for every $t \in \mathbb{Z}_{\le 0}$, there exists
$n \in \{1, \dots, N\}$ such that $\sigma_n^K(\ell) = \bar{y}_K(t - \ell)$ for all
$\ell = 1, \dots, L$. -/
theorem ValidGrid.exists_keyIdx_eq_trainPatternIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {t : ℤ} (ht : t ≤ 0) :
    ∃ n : Fin (G.dictSize hK), G.keyIdx hK n = G.trainPatternIdx hK t := by
  let p : G.realizedPatterns hK :=
    ⟨G.trainPatternIdx hK t, G.trainPatternIdx_mem_realizedPatterns hK ht⟩
  refine ⟨G.patternEquiv hK p, ?_⟩
  simp [ValidGrid.keyIdx, p]

/-- Second condition of `\eqref{all patterns}`: for every $n \in \{1, \dots, N\}$, there exists
$t' \in \mathbb{Z}_{\le 0}$ realizing $\sigma_n^K$. -/
theorem ValidGrid.exists_trainTime_of_keyIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) :
    ∃ t' : ℤ, t' ≤ 0 ∧ G.trainPatternIdx hK t' = G.keyIdx hK n :=
  G.exists_trainTime_of_mem_realizedPatterns hK ((G.patternEquiv hK).symm n).2

/-- Chosen training witness time $t'(n) \le 0$ for dictionary entry $n$ (`\eqref{next value}`),
taking $t'(n) = 0$ on the initial pattern at $t = 0$ so that $y^*(0) = \bar{y}_K(0)$. -/
noncomputable def ValidGrid.witnessTime {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) : ℤ := by
  classical
  exact if _h0 : G.keyIdx hK n = G.trainPatternIdx hK 0 then 0
    else Classical.choose (G.exists_trainTime_of_keyIdx hK n)

/-- The witness time $t'(n)$ satisfies $t'(n) \le 0$. -/
lemma ValidGrid.witnessTime_nonpos {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) :
    G.witnessTime hK n ≤ 0 := by
  classical
  dsimp [ValidGrid.witnessTime]
  split_ifs
  · exact le_rfl
  · exact (Classical.choose_spec (G.exists_trainTime_of_keyIdx hK n)).1

/-- At the witness time $t'(n)$, the training pattern equals $\sigma_n^K$. -/
lemma ValidGrid.trainPatternIdx_witnessTime {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) :
    G.trainPatternIdx hK (G.witnessTime hK n) = G.keyIdx hK n := by
  classical
  dsimp [ValidGrid.witnessTime]
  split_ifs with h0
  · exact h0.symm
  · exact (Classical.choose_spec (G.exists_trainTime_of_keyIdx hK n)).2

/-- Grid node index $k(n) \in \{1, \dots, K\}$ of the dictionary value
$a_{k(n)}^K = \bar{y}_K(t'(n))$ (`eq. \eqref{next value}`). -/
noncomputable def ValidGrid.valIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) : Fin K :=
  G.quantizeIdx hK (y (G.witnessTime hK n))

/-- Dictionary output value $a_{k(n)}^K = \bar{y}_K(t'(n))$ (`eq. \eqref{next value}`). -/
noncomputable def ValidGrid.valReal {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) : ℝ :=
  G.pts (G.valIdx hK n)

/-- `G.valReal hK n` equals `G.quantizeSeries hK (G.witnessTime hK n)`. -/
lemma ValidGrid.valReal_eq_quantizeSeries {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) :
    G.valReal hK n = G.quantizeSeries hK (G.witnessTime hK n) := by
  rw [ValidGrid.valReal, ValidGrid.valIdx, ValidGrid.quantizeSeries_apply, ValidGrid.quantize_def]

end Dictionary

section SymbolicRollout

/-- By recursivity of $y$ and initial midpoint avoidance (`\eqref{adjustemt of initial data}`),
the pattern $\ell \mapsto \bar{y}_K(1 - \ell)$ ($\ell = 1, \dots, L$) lies in the dictionary. -/
theorem ValidGrid.initial_next_pattern_mem_realizedPatterns {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y) :
    G.trainPatternIdx hK 1 ∈ G.realizedPatterns hK := by
  have hloc :
      ∀ l : Fin L, ∃ εl : ℝ, 0 < εl ∧
        ∀ x : ℝ, |x - y (0 - (l.1 : ℤ))| < εl →
          G.quantize hK x = G.quantize hK (y (0 - (l.1 : ℤ))) := by
    intro l
    have ht_bounds : -(L : ℤ) + 1 ≤ 0 - (l.1 : ℤ) ∧ 0 - (l.1 : ℤ) ≤ 0 := by omega
    exact G.quantize_eq_of_not_midpoint hK (G.not_midpoint (0 - (l.1 : ℤ)) ht_bounds)
  choose εl hεl_pos hεl_eq using hloc
  let epsSet : Finset ℝ := Finset.univ.image εl
  have heps_ne : epsSet.Nonempty :=
    ⟨εl ⟨0, hL⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let ε : ℝ := epsSet.min' heps_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro d hd
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hd
    exact hεl_pos l
  obtain ⟨t₀, ht₀_le, ht₀_norm⟩ := hrec.exists_le_norm_lt hε_pos (-1)
  have hpat_eq : G.trainPatternIdx hK (t₀ + 1) = G.trainPatternIdx hK 1 := by
    funext l
    apply G.strictMono.injective
    have hcoord_lt : |y (0 - (l.1 : ℤ)) - y (t₀ - (l.1 : ℤ))| < ε := by
      calc
        |y (0 - (l.1 : ℤ)) - y (t₀ - (l.1 : ℤ))|
          = ‖(delayVec L y 0 - delayVec L y t₀) l‖ := by
              simp [delayVec_apply, Real.norm_eq_abs]
        _ ≤ ‖delayVec L y 0 - delayVec L y t₀‖ := PiLp.norm_apply_le _ l
        _ < ε := ht₀_norm
    have hε_le : ε ≤ εl l :=
      Finset.min'_le epsSet _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
    have habs_lt : |y (t₀ - (l.1 : ℤ)) - y (0 - (l.1 : ℤ))| < εl l := by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le hcoord_lt hε_le
    have harg1 : (t₀ + 1) - (l.1 + 1 : ℕ) = t₀ - (l.1 : ℤ) := by
      push_cast
      ring
    have harg2 : (1 : ℤ) - (l.1 + 1 : ℕ) = 0 - (l.1 : ℤ) := by
      push_cast
      ring
    have hq := hεl_eq l (y (t₀ - (l.1 : ℤ))) habs_lt
    simp only [ValidGrid.quantize_def, ← harg1, ← harg2] at hq
    exact hq
  rw [← hpat_eq]
  exact G.trainPatternIdx_mem_realizedPatterns hK (by omega)

/-- Inductive state `(w_t, hw_t)` for the symbolic trajectory $y^*$: the length-$L$ lookback
window $l \mapsto y^*(t - (l + 1))$ at step $t \in \mathbb{N}$ together with proof that it
belongs to the dictionary `G.realizedPatterns`. -/
private noncomputable def symbolicWindowStep {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y) :
    ℕ → {p : Fin L → Fin K // p ∈ G.realizedPatterns hK}
  | 0 =>
      ⟨G.trainPatternIdx hK 0,
        G.trainPatternIdx_mem_realizedPatterns hK le_rfl⟩
  | t + 1 =>
      let prev := symbolicWindowStep G hL hK hrec t
      let n : Fin (G.dictSize hK) := G.patternEquiv hK prev
      let v : Fin K := G.valIdx hK n
      let nextP : Fin L → Fin K := fun l ↦
        if _hl : l.1 = 0 then v else prev.1 ⟨l.1 - 1, by omega⟩
      have hnextP : nextP ∈ G.realizedPatterns hK := by
        have ht'_nonpos : G.witnessTime hK n ≤ 0 := G.witnessTime_nonpos hK n
        have ht'_pat : G.trainPatternIdx hK (G.witnessTime hK n) = prev.1 := by
          have h1 := G.trainPatternIdx_witnessTime hK n
          simpa [n, ValidGrid.keyIdx] using h1
        have hshift : nextP = G.trainPatternIdx hK (G.witnessTime hK n + 1) := by
          funext l
          dsimp [nextP]
          split_ifs with hl0
          · have hl_eq : l = ⟨0, hL⟩ := Fin.ext hl0
            subst hl_eq
            have harg : (G.witnessTime hK n + 1) - (0 + 1 : ℕ) = G.witnessTime hK n := by
              push_cast
              ring
            simp only [ValidGrid.trainPatternIdx, zero_add, harg]
            rfl
          · have hprev_l := congrFun ht'_pat ⟨l.1 - 1, by omega⟩
            have harg :
                (G.witnessTime hK n + 1) - (l.1 + 1 : ℕ) =
                  G.witnessTime hK n - ((l.1 - 1 : ℕ) + 1 : ℕ) := by
              have hcast : ((l.1 - 1 : ℕ) : ℤ) = (l.1 : ℤ) - 1 := Nat.cast_sub (by omega)
              push_cast
              linarith
            simp only [ValidGrid.trainPatternIdx, harg]
            exact hprev_l.symm
        rw [hshift]
        rcases lt_or_eq_of_le ht'_nonpos with ht'_neg | ht'_zero
        · exact G.trainPatternIdx_mem_realizedPatterns hK (by omega)
        · rw [ht'_zero, zero_add]
          exact G.initial_next_pattern_mem_realizedPatterns hL hK hrec
      ⟨nextP, hnextP⟩

/-- Dictionary index $n_t \in \{1, \dots, N\}$ matching the lookback window
$(y^*(t-1), \dots, y^*(t-L))$ at step $t \in \mathbb{N}$ (line 409). -/
noncomputable def ValidGrid.symbolicDictIdx {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    (t : ℕ) : Fin (G.dictSize hK) :=
  G.patternEquiv hK (symbolicWindowStep G hL hK hrec t)

/-- Symbolic time series $y^*(t)$ ($t \in \mathbb{Z}$, lines 259–273): equal to $\bar{y}_K(t)$ for
$t < 0$, and equal to $a_{k(n_t)}^K$ for $t \in \mathbb{N}$ (with $y^*(0) = a_{k(n_0)}^K =
\bar{y}_K(0)$). -/
noncomputable def ValidGrid.symbolicSeries {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    (t : ℤ) : ℝ :=
  if 0 ≤ t then
    G.valReal hK (G.symbolicDictIdx hL hK hrec t.toNat)
  else
    G.quantizeSeries hK t

/-- Every value of `symbolicSeries` lies in $[-1, 1]$. -/
lemma ValidGrid.symbolicSeries_mem_Icc {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    (t : ℤ) :
    G.symbolicSeries hL hK hrec t ∈ Icc (-1 : ℝ) 1 := by
  dsimp [ValidGrid.symbolicSeries]
  split_ifs
  · exact ⟨le_of_lt (G.gt_neg_one _), le_of_lt (G.lt_one _)⟩
  · exact G.quantize_mem_Icc _ _

/-- For every $t \in \mathbb{N}$, $y^*(t) = a_{k(n_t)}^K$. -/
theorem ValidGrid.symbolicSeries_nonneg_eq {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    (t : ℕ) :
    G.symbolicSeries hL hK hrec (t : ℤ) =
      G.valReal hK (G.symbolicDictIdx hL hK hrec t) := by
  simp [ValidGrid.symbolicSeries]

/-- For every $t \le 0$ (including $t = 0$), $y^*(t) = \bar{y}_K(t)$. -/
theorem ValidGrid.symbolicSeries_eq_quantizeSeries_of_nonpos {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    {t : ℤ} (ht : t ≤ 0) :
    G.symbolicSeries hL hK hrec t = G.quantizeSeries hK t := by
  rcases lt_or_eq_of_le ht with hneg | rfl
  · simp [ValidGrid.symbolicSeries, not_le.mpr hneg]
  · have hw : G.witnessTime hK (G.symbolicDictIdx hL hK hrec 0) = 0 := by
      simp [ValidGrid.symbolicDictIdx, symbolicWindowStep, ValidGrid.witnessTime, ValidGrid.keyIdx]
    simp only [ValidGrid.symbolicSeries, le_rfl, ↓reduceIte, Int.toNat_zero,
      G.valReal_eq_quantizeSeries, hw]

/-- Key-lookup invariant (line 419): for every $t \in \mathbb{N}$ and $l \in \mathrm{Fin}\ L$,
$y^*(t - (l + 1)) = \sigma_{n_t}^K(l)$. -/
theorem ValidGrid.symbolicSeries_lookback_eq {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    (t : ℕ) (l : Fin L) :
    G.symbolicSeries hL hK hrec ((t : ℤ) - (l.1 + 1 : ℕ)) =
      G.keyReal hK (G.symbolicDictIdx hL hK hrec t) l := by
  induction t generalizing l with
  | zero =>
      have hnonpos : ((0 : ℕ) : ℤ) - (l.1 + 1 : ℕ) ≤ 0 := by omega
      rw [G.symbolicSeries_eq_quantizeSeries_of_nonpos hL hK hrec hnonpos,
        ValidGrid.quantizeSeries_apply, ValidGrid.quantize_def]
      simp [ValidGrid.keyReal, ValidGrid.keyIdx, ValidGrid.symbolicDictIdx,
        symbolicWindowStep, ValidGrid.trainPatternIdx]
  | succ t ih =>
      by_cases hl0 : l.1 = 0
      · have harg : ((t + 1 : ℕ) : ℤ) - (l.1 + 1 : ℕ) = (t : ℤ) := by omega
        rw [harg, G.symbolicSeries_nonneg_eq]
        simp [ValidGrid.keyReal, ValidGrid.keyIdx, ValidGrid.symbolicDictIdx,
          symbolicWindowStep, hl0, ValidGrid.valReal]
      · have harg :
            ((t + 1 : ℕ) : ℤ) - (l.1 + 1 : ℕ) =
              (t : ℤ) - (((⟨l.1 - 1, by omega⟩ : Fin L).1 + 1 : ℕ) : ℤ) := by
          dsimp
          omega
        rw [harg, ih ⟨l.1 - 1, by omega⟩]
        simp [ValidGrid.keyReal, ValidGrid.keyIdx, ValidGrid.symbolicDictIdx,
          symbolicWindowStep, hl0]

/-- One-step delay-vector matching (`eq. \eqref{uniform estimates}`, lines 287–296): for every
$t \in \mathbb{N}$, the witness time $t' = t'(n_t) \le 0$ satisfies $\overline{Y}_{t'} = Y^*_t$,
$\|Y_{t'} - Y^*_t\|_2 \le \sqrt{L}\,\delta$, $\overline{Y}_{t'-1} = Y^*_{t-1}$, and
$\|Y_{t'-1} - Y^*_{t-1}\|_2 \le \sqrt{L}\,\delta$. -/
theorem ValidGrid.exists_step_window_match {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hy : ∀ s : ℤ, y s ∈ Icc (-1 : ℝ) 1) (hrec : IsRecursiveTimeSeries L y)
    (t : ℕ) :
    ∃ t' : ℤ, t' ≤ 0 ∧
      delayVec L (G.quantizeSeries hK) t' =
        delayVec L (G.symbolicSeries hL hK hrec) (t : ℤ) ∧
      ‖delayVec L y t' - delayVec L (G.symbolicSeries hL hK hrec) (t : ℤ)‖ ≤
        Real.sqrt L * δ ∧
      delayVec L (G.quantizeSeries hK) (t' - 1) =
        delayVec L (G.symbolicSeries hL hK hrec) ((t : ℤ) - 1) ∧
      ‖delayVec L y (t' - 1) - delayVec L (G.symbolicSeries hL hK hrec) ((t : ℤ) - 1)‖ ≤
        Real.sqrt L * δ := by
  let n : Fin (G.dictSize hK) := G.symbolicDictIdx hL hK hrec t
  let t' : ℤ := G.witnessTime hK n
  have ht'_le : t' ≤ 0 := G.witnessTime_nonpos hK n
  have ht'_pat : G.trainPatternIdx hK t' = G.keyIdx hK n := G.trainPatternIdx_witnessTime hK n
  have hwin_prev :
      delayVec L (G.quantizeSeries hK) (t' - 1) =
        delayVec L (G.symbolicSeries hL hK hrec) ((t : ℤ) - 1) := by
    ext l
    simp only [delayVec_apply, ValidGrid.quantizeSeries_apply, ValidGrid.quantize_def]
    have hlook := G.symbolicSeries_lookback_eq hL hK hrec t l
    have hpat_l := congrArg G.pts (congrFun ht'_pat l)
    have harg1 : (t' - 1) - (l.1 : ℤ) = t' - (l.1 + 1 : ℕ) := by push_cast; ring
    have harg2 : ((t : ℤ) - 1) - (l.1 : ℤ) = (t : ℤ) - (l.1 + 1 : ℕ) := by push_cast; ring
    rw [harg1, harg2, hlook]
    exact hpat_l
  have hwin_curr :
      delayVec L (G.quantizeSeries hK) t' =
        delayVec L (G.symbolicSeries hL hK hrec) (t : ℤ) := by
    ext l
    simp only [delayVec_apply, ValidGrid.quantizeSeries_apply, ValidGrid.quantize_def]
    rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
    · have hl_eq : l = ⟨0, hL⟩ := Fin.ext hl0
      rw [hl_eq]
      simp only [Nat.cast_zero, sub_zero]
      rw [G.symbolicSeries_nonneg_eq]
      rfl
    · have hlook := G.symbolicSeries_lookback_eq hL hK hrec t ⟨l.1 - 1, by omega⟩
      have hpat_l := congrArg G.pts (congrFun ht'_pat ⟨l.1 - 1, by omega⟩)
      have hcast : ((l.1 - 1 : ℕ) : ℤ) = (l.1 : ℤ) - 1 := Nat.cast_sub (by omega)
      have harg1 : t' - (l.1 : ℤ) = t' - ((l.1 - 1 : ℕ) + 1 : ℕ) := by push_cast; linarith
      have harg2 : (t : ℤ) - (l.1 : ℤ) = (t : ℤ) - ((l.1 - 1 : ℕ) + 1 : ℕ) := by push_cast; linarith
      rw [harg1, harg2, hlook]
      exact hpat_l
  refine ⟨t', ht'_le, hwin_curr, ?_, hwin_prev, ?_⟩
  · rw [← hwin_curr]
    exact G.norm_delayVec_sub_quantizeSeries_le hK hδ hy t'
  · rw [← hwin_prev]
    exact G.norm_delayVec_sub_quantizeSeries_le hK hδ hy (t' - 1)

/-- Delay-vector Lyapunov stability bound (lines 298–320) comparing the symbolic trajectory
built from a history $y_0$ against any generated time series $y$ agreeing with $y_0$ on
$\mathbb{Z}_{\le 0}$: for every $t \in \mathbb{N}$,
$\|Y^*_t - Y_t\|_2 \le (2t + 1) e^{\lambda t} \sqrt{L}\,\delta$. -/
theorem ValidGrid.norm_delayVec_symbolicSeries_sub_le_of_eq_nonpos {L K : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y₀ y : ℤ → ℝ} {lam δ : ℝ}
    (G : ValidGrid L y₀ K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hy₀_mem : ∀ s : ℤ, y₀ s ∈ Icc (-1 : ℝ) 1)
    (hy_eq : ∀ s : ℤ, s ≤ 0 → y₀ s = y s)
    (hy : GeneratesTimeSeries L Φ y) (hlam : HasMaxLyapunovExp L Φ lam) (hlam_nonneg : 0 ≤ lam)
    (hrec₀ : IsRecursiveTimeSeries L y₀) (t : ℕ) :
    ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ ≤
      (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * δ) := by
  have hexp_ge_one : 1 ≤ Real.exp lam := Real.one_le_exp hlam_nonneg
  induction t with
  | zero =>
      have h0 :
          delayVec L (G.symbolicSeries hL hK hrec₀) 0 =
            delayVec L (G.quantizeSeries hK) 0 := by
        ext l
        simp only [delayVec_apply]
        exact G.symbolicSeries_eq_quantizeSeries_of_nonpos hL hK hrec₀ (by omega)
      have hy0 : delayVec L y 0 = delayVec L y₀ 0 :=
        (delayVec_eq_of_eq_nonpos hy_eq le_rfl).symm
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Real.exp_zero]
      rw [h0, hy0, norm_sub_rev]
      exact G.norm_delayVec_sub_quantizeSeries_le hK hδ hy₀_mem 0
  | succ t ih =>
      obtain ⟨t', ht'_le, _, hcurr_est, _, hprev_est⟩ :=
        G.exists_step_window_match hL hK hδ hy₀_mem hrec₀ (t + 1)
      have ht'_eq : delayVec L y₀ t' = delayVec L y t' :=
        delayVec_eq_of_eq_nonpos hy_eq ht'_le
      have ht'1_eq : delayVec L y₀ (t' - 1) = delayVec L y (t' - 1) :=
        delayVec_eq_of_eq_nonpos hy_eq (by omega)
      rw [ht'_eq] at hcurr_est
      rw [ht'1_eq] at hprev_est
      have hstep_y : delayVec L y ((t + 1 : ℕ) : ℤ) = Φ (delayVec L y (t : ℤ)) := by
        simpa using hy.step (t : ℤ)
      have hstep_t' : delayVec L y t' = Φ (delayVec L y (t' - 1)) := by
        simpa [sub_add_cancel] using hy.step (t' - 1)
      have hlip :
          ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ ≤
            Real.exp lam * ‖delayVec L y (t' - 1) - delayVec L y (t : ℤ)‖ := by
        rw [hstep_t', hstep_y]
        exact hlam.norm_sub_le (hy.delayVec_mem (t' - 1)) (hy.delayVec_mem (t : ℤ))
      have htri1 :
          ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) -
              delayVec L y ((t + 1 : ℕ) : ℤ)‖ ≤
            ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ + Real.sqrt L * δ := by
        calc
          ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) -
              delayVec L y ((t + 1 : ℕ) : ℤ)‖
            = ‖(delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) - delayVec L y t') +
                (delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ))‖ := by
                  congr 1
                  abel
          _ ≤ ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) - delayVec L y t'‖ +
                ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ := norm_add_le _ _
          _ = ‖delayVec L y t' - delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ)‖ +
                ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ := by
                  rw [norm_sub_rev]
          _ ≤ Real.sqrt L * δ + ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ :=
                add_le_add_left hcurr_est _
          _ = ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ + Real.sqrt L * δ :=
                add_comm _ _
      have htri2 :
          ‖delayVec L y (t' - 1) - delayVec L y (t : ℤ)‖ ≤
            ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
              Real.sqrt L * δ := by
        have hsub : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by push_cast; ring
        rw [hsub] at hprev_est
        calc
          ‖delayVec L y (t' - 1) - delayVec L y (t : ℤ)‖
            = ‖(delayVec L y (t' - 1) - delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ)) +
                (delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ))‖ := by
                  congr 1
                  abel
          _ ≤ ‖delayVec L y (t' - 1) - delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ)‖ +
                ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ :=
                  norm_add_le _ _
          _ ≤ Real.sqrt L * δ +
                ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ :=
                  add_le_add_left hprev_est _
          _ = ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
                Real.sqrt L * δ :=
                  add_comm _ _
      have hstep_bound :
          ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) -
              delayVec L y ((t + 1 : ℕ) : ℤ)‖ ≤
            Real.exp lam *
              ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
              2 * Real.exp lam * (Real.sqrt L * δ) := by
        have hpos_exp : 0 ≤ Real.exp lam := Real.exp_nonneg lam
        have hpos_err : 0 ≤ Real.sqrt L * δ := mul_nonneg (Real.sqrt_nonneg L) hδ
        calc
          ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) -
              delayVec L y ((t + 1 : ℕ) : ℤ)‖
            ≤ ‖delayVec L y t' - delayVec L y ((t + 1 : ℕ) : ℤ)‖ + Real.sqrt L * δ := htri1
          _ ≤ Real.exp lam * ‖delayVec L y (t' - 1) - delayVec L y (t : ℤ)‖ +
                Real.sqrt L * δ := add_le_add_left hlip _
          _ ≤ Real.exp lam *
                (‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
                  Real.sqrt L * δ) + Real.sqrt L * δ :=
                add_le_add_left (mul_le_mul_of_nonneg_left htri2 hpos_exp) _
          _ = Real.exp lam *
                ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
                (Real.exp lam + 1) * (Real.sqrt L * δ) := by ring
          _ ≤ Real.exp lam *
                ‖delayVec L (G.symbolicSeries hL hK hrec₀) (t : ℤ) - delayVec L y (t : ℤ)‖ +
                2 * Real.exp lam * (Real.sqrt L * δ) := by
                have h2 : (Real.exp lam + 1) * (Real.sqrt L * δ) ≤
                    2 * Real.exp lam * (Real.sqrt L * δ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hpos_err
                linarith
      have hexp_succ :
          Real.exp (lam * ((t + 1 : ℕ) : ℝ)) = Real.exp lam * Real.exp (lam * (t : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm]
      have hexp_t_ge_one : 1 ≤ Real.exp (lam * (t : ℝ)) :=
        Real.one_le_exp (mul_nonneg hlam_nonneg (Nat.cast_nonneg t))
      have hpos_exp : 0 ≤ Real.exp lam := Real.exp_nonneg lam
      have hpos_err : 0 ≤ Real.sqrt L * δ := mul_nonneg (Real.sqrt_nonneg L) hδ
      calc
        ‖delayVec L (G.symbolicSeries hL hK hrec₀) ((t + 1 : ℕ) : ℤ) -
            delayVec L y ((t + 1 : ℕ) : ℤ)‖
          ≤ Real.exp lam *
              ((2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * δ)) +
              2 * Real.exp lam * (Real.sqrt L * δ) := by
              have hmul := mul_le_mul_of_nonneg_left ih hpos_exp
              linarith
        _ = ((2 * (t : ℝ) + 1) * (Real.exp lam * Real.exp (lam * (t : ℝ))) +
              2 * Real.exp lam * 1) * (Real.sqrt L * δ) := by ring
        _ ≤ ((2 * (t : ℝ) + 1) * (Real.exp lam * Real.exp (lam * (t : ℝ))) +
              2 * Real.exp lam * Real.exp (lam * (t : ℝ))) * (Real.sqrt L * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ hpos_err
              have h2e : 2 * Real.exp lam * 1 ≤ 2 * Real.exp lam * Real.exp (lam * (t : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_t_ge_one (by linarith)
              linarith
        _ = (2 * ((t + 1 : ℕ) : ℝ) + 1) *
              Real.exp (lam * ((t + 1 : ℕ) : ℝ)) * (Real.sqrt L * δ) := by
              rw [hexp_succ, Nat.cast_add, Nat.cast_one]
              ring

/-- Delay-vector Lyapunov stability bound (lines 298–320): for every $t \in \mathbb{N}$,
$\|Y^*_t - Y_t\|_2 \le (2t + 1) e^{\lambda t} \sqrt{L}\,\delta$. -/
theorem ValidGrid.norm_delayVec_symbolicSeries_sub_le {L K : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ} {lam δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hy : GeneratesTimeSeries L Φ y) (hlam : HasMaxLyapunovExp L Φ lam) (hlam_nonneg : 0 ≤ lam)
    (hrec : IsRecursiveTimeSeries L y) (t : ℕ) :
    ‖delayVec L (G.symbolicSeries hL hK hrec) (t : ℤ) - delayVec L y (t : ℤ)‖ ≤
      (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * δ) :=
  G.norm_delayVec_symbolicSeries_sub_le_of_eq_nonpos hL hK hδ hy.mem_Icc (fun _ _ ↦ rfl)
    hy hlam hlam_nonneg hrec t

/-- Scalar symbolic trajectory approximation bound comparing a symbolic trajectory built from $y_0$
against any generated time series $y$ agreeing with $y_0$ on $\mathbb{Z}_{\le 0}$. -/
theorem ValidGrid.abs_symbolicSeries_sub_le_of_eq_nonpos {L K : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y₀ y : ℤ → ℝ} {lam δ : ℝ}
    (G : ValidGrid L y₀ K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hy₀_mem : ∀ s : ℤ, y₀ s ∈ Icc (-1 : ℝ) 1)
    (hy_eq : ∀ s : ℤ, s ≤ 0 → y₀ s = y s)
    (hy : GeneratesTimeSeries L Φ y) (hlam : HasMaxLyapunovExp L Φ lam) (hlam_nonneg : 0 ≤ lam)
    (hrec₀ : IsRecursiveTimeSeries L y₀) (t : ℕ) :
    |G.symbolicSeries hL hK hrec₀ (t : ℤ) - y (t : ℤ)| ≤
      (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * δ) :=
  le_trans (abs_sub_le_norm_delayVec_sub hL _ _ (t : ℤ))
    (G.norm_delayVec_symbolicSeries_sub_le_of_eq_nonpos hL hK hδ hy₀_mem hy_eq
      hy hlam hlam_nonneg hrec₀ t)

/-- Scalar symbolic trajectory approximation bound (line 319): for every $t \in \mathbb{N}$,
$|y^*(t) - y(t)| \le (2t + 1) e^{\lambda t} \sqrt{L}\,\delta$. -/
theorem ValidGrid.abs_symbolicSeries_sub_le {L K : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ} {lam δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hy : GeneratesTimeSeries L Φ y) (hlam : HasMaxLyapunovExp L Φ lam) (hlam_nonneg : 0 ≤ lam)
    (hrec : IsRecursiveTimeSeries L y) (t : ℕ) :
    |G.symbolicSeries hL hK hrec (t : ℤ) - y (t : ℤ)| ≤
      (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * δ) :=
  le_trans (abs_sub_le_norm_delayVec_sub hL _ _ (t : ℤ))
    (G.norm_delayVec_symbolicSeries_sub_le hL hK hδ hy hlam hlam_nonneg hrec t)

end SymbolicRollout

end Papers.arxiv_2409_19278
