module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.BitSequenceCrystal
public import Papers.arxiv_2412_19503.RimHookStrip

/-!
# Energy-Preserving Frobenius Bijection Between Restricted Partitions and Bit Sequences

Formalization of Section 5 and Figure 1 of Taichiro Takagi,
*A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant
in integer partitions* (`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`).

## Main declarations

- `Papers.arxiv_2412_19503.vacuumBitSeq`, `Papers.arxiv_2412_19503.frobeniusPhi`,
  `Papers.arxiv_2412_19503.frobeniusAlphaCum`, `Papers.arxiv_2412_19503.frobeniusBetaCum`,
  `Papers.arxiv_2412_19503.frobeniusPhiInv`, `Papers.arxiv_2412_19503.ofFn_frobeniusPhiInv`,
  `Papers.arxiv_2412_19503.frobeniusEquiv`, `Papers.arxiv_2412_19503.card_frobeniusEquiv`,
  `Papers.arxiv_2412_19503.bitEnergy_frobeniusEquiv_symm`: the vacuum configuration
  $\eta_\emptyset = 1^s 0^{L-s}$ and the explicit energy-preserving Frobenius bijection
  $\Phi : \mathcal{H}(L, s) \simeq \mathscr{P}^{(s)}_{L - s}$ for $s \le L$.
- `Papers.arxiv_2412_19503.fig1Diag`, `Papers.arxiv_2412_19503.example6BitSeq`,
  `Papers.arxiv_2412_19503.fig1_frobenius_representation`,
  `Papers.arxiv_2412_19503.example6_frobeniusEquiv_and_energy`: Figure 1 Ferrers diagram
  $\lambda = (7, 7, 5, 4, 4, 2, 1)$ with $F(\lambda) = (6, 5, 2, 0 \mid 6, 4, 2, 1)$ and worked
  Example 6 at $(L, s) = (15, 7)$.
- `Papers.arxiv_2412_19503.frobeniusY`, `Papers.arxiv_2412_19503.frobeniusXNext`,
  `Papers.arxiv_2412_19503.frobeniusEps1`,
  `Papers.arxiv_2412_19503.epsilonOne_frobeniusEquiv_symm`,
  `Papers.arxiv_2412_19503.frobeniusEps1_frobeniusEquiv`: the Frobenius partition statistic
  $\mathcal{E}_1(\lambda; n) = \max_{0 \le i \le d(\lambda)} (y_i - x_{i+1}) - 1$ and the identity
  $\varepsilon_1 \circ \Phi^{-1}(\lambda) = \mathcal{E}_1(\lambda; s)$.
- `Papers.arxiv_2412_19503.BoundedPartsEps`,
  `Papers.arxiv_2412_19503.bitSeqEpsEquivBoundedPartsEps`,
  `Papers.arxiv_2412_19503.bosonicZ_eq_sum_boundedPartsEps`,
  `Papers.arxiv_2412_19503.andrewsNewmanB_eq_sum_boundedParts_even_eps1`,
  `Papers.arxiv_2412_19503.coeff_andrewsNewmanB_eq_card_boundedParts_even_eps1`: restricted
  partition slices $\mathscr{P}^{(n; r)}_{n + a}$, bosonic configuration sum representation of
  $Z^{(r)}_{2n+a, n}(q)$, and the combinatorial enumeration of the Andrews–Newman polynomial
  $B_n(q)$ over partitions in $\mathscr{P}^{(n)}_{n + 1}$ with even $\mathcal{E}_1(\lambda; n)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 2, Figure 1 (`\label{fig5}`, lines 310–319) and Section 5, Example 6 (lines 1252–1275):
    `fig1Diag`, `example6BitSeq`, `fig1_frobenius_representation`,
    `example6_frobeniusEquiv_and_energy`.
  - Section 5, Proposition `\ref{prop:11}` (`\eqref{eq:2024nov27_2}`–`\eqref{eq:2024oct16_1}`,
    lines 1191–1250): `vacuumBitSeq`, `frobeniusPhi`, `frobeniusAlphaCum`, `frobeniusBetaCum`,
    `frobeniusPhiInv`, `ofFn_frobeniusPhiInv`, `frobeniusEquiv`, `card_frobeniusPhi`,
    `bitEnergy_frobeniusPhiInv`, `card_frobeniusEquiv`, `bitEnergy_frobeniusEquiv_symm`.
  - Section 5, Definition `\eqref{eq:2024nov27_6}` and path-depth identity (lines 1279–1306):
    `frobeniusY`, `frobeniusXNext`, `frobeniusEps1`, `coe_frobeniusEps1`,
    `epsilonOne_frobeniusPhiInv`, `epsilonOne_frobeniusEquiv_symm`, `frobeniusEps1_frobeniusEquiv`.
  - Section 5, `\eqref{eq:2024dec6_2}`, `\eqref{eq:2024dec6_5}`, and Section 5 Corollary items 1
    and 2 (lines 1315–1346): `BoundedPartsEps`, `boundedPartsEquivSigmaEps`,
    `bitSeqEpsEquivBoundedPartsEps`, `bosonicZ_eq_sum_bitSeqEps`,
    `bosonicZ_eq_sum_boundedPartsEps`, `coeff_bosonicZ_eq_card_boundedPartsEps`,
    `andrewsNewmanB_eq_sum_boundedParts_even_eps1`,
    `coeff_andrewsNewmanB_eq_card_boundedParts_even_eps1`, `andrewsNewmanB_coeff_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram QAnalogue
open scoped BigOperators Finset Polynomial

/-! ### 1. Frobenius Bijection $\Phi : \mathcal{H}(L, s) \simeq \mathscr{P}^{(s)}_{L - s}$ -/

section FrobeniusBijection

private def onesBefore {L : ℕ} (η : Fin L → Bool) (k : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin L ↦ p.1 < k), if η p then 1 else 0

private lemma onesBefore_zero {L : ℕ} (η : Fin L → Bool) : onesBefore η 0 = 0 := by
  simp [onesBefore]

private lemma onesBefore_succ {L : ℕ} (η : Fin L → Bool) {k : ℕ} (hk : k < L) :
    onesBefore η (k + 1) = onesBefore η k + if η ⟨k, hk⟩ then 1 else 0 := by
  have hflt : (Finset.univ.filter fun p : Fin L ↦ p.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun p : Fin L ↦ p.1 < k) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [onesBefore, onesBefore, hflt, Finset.sum_insert (by simp), add_comm]

private lemma onesBefore_self {L : ℕ} (η : Fin L → Bool) : onesBefore η L = bitWeight η := by
  rw [onesBefore, bitWeight_eq_sum]; congr 1; ext p; simp

private lemma onesBefore_mono {L : ℕ} (η : Fin L → Bool) : Monotone (onesBefore η) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset fun _ hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.trans_le hab

private lemma add_onesBefore_le {L : ℕ} (η : Fin L → Bool) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ L) :
    u + onesBefore η v ≤ v + onesBefore η u := by
  induction v with
  | zero => rw [Nat.le_zero.mp huv]
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · have := ih (Nat.lt_succ_iff.mp hlt) (by omega)
      rw [onesBefore_succ η (by omega)]; cases η ⟨v, by omega⟩ <;> simp <;> omega

private lemma onesBefore_le_self {L : ℕ} (η : Fin L → Bool) {k : ℕ} (hk : k ≤ L) :
    onesBefore η k ≤ k := by
  have := add_onesBefore_le η (Nat.zero_le k) hk; rw [onesBefore_zero] at this; omega

private lemma onesBefore_add_const {L : ℕ} (η : Fin L → Bool) {u m : ℕ} (hL : u + m ≤ L)
    (b : Bool) (hb : ∀ p : Fin L, u ≤ p.1 → p.1 < u + m → η p = b) :
    onesBefore η (u + m) = onesBefore η u + if b then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, onesBefore_succ η (by omega),
      ih (by omega) fun p h1 h2 ↦ hb p h1 (by omega),
      hb ⟨u + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    cases b <;> simp [Nat.add_assoc]

private lemma take_ofFn_add_const {L : ℕ} (η : Fin L → Bool) {u m : ℕ} (hL : u + m ≤ L)
    (b : Bool) (hb : ∀ p : Fin L, u ≤ p.1 → p.1 < u + m → η p = b) :
    (List.ofFn η).take (u + m) = (List.ofFn η).take u ++ List.replicate m b := by
  have hlen1 : ((List.ofFn η).take (u + m)).length = u + m := by simp; omega
  have hlen2 : ((List.ofFn η).take u ++ List.replicate m b).length = u + m := by simp; omega
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun i h1 h2 ↦ ?_
  rw [List.getElem_take, List.getElem_ofFn]
  rcases lt_or_ge i u with hlt | hge
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    exact hb ⟨i, by omega⟩ hge (by dsimp; omega)

private lemma pathEnc_eq_sub_two_mul_onesBefore {L : ℕ} (η : Fin L → Bool) {k : ℕ} (hk : k ≤ L) :
    pathEnc η k = (k : ℤ) - 2 * (onesBefore η k : ℤ) := by
  induction k with
  | zero => simp [onesBefore_zero]
  | succ k ih =>
    have hlt : k < L := Nat.lt_of_succ_le hk
    rw [pathEnc_succ η hlt, ih hlt.le, onesBefore_succ η hlt]
    cases η ⟨k, hlt⟩ <;> simp <;> omega

/-- Vacuum bit sequence $\eta_\emptyset = 1^s 0^{L-s} \in \mathcal{H}(L, s)$ for $s \le L$. -/
def vacuumBitSeq {L s : ℕ} (hs : s ≤ L) : BitSeq L s :=
  ⟨fun i : Fin L ↦ decide (i.1 < s), by
    let η : Fin L → Bool := fun i ↦ decide (i.1 < s)
    have h1 := onesBefore_add_const η (u := 0) (m := s) (by omega) true
      fun p _ hp ↦ decide_eq_true (by omega)
    have h2 := onesBefore_add_const η (u := s) (m := L - s) (by omega) false
      fun p hlo _ ↦ decide_eq_false (not_lt.mpr hlo)
    rw [Nat.zero_add, onesBefore_zero] at h1; rw [show s + (L - s) = L by omega] at h2
    rw [← onesBefore_self]; dsimp [η] at h1 h2; omega⟩

theorem vacuumBitSeq_def {L s : ℕ} (hs : s ≤ L) :
    (vacuumBitSeq hs).1 = fun i : Fin L ↦ decide (i.1 < s) := by rfl

@[simp] theorem vacuumBitSeq_apply {L s : ℕ} (hs : s ≤ L) (i : Fin L) :
    (vacuumBitSeq hs).1 i = decide (i.1 < s) := by rfl

/-- List representation `List.ofFn (vacuumBitSeq hs).1 = 1^s ++ 0^{L-s}`. -/
theorem ofFn_vacuumBitSeq {L s : ℕ} (hs : s ≤ L) :
    List.ofFn (vacuumBitSeq hs).1 = List.replicate s true ++ List.replicate (L - s) false := by
  have h1 := take_ofFn_add_const (vacuumBitSeq hs).1 (u := 0) (m := s) (by omega) true
    fun p _ hp ↦ by rw [vacuumBitSeq_apply]; exact decide_eq_true (by omega)
  have h2 := take_ofFn_add_const (vacuumBitSeq hs).1 (u := s) (m := L - s) (by omega) false
    fun p hlo _ ↦ by rw [vacuumBitSeq_apply]; exact decide_eq_false (not_lt.mpr hlo)
  rw [Nat.zero_add, List.take_zero, List.nil_append] at h1
  rwa [show s + (L - s) = L by omega, List.take_of_length_le (by simp), h1] at h2

@[simp] theorem bitEnergy_vacuumBitSeq {L s : ℕ} (hs : s ≤ L) :
    bitEnergy (vacuumBitSeq hs).1 = 0 := by
  rw [bitEnergy_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases lt_or_ge j.1 s with hj | hj
  · simp [decide_eq_true hj]
  · simp [decide_eq_false (not_lt.mpr (by omega : s ≤ j.1 + 1))]

private def zeroOneTransSet {L : ℕ} (η : Fin L → Bool) : Finset (Fin (L - 1)) :=
  Finset.univ.filter fun j : Fin (L - 1) ↦
    η ⟨j.1, by omega⟩ = false ∧ η ⟨j.1 + 1, by omega⟩ = true

private lemma mem_zeroOneTransSet {L : ℕ} {η : Fin L → Bool} {j : Fin (L - 1)} :
    j ∈ zeroOneTransSet η ↔ η ⟨j.1, by omega⟩ = false ∧ η ⟨j.1 + 1, by omega⟩ = true := by
  simp [zeroOneTransSet]

private lemma bitEnergy_eq_sum_zeroOneTransSet {L : ℕ} (η : Fin L → Bool) :
    bitEnergy η = ∑ j ∈ zeroOneTransSet η, (j.1 + 1) := by
  rw [bitEnergy_def, zeroOneTransSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases η ⟨j.1, by omega⟩ <;> cases η ⟨j.1 + 1, by omega⟩ <;> simp [localH_def]

private lemma strictMonoOn_bitTop {L : ℕ} (η : Fin L → Bool) :
    StrictMonoOn (fun j : Fin (L - 1) ↦ j.1 - onesBefore η j.1) (zeroOneTransSet η) := by
  intro j₁ hj₁ j₂ _ hlt; rw [Finset.mem_coe, mem_zeroOneTransSet] at hj₁
  have hlt' : j₁.1 < j₂.1 := hlt
  have h1 : onesBefore η (j₁.1 + 1) = onesBefore η j₁.1 := by
    rw [onesBefore_succ η (by omega), hj₁.1]; simp
  have h2 := add_onesBefore_le η (by omega : j₁.1 + 1 ≤ j₂.1) (by omega)
  have h3 := onesBefore_le_self η (by omega : j₁.1 ≤ L)
  have h4 := onesBefore_le_self η (by omega : j₂.1 ≤ L)
  dsimp only; omega

private lemma strictMonoOn_bitBot {L : ℕ} (η : Fin L → Bool) :
    StrictMonoOn (fun j : Fin (L - 1) ↦ onesBefore η j.1) (zeroOneTransSet η) := by
  intro j₁ hj₁ j₂ hj₂ hlt; rw [Finset.mem_coe, mem_zeroOneTransSet] at hj₁ hj₂
  have hlt' : j₁.1 < j₂.1 := hlt
  have hne : j₁.1 + 1 ≠ j₂.1 := fun heq ↦ by
    have htr := hj₁.2
    rw [show (⟨j₁.1 + 1, by omega⟩ : Fin L) = ⟨j₂.1, by omega⟩ from Fin.ext heq, hj₂.1] at htr
    cases htr
  have h1 := onesBefore_mono η (by omega : j₁.1 ≤ j₁.1 + 1)
  have h2 : onesBefore η (j₁.1 + 2) = onesBefore η (j₁.1 + 1) + 1 := by
    rw [onesBefore_succ η (by omega), hj₁.2]; simp
  have h3 := onesBefore_mono η (by omega : j₁.1 + 2 ≤ j₂.1)
  dsimp only; omega

private def bitTopSet {L : ℕ} (η : Fin L → Bool) : Finset ℕ :=
  (zeroOneTransSet η).image fun j ↦ j.1 - onesBefore η j.1
private def bitBotSet {L : ℕ} (η : Fin L → Bool) : Finset ℕ :=
  (zeroOneTransSet η).image fun j ↦ onesBefore η j.1

private lemma card_bitTopSet {L : ℕ} (η : Fin L → Bool) :
    (bitTopSet η).card = (zeroOneTransSet η).card :=
  Finset.card_image_of_injOn (strictMonoOn_bitTop η).injOn
private lemma card_bitBotSet {L : ℕ} (η : Fin L → Bool) :
    (bitBotSet η).card = (zeroOneTransSet η).card :=
  Finset.card_image_of_injOn (strictMonoOn_bitBot η).injOn

private lemma bitTopSet_lt {L s : ℕ} (η : BitSeq L s) {a : ℕ} (ha : a ∈ bitTopSet η.1) :
    a < L - s := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha; rw [mem_zeroOneTransSet] at hj
  have h1 : onesBefore η.1 (j.1 + 1) = onesBefore η.1 j.1 := by
    rw [onesBefore_succ η.1 (by omega), hj.1]; simp
  have h2 := add_onesBefore_le η.1 (by omega : j.1 + 1 ≤ L) le_rfl
  have h3 := onesBefore_le_self η.1 (by omega : j.1 ≤ L)
  rw [onesBefore_self, η.2] at h2; omega

private lemma bitBotSet_lt {L s : ℕ} (η : BitSeq L s) {b : ℕ} (hb : b ∈ bitBotSet η.1) :
    b < s := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb; rw [mem_zeroOneTransSet] at hj
  have h1 := onesBefore_mono η.1 (by omega : j.1 ≤ j.1 + 1)
  have h2 : onesBefore η.1 (j.1 + 2) = onesBefore η.1 (j.1 + 1) + 1 := by
    rw [onesBefore_succ η.1 (by omega), hj.2]; simp
  have h3 := onesBefore_mono η.1 (by omega : j.1 + 2 ≤ L)
  rw [onesBefore_self, η.2] at h3; omega

/-- Forward Frobenius map $\Phi : \mathcal{H}(L, s) \to \mathscr{P}^{(s)}_{L - s}$ sending a bit
sequence $\eta$ to the partition whose Frobenius top and bottom sets record the numbers of
preceding `0`s and `1`s at each `0 -> 1` transition of $\eta$. -/
def frobeniusPhi {L s : ℕ} (η : BitSeq L s) : BoundedParts s (L - s) :=
  ⟨ofFrobeniusSets (bitTopSet η.1) (bitBotSet η.1)
    ((card_bitTopSet η.1).trans (card_bitBotSet η.1).symm), by
    have hAB := (card_bitTopSet η.1).trans (card_bitBotSet η.1).symm
    rcases (zeroOneTransSet η.1).eq_empty_or_nonempty with hemp | hne
    · simp [bitTopSet, bitBotSet, hemp]
    · rw [colLen_zero_ofFrobeniusSets hAB (hne.image _),
        rowLen_zero_ofFrobeniusSets hAB (hne.image _)]
      exact ⟨Nat.succ_le_of_lt (bitBotSet_lt η (Finset.max'_mem _ (hne.image _))),
        Nat.succ_le_of_lt (bitTopSet_lt η (Finset.max'_mem _ (hne.image _)))⟩⟩

private lemma frobeniusPhi_val {L s : ℕ} (η : BitSeq L s) :
    (frobeniusPhi η).1 = ofFrobeniusSets (bitTopSet η.1) (bitBotSet η.1)
      ((card_bitTopSet η.1).trans (card_bitBotSet η.1).symm) := by rfl

@[simp] theorem frobeniusPhi_vacuumBitSeq {L s : ℕ} (hs : s ≤ L) :
    (frobeniusPhi (vacuumBitSeq hs)).1 = ⊥ := by
  have hemp : zeroOneTransSet (vacuumBitSeq hs).1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    simp only [mem_zeroOneTransSet, vacuumBitSeq_apply, decide_eq_false_iff_not,
      decide_eq_true_eq] at hj
    omega
  apply eq_of_frobeniusTop_eq_and_frobeniusBot_eq <;>
    simp [frobeniusPhi_val, bitTopSet, bitBotSet, hemp]

/-- Energy preservation $|\Phi(\eta)| = E(\eta)$ for every $\eta \in \mathcal{H}(L, s)$. -/
@[simp] theorem card_frobeniusPhi {L s : ℕ} (η : BitSeq L s) :
    (frobeniusPhi η).1.card = bitEnergy η.1 := by
  rw [frobeniusPhi_val, card_ofFrobeniusSets, card_bitTopSet, bitTopSet, bitBotSet,
    Finset.sum_image (strictMonoOn_bitTop η.1).injOn,
    Finset.sum_image (strictMonoOn_bitBot η.1).injOn, bitEnergy_eq_sum_zeroOneTransSet]
  rw [show (zeroOneTransSet η.1).card = ∑ _j ∈ zeroOneTransSet η.1, 1 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := onesBefore_le_self η.1 (by omega : j.1 ≤ L); omega

/-- Cumulative `1`-block count $\sum_{j=1}^k \alpha_j$ associated to the Frobenius leg coordinates
of $\mu$ with total weight parameter $s$. -/
def frobeniusAlphaCum (s : ℕ) (μ : YoungDiagram) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ μ.durfee then μ.frobeniusLeg (μ.durfee - k) else s

theorem frobeniusAlphaCum_def (s : ℕ) (μ : YoungDiagram) (k : ℕ) :
    frobeniusAlphaCum s μ k =
      if k = 0 then 0 else if k ≤ μ.durfee then μ.frobeniusLeg (μ.durfee - k) else s := by rfl

/-- Cumulative `0`-block count $\sum_{j=1}^k \beta_j$ associated to the Frobenius arm coordinates
of $\mu$ in ambient length $L$ and weight $s$. -/
def frobeniusBetaCum (L s : ℕ) (μ : YoungDiagram) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ μ.durfee then μ.frobeniusArm (μ.durfee - k) + 1 else L - s

theorem frobeniusBetaCum_def (L s : ℕ) (μ : YoungDiagram) (k : ℕ) :
    frobeniusBetaCum L s μ k =
      if k = 0 then 0 else if k ≤ μ.durfee then μ.frobeniusArm (μ.durfee - k) + 1 else L - s := by
  rfl

@[simp] theorem frobeniusAlphaCum_zero (s : ℕ) (μ : YoungDiagram) : frobeniusAlphaCum s μ 0 = 0 :=
  by rfl
@[simp] theorem frobeniusBetaCum_zero (L s : ℕ) (μ : YoungDiagram) :
    frobeniusBetaCum L s μ 0 = 0 := by rfl

private lemma frobeniusAlphaCum_of_le (s : ℕ) (μ : YoungDiagram) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ μ.durfee) : frobeniusAlphaCum s μ k = μ.frobeniusLeg (μ.durfee - k) := by
  rw [frobeniusAlphaCum_def, ite_eq_right (by omega), ite_eq_left hkd]
private lemma frobeniusAlphaCum_of_gt (s : ℕ) (μ : YoungDiagram) {k : ℕ} (hgt : μ.durfee < k) :
    frobeniusAlphaCum s μ k = s := by
  rw [frobeniusAlphaCum_def, ite_eq_right (by omega), ite_eq_right (by omega)]
private lemma frobeniusBetaCum_of_le (L s : ℕ) (μ : YoungDiagram) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ μ.durfee) : frobeniusBetaCum L s μ k = μ.frobeniusArm (μ.durfee - k) + 1 := by
  rw [frobeniusBetaCum_def, ite_eq_right (by omega), ite_eq_left hkd]
private lemma frobeniusBetaCum_of_gt (L s : ℕ) (μ : YoungDiagram) {k : ℕ} (hgt : μ.durfee < k) :
    frobeniusBetaCum L s μ k = L - s := by
  rw [frobeniusBetaCum_def, ite_eq_right (by omega), ite_eq_right (by omega)]
private lemma frobeniusCum_durfee_succ {L s : ℕ} (hs : s ≤ L) (μ : YoungDiagram) :
    frobeniusAlphaCum s μ (μ.durfee + 1) + frobeniusBetaCum L s μ (μ.durfee + 1) = L := by
  rw [frobeniusAlphaCum_of_gt s μ (Nat.lt_succ_self _),
    frobeniusBetaCum_of_gt L s μ (Nat.lt_succ_self _)]; omega

/-- Monotonicity and interior strict positivity of the cumulative `1`-block counts
$\sum_{j=1}^k \alpha_j$ ($\alpha_1 \ge 0$ and $\alpha_{k+1} > 0$ for $1 \le k \le d(\lambda)$). -/
theorem frobeniusAlphaCum_step {s l : ℕ} (lam : BoundedParts s l) :
    (∀ k ≤ lam.1.durfee, frobeniusAlphaCum s lam.1 k ≤ frobeniusAlphaCum s lam.1 (k + 1)) ∧
      ∀ k, 1 ≤ k → k ≤ lam.1.durfee →
        frobeniusAlphaCum s lam.1 k < frobeniusAlphaCum s lam.1 (k + 1) := by
  have hpos (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ lam.1.durfee) :
      frobeniusAlphaCum s lam.1 k < frobeniusAlphaCum s lam.1 (k + 1) := by
    have hne : lam.1 ≠ ⊥ := mt durfee_eq_zero_iff.mpr (by omega)
    rcases eq_or_lt_of_le hkd with hEq | hlt
    · rw [hEq, frobeniusAlphaCum_of_le s lam.1 (by omega) le_rfl, Nat.sub_self,
        frobeniusAlphaCum_of_gt s lam.1 (Nat.lt_succ_self _)]
      have := colLen_zero_eq_frobeniusLeg_zero_add_one hne; have := lam.2.1; omega
    · rw [frobeniusAlphaCum_of_le s lam.1 hk1 hkd,
        frobeniusAlphaCum_of_le s lam.1 (by omega) hlt]
      exact frobeniusLeg_lt_frobeniusLeg (by omega) (by omega)
  exact ⟨fun k hkd ↦ if hk0 : k = 0 then by subst hk0; simp
    else (hpos k (Nat.pos_of_ne_zero hk0) hkd).le, hpos⟩

/-- Monotonicity and interior strict positivity of the cumulative `0`-block counts
$\sum_{j=1}^k \beta_j$ ($\beta_{k+1} > 0$ for $0 \le k < d(\lambda)$ and $\beta_{d+1} \ge 0$). -/
theorem frobeniusBetaCum_step {L s : ℕ} (lam : BoundedParts s (L - s)) :
    (∀ k ≤ lam.1.durfee, frobeniusBetaCum L s lam.1 k ≤ frobeniusBetaCum L s lam.1 (k + 1)) ∧
      ∀ k < lam.1.durfee,
        frobeniusBetaCum L s lam.1 k < frobeniusBetaCum L s lam.1 (k + 1) := by
  have hlt_step (k : ℕ) (hlt : k < lam.1.durfee) :
      frobeniusBetaCum L s lam.1 k < frobeniusBetaCum L s lam.1 (k + 1) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [frobeniusBetaCum_zero, frobeniusBetaCum_of_le L s lam.1 le_rfl (by omega)]; omega
    · rw [frobeniusBetaCum_of_le L s lam.1 (Nat.pos_of_ne_zero hk0) hlt.le,
        frobeniusBetaCum_of_le L s lam.1 (by omega) hlt]
      exact Nat.add_lt_add_right (frobeniusArm_lt_frobeniusArm (by omega) (by omega)) 1
  refine ⟨fun k hkd ↦ ?_, hlt_step⟩
  rcases eq_or_lt_of_le hkd with hEq | hlt
  · rw [hEq]; rcases eq_or_ne lam.1.durfee 0 with hd0 | hd0
    · rw [hd0, frobeniusBetaCum_zero]; exact Nat.zero_le _
    · have hne : lam.1 ≠ ⊥ := mt durfee_eq_zero_iff.mpr hd0
      rw [frobeniusBetaCum_of_le L s lam.1 (Nat.pos_of_ne_zero hd0) le_rfl, Nat.sub_self,
        frobeniusBetaCum_of_gt L s lam.1 (Nat.lt_succ_self _),
        ← rowLen_zero_eq_frobeniusArm_zero_add_one hne]
      exact lam.2.2
  · exact (hlt_step k hlt).le

private lemma cum_mono_upto {f : ℕ → ℕ} {m : ℕ} (hstep : ∀ k < m, f k ≤ f (k + 1))
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ m) : f a ≤ f b := by
  induction b with
  | zero => rw [Nat.le_zero.mp ha]
  | succ b ih =>
    rcases eq_or_lt_of_le ha with rfl | hlt
    exacts [le_rfl, (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hstep b (by omega))]

private lemma frobeniusPosCum_mono {L s : ℕ} (lam : BoundedParts s (L - s)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ lam.1.durfee + 1) :
    frobeniusAlphaCum s lam.1 a + frobeniusBetaCum L s lam.1 a ≤
      frobeniusAlphaCum s lam.1 b + frobeniusBetaCum L s lam.1 b :=
  Nat.add_le_add
    (cum_mono_upto (fun k hk ↦ (frobeniusAlphaCum_step lam).1 k (Nat.lt_succ_iff.mp hk)) hab hb)
    (cum_mono_upto (fun k hk ↦ (frobeniusBetaCum_step lam).1 k (Nat.lt_succ_iff.mp hk)) hab hb)

private def runBitFn (L d : ℕ) (A B : ℕ → ℕ) : Fin L → Bool :=
  fun p ↦ (List.range (d + 1)).any fun k ↦ decide (A k + B k ≤ p.1 ∧ p.1 < A (k + 1) + B k)

private lemma runBitFn_on_block {L d : ℕ} {A B : ℕ → ℕ}
    (hA : ∀ k ≤ d, A k ≤ A (k + 1)) (hB : ∀ k ≤ d, B k ≤ B (k + 1))
    {k₀ : ℕ} (hk₀ : k₀ ≤ d) (p : Fin L) (hlo : A k₀ + B k₀ ≤ p.1)
    (hhi : p.1 < A (k₀ + 1) + B (k₀ + 1)) :
    runBitFn L d A B p = decide (p.1 < A (k₀ + 1) + B k₀) := by
  have hPmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d + 1) : A a + B a ≤ A b + B b :=
    Nat.add_le_add (cum_mono_upto (fun k hk ↦ hA k (Nat.lt_succ_iff.mp hk)) hab hb)
      (cum_mono_upto (fun k hk ↦ hB k (Nat.lt_succ_iff.mp hk)) hab hb)
  by_cases hlt : p.1 < A (k₀ + 1) + B k₀
  · rw [decide_eq_true hlt, runBitFn, List.any_eq_true]
    exact ⟨k₀, List.mem_range.mpr (by omega), decide_eq_true ⟨hlo, hlt⟩⟩
  · rw [decide_eq_false hlt, runBitFn, List.any_eq_false]
    intro k hk; simp only [List.mem_range, decide_eq_true_eq] at hk ⊢
    rintro ⟨hklo, hkhi⟩
    rcases lt_trichotomy k k₀ with h1 | rfl | h2
    · have := hPmono (k + 1) k₀ (by omega) (by omega); have := hB k (by omega); omega
    · exact hlt hkhi
    · have := hPmono (k₀ + 1) k (by omega) (by omega); omega

private lemma exists_block_of_lt {d : ℕ} {P : ℕ → ℕ} (h0 : P 0 = 0)
    (hmono : ∀ k ≤ d, P k ≤ P (k + 1)) {p : ℕ} (hp : p < P (d + 1)) :
    ∃ k ≤ d, P k ≤ p ∧ p < P (k + 1) := by
  induction d with
  | zero => exact ⟨0, le_rfl, by omega, hp⟩
  | succ d ih =>
    rcases lt_or_ge p (P (d + 1)) with hlt | hge
    · obtain ⟨k, hkd, h1, h2⟩ := ih (fun k hk ↦ hmono k (by omega)) hlt
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨d + 1, le_rfl, hge, hp⟩

private lemma onesBefore_runBitFn {L d : ℕ} {A B : ℕ → ℕ}
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hPL : A (d + 1) + B (d + 1) = L)
    (hA : ∀ k ≤ d, A k ≤ A (k + 1)) (hB : ∀ k ≤ d, B k ≤ B (k + 1)) :
    (∀ k ≤ d + 1, onesBefore (runBitFn L d A B) (A k + B k) = A k) ∧
      ∀ k ≤ d, onesBefore (runBitFn L d A B) (A (k + 1) + B k) = A (k + 1) := by
  have hPmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d + 1) : A a + B a ≤ A b + B b :=
    Nat.add_le_add (cum_mono_upto (fun k hk ↦ hA k (Nat.lt_succ_iff.mp hk)) hab hb)
      (cum_mono_upto (fun k hk ↦ hB k (Nat.lt_succ_iff.mp hk)) hab hb)
  have ht (k : ℕ) (hk : k ≤ d) :
      onesBefore (runBitFn L d A B) (A (k + 1) + B k) =
        onesBefore (runBitFn L d A B) (A k + B k) + (A (k + 1) - A k) := by
    have h1 := onesBefore_add_const (runBitFn L d A B) (u := A k + B k) (m := A (k + 1) - A k)
      (by have := hPmono (k + 1) (d + 1) (by omega) le_rfl; have := hA k hk; have := hB k hk; omega)
      true fun p hlo hhi ↦ by
        rw [runBitFn_on_block hA hB hk p hlo (by have := hA k hk; have := hB k hk; omega)]
        exact decide_eq_true (by have := hA k hk; omega)
    simpa [show A k + B k + (A (k + 1) - A k) = A (k + 1) + B k by have := hA k hk; omega] using h1
  have hf (k : ℕ) (hk : k ≤ d) :
      onesBefore (runBitFn L d A B) (A (k + 1) + B (k + 1)) =
        onesBefore (runBitFn L d A B) (A (k + 1) + B k) := by
    have h2 := onesBefore_add_const (runBitFn L d A B) (u := A (k + 1) + B k)
      (m := B (k + 1) - B k)
      (by have := hPmono (k + 1) (d + 1) (by omega) le_rfl; have := hB k hk; omega) false
      fun p hlo hhi ↦ by
        rw [runBitFn_on_block hA hB hk p (by have := hA k hk; omega) (by have := hB k hk; omega)]
        exact decide_eq_false (by omega)
    simpa [show A (k + 1) + B k + (B (k + 1) - B k) = A (k + 1) + B (k + 1) by
      have := hB k hk; omega] using h2
  have hend (k : ℕ) (hk : k ≤ d + 1) : onesBefore (runBitFn L d A B) (A k + B k) = A k := by
    induction k with
    | zero => rw [hA0, hB0, onesBefore_zero]
    | succ k ih =>
      have hkd : k ≤ d := Nat.lt_succ_iff.mp hk
      rw [hf k hkd, ht k hkd, ih (by omega), Nat.add_sub_of_le (hA k hkd)]
  exact ⟨hend, fun k hk ↦ by rw [ht k hk, hend k (by omega), Nat.add_sub_of_le (hA k hk)]⟩

private lemma ofFn_runBitFn {L d : ℕ} {A B : ℕ → ℕ}
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hPL : A (d + 1) + B (d + 1) = L)
    (hA : ∀ k ≤ d, A k ≤ A (k + 1)) (hB : ∀ k ≤ d, B k ≤ B (k + 1)) :
    List.ofFn (runBitFn L d A B) =
      (List.range (d + 1)).flatMap fun k ↦
        List.replicate (A (k + 1) - A k) true ++ List.replicate (B (k + 1) - B k) false := by
  have hPmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d + 1) : A a + B a ≤ A b + B b :=
    Nat.add_le_add (cum_mono_upto (fun k hk ↦ hA k (Nat.lt_succ_iff.mp hk)) hab hb)
      (cum_mono_upto (fun k hk ↦ hB k (Nat.lt_succ_iff.mp hk)) hab hb)
  suffices ∀ m ≤ d + 1, (List.ofFn (runBitFn L d A B)).take (A m + B m) =
      (List.range m).flatMap fun k ↦
        List.replicate (A (k + 1) - A k) true ++ List.replicate (B (k + 1) - B k) false by
    have h := this (d + 1) le_rfl
    rwa [hPL, List.take_of_length_le (by simp)] at h
  intro m hm; induction m with
  | zero => simp [hA0, hB0]
  | succ m ih =>
    have hmd : m ≤ d := Nat.lt_succ_iff.mp hm
    have ht := take_ofFn_add_const (runBitFn L d A B) (u := A m + B m) (m := A (m + 1) - A m)
      (by have := hPmono (m + 1) (d + 1) hm le_rfl; have := hA m hmd; have := hB m hmd; omega) true
      fun p hlo hhi ↦ by
        rw [runBitFn_on_block hA hB hmd p hlo (by have := hA m hmd; have := hB m hmd; omega)]
        exact decide_eq_true (by have := hA m hmd; omega)
    have hf := take_ofFn_add_const (runBitFn L d A B) (u := A (m + 1) + B m)
      (m := B (m + 1) - B m)
      (by have := hPmono (m + 1) (d + 1) hm le_rfl; have := hB m hmd; omega) false
      fun p hlo hhi ↦ by
        rw [runBitFn_on_block hA hB hmd p (by have := hA m hmd; omega) (by have := hB m hmd; omega)]
        exact decide_eq_false (by omega)
    rw [show A m + B m + (A (m + 1) - A m) = A (m + 1) + B m by have := hA m hmd; omega] at ht
    rw [show A (m + 1) + B m + (B (m + 1) - B m) = A (m + 1) + B (m + 1) by
      have := hB m hmd; omega, ht, ih (by omega), List.append_assoc] at hf
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact hf

/-- Inverse Frobenius map $\Phi^{-1} : \mathscr{P}^{(s)}_{L - s} \to \mathcal{H}(L, s)$
constructing the run-length bit sequence from the Frobenius arm and leg lengths of $\lambda$. -/
def frobeniusPhiInv {L s : ℕ} (hs : s ≤ L) (lam : BoundedParts s (L - s)) : BitSeq L s :=
  ⟨runBitFn L lam.1.durfee (frobeniusAlphaCum s lam.1) (frobeniusBetaCum L s lam.1), by
    have hPL := frobeniusCum_durfee_succ hs lam.1
    have hc := (onesBefore_runBitFn rfl rfl hPL (frobeniusAlphaCum_step lam).1
      (frobeniusBetaCum_step lam).1).1 (lam.1.durfee + 1) le_rfl
    rwa [hPL, onesBefore_self, frobeniusAlphaCum_of_gt s lam.1 (Nat.lt_succ_self _)] at hc⟩

private lemma frobeniusPhiInv_val {L s : ℕ} (hs : s ≤ L) (lam : BoundedParts s (L - s)) :
    (frobeniusPhiInv hs lam).1 =
      runBitFn L lam.1.durfee (frobeniusAlphaCum s lam.1) (frobeniusBetaCum L s lam.1) := by rfl

@[simp] theorem frobeniusPhiInv_bot {L s : ℕ} (hs : s ≤ L) :
    frobeniusPhiInv hs ⟨⊥, by simp⟩ = vacuumBitSeq hs := by
  ext p; rw [frobeniusPhiInv_val, vacuumBitSeq_apply]
  have hp : p.1 < frobeniusAlphaCum s (⊥ : YoungDiagram) ((⊥ : YoungDiagram).durfee + 1) +
      frobeniusBetaCum L s (⊥ : YoungDiagram) ((⊥ : YoungDiagram).durfee + 1) := by
    rw [frobeniusCum_durfee_succ hs (⊥ : YoungDiagram)]; exact p.2
  rw [runBitFn_on_block (frobeniusAlphaCum_step ⟨⊥, by simp⟩).1
    (frobeniusBetaCum_step (L := L) ⟨⊥, by simp⟩).1 le_rfl p (by simp) hp]
  simp [frobeniusAlphaCum_def]

/-- Explicit run-length list decomposition of $\Phi^{-1}(\lambda)$ into `true` (`1`) and `false`
(`0`) blocks indexed by the Frobenius coordinates of $\lambda$. -/
theorem ofFn_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L) (lam : BoundedParts s (L - s)) :
    List.ofFn (frobeniusPhiInv hs lam).1 =
      (List.range (lam.1.durfee + 1)).flatMap fun k ↦
        List.replicate
          (frobeniusAlphaCum s lam.1 (k + 1) - frobeniusAlphaCum s lam.1 k) true ++
        List.replicate
          (frobeniusBetaCum L s lam.1 (k + 1) - frobeniusBetaCum L s lam.1 k) false :=
  ofFn_runBitFn rfl rfl (frobeniusCum_durfee_succ hs lam.1) (frobeniusAlphaCum_step lam).1
    (frobeniusBetaCum_step lam).1

private lemma zeroOneTransSet_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) (j : Fin (L - 1)) :
    j ∈ zeroOneTransSet (frobeniusPhiInv hs lam).1 ↔
      ∃ k < lam.1.durfee,
        j.1 + 1 = frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 (k + 1) := by
  have hA := (frobeniusAlphaCum_step lam).1
  have hB := (frobeniusBetaCum_step lam).1
  have hPL := frobeniusCum_durfee_succ hs lam.1
  have hj2 := j.2
  rw [mem_zeroOneTransSet, frobeniusPhiInv_val]
  refine ⟨fun ⟨hf, ht⟩ ↦ ?_, fun ⟨k, hkd, heq⟩ ↦ ?_⟩
  · have hj_lt : j.1 < frobeniusAlphaCum s lam.1 (lam.1.durfee + 1) +
        frobeniusBetaCum L s lam.1 (lam.1.durfee + 1) := by rw [hPL]; omega
    obtain ⟨k, hkd, hklo, hkhi⟩ := exists_block_of_lt
      (P := fun r ↦ frobeniusAlphaCum s lam.1 r + frobeniusBetaCum L s lam.1 r) rfl
      (fun r hr ↦ Nat.add_le_add (hA r hr) (hB r hr)) hj_lt
    rw [runBitFn_on_block hA hB hkd ⟨j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      decide_eq_false_iff_not] at hf
    dsimp at hf
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hkhi) with hlt1 | heq1
    · rw [runBitFn_on_block hA hB hkd ⟨j.1 + 1, by omega⟩ (by dsimp; omega) hlt1,
        decide_eq_true_eq] at ht
      dsimp at ht; omega
    · refine ⟨k, ?_, heq1⟩; by_contra hge
      rw [show k = lam.1.durfee by omega] at heq1; omega
  · have hB_lt := (frobeniusBetaCum_step lam).2 k hkd
    have hA_lt := (frobeniusAlphaCum_step lam).2 (k + 1) (by omega) hkd
    have hB1 := hB (k + 1) hkd
    have hA0 := hA k hkd.le
    refine ⟨?_, ?_⟩
    · rw [runBitFn_on_block hA hB hkd.le ⟨j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact decide_eq_false (by dsimp; omega)
    · rw [runBitFn_on_block hA hB hkd ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact decide_eq_true (by dsimp; omega)

private lemma trans_counts_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) {k : ℕ} (hkd : k < lam.1.durfee) :
    ∃ j ∈ zeroOneTransSet (frobeniusPhiInv hs lam).1,
      j.1 + 1 = frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 (k + 1) ∧
        j.1 - onesBefore (frobeniusPhiInv hs lam).1 j.1 =
          lam.1.frobeniusArm (lam.1.durfee - 1 - k) ∧
        onesBefore (frobeniusPhiInv hs lam).1 j.1 =
          lam.1.frobeniusLeg (lam.1.durfee - 1 - k) := by
  have hPL := frobeniusCum_durfee_succ hs lam.1
  have hcnt := (onesBefore_runBitFn rfl rfl hPL (frobeniusAlphaCum_step lam).1
    (frobeniusBetaCum_step lam).1).1 (k + 1) (by omega)
  have hBk1 := frobeniusBetaCum_of_le L s lam.1 (by omega : 1 ≤ k + 1) hkd
  have hAk1 := frobeniusAlphaCum_of_le s lam.1 (by omega : 1 ≤ k + 1) hkd
  have hltL1 : frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 (k + 1) - 1 <
      L - 1 := by
    have h1 := (frobeniusAlphaCum_step lam).2 (k + 1) (by omega) hkd
    have h2 := (frobeniusBetaCum_step lam).1 (k + 1) hkd
    have h3 := frobeniusPosCum_mono lam (a := k + 1 + 1) (b := lam.1.durfee + 1) (by omega) le_rfl
    rw [hPL] at h3; omega
  let j : Fin (L - 1) :=
    ⟨frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 (k + 1) - 1, hltL1⟩
  have hj : j.1 + 1 = frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 (k + 1) := by
    dsimp [j]; omega
  have hj_mem : j ∈ zeroOneTransSet (frobeniusPhiInv hs lam).1 :=
    (zeroOneTransSet_frobeniusPhiInv hs lam j).mpr ⟨k, hkd, hj⟩
  have ho := onesBefore_succ (frobeniusPhiInv hs lam).1 (k := j.1) (by omega)
  rw [(mem_zeroOneTransSet.mp hj_mem).1, hj] at ho
  rw [← frobeniusPhiInv_val hs] at hcnt
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ho
  have ho_eq : onesBefore (frobeniusPhiInv hs lam).1 j.1 =
      lam.1.frobeniusLeg (lam.1.durfee - 1 - k) := by
    rw [← ho, hcnt, hAk1, show lam.1.durfee - (k + 1) = lam.1.durfee - 1 - k by omega]
  refine ⟨j, hj_mem, hj, ?_, ho_eq⟩
  rw [ho_eq, ← show lam.1.durfee - (k + 1) = lam.1.durfee - 1 - k by omega]; omega

/-- Left-right inverse identity $\Phi(\Phi^{-1}(\lambda)) = \lambda$. -/
@[simp] theorem frobeniusPhi_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    frobeniusPhi (frobeniusPhiInv hs lam) = lam := by
  ext1; refine eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_
  · rw [frobeniusPhi_val, frobeniusTop_ofFrobeniusSets]; ext a
    simp only [bitTopSet, Finset.mem_image, mem_frobeniusTop_iff]
    refine ⟨fun ⟨j, hj, ha⟩ ↦ ?_, fun ⟨i, hi, ha⟩ ↦ ?_⟩
    · obtain ⟨k, hkd, hj_eq⟩ := (zeroOneTransSet_frobeniusPhiInv hs lam j).mp hj
      obtain ⟨j', _, hj'_eq, hz, _⟩ := trans_counts_frobeniusPhiInv hs lam hkd
      exact ⟨lam.1.durfee - 1 - k, by omega, by rw [← ha, show j = j' from Fin.ext (by omega), hz]⟩
    · obtain ⟨j, hj_mem, _, hz, _⟩ :=
        trans_counts_frobeniusPhiInv hs lam (k := lam.1.durfee - 1 - i) (by omega)
      exact ⟨j, hj_mem, by rw [hz, show lam.1.durfee - 1 - (lam.1.durfee - 1 - i) = i by omega, ha]⟩
  · rw [frobeniusPhi_val, frobeniusBot_ofFrobeniusSets]; ext b
    simp only [bitBotSet, Finset.mem_image, mem_frobeniusBot_iff]
    refine ⟨fun ⟨j, hj, hb⟩ ↦ ?_, fun ⟨i, hi, hb⟩ ↦ ?_⟩
    · obtain ⟨k, hkd, hj_eq⟩ := (zeroOneTransSet_frobeniusPhiInv hs lam j).mp hj
      obtain ⟨j', _, hj'_eq, _, ho⟩ := trans_counts_frobeniusPhiInv hs lam hkd
      exact ⟨lam.1.durfee - 1 - k, by omega, by rw [← hb, show j = j' from Fin.ext (by omega), ho]⟩
    · obtain ⟨j, hj_mem, _, _, ho⟩ :=
        trans_counts_frobeniusPhiInv hs lam (k := lam.1.durfee - 1 - i) (by omega)
      exact ⟨j, hj_mem, by rw [ho, show lam.1.durfee - 1 - (lam.1.durfee - 1 - i) = i by omega, hb]⟩

private lemma eq_decide_of_no_zeroOne_on_Ico {L : ℕ} (η : Fin L → Bool) {u v : ℕ} (huv : u ≤ v)
    (hv : v ≤ L)
    (hno : ∀ j : Fin (L - 1), u ≤ j.1 → j.1 + 1 < v → j ∉ zeroOneTransSet η) :
    ∀ p : Fin L, u ≤ p.1 → p.1 < v →
      η p = decide (p.1 < u + (onesBefore η v - onesBefore η u)) := by
  induction v with
  | zero => intro p hup hpv; omega
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt_uv
    · intro p hup hpv; omega
    · have hu_le : u ≤ v := Nat.lt_succ_iff.mp hlt_uv
      have ih_v := ih hu_le (by omega) fun j h1 h2 ↦ hno j h1 (by omega)
      have hones_le := onesBefore_mono η hu_le
      have hα_le : u + (onesBefore η v - onesBefore η u) ≤ v := by
        have := add_onesBefore_le η hu_le (by omega); omega
      rw [onesBefore_succ η (by omega)]
      intro p hup hpv
      cases hηv : η ⟨v, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hpv) with hp_lt | hp_eq
        · exact ih_v p hup hp_lt
        · rw [show p = ⟨v, by omega⟩ from Fin.ext hp_eq, hηv]
          exact (decide_eq_false (by dsimp; omega)).symm
      · simp only [↓reduceIte]
        have hfull : u + (onesBefore η v - onesBefore η u) = v := by
          by_contra hne
          have hv1_f : η ⟨v - 1, by omega⟩ = false := by
            rw [ih_v ⟨v - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact decide_eq_false (by dsimp; omega)
          have hmem : (⟨v - 1, by omega⟩ : Fin (L - 1)) ∈ zeroOneTransSet η := by
            rw [mem_zeroOneTransSet]
            exact ⟨hv1_f, by simpa [show v - 1 + 1 = v by omega] using hηv⟩
          exact hno ⟨v - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hmem
        rw [show u + (onesBefore η v + 1 - onesBefore η u) = v + 1 by omega, decide_eq_true hpv]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hpv) with hp_lt | hp_eq
        · rw [ih_v p hup hp_lt, hfull]; exact decide_eq_true hp_lt
        · rw [show p = ⟨v, by omega⟩ from Fin.ext hp_eq, hηv]

/-- Right-left inverse identity $\Phi^{-1}(\Phi(\eta)) = \eta$. -/
@[simp] theorem frobeniusPhiInv_frobeniusPhi {L s : ℕ} (hs : s ≤ L) (η : BitSeq L s) :
    frobeniusPhiInv hs (frobeniusPhi η) = η := by
  let lam := frobeniusPhi η
  let T := zeroOneTransSet η.1
  let d := lam.1.durfee
  have hd_eq : d = T.card := by
    change (frobeniusPhi η).1.durfee = _
    rw [frobeniusPhi_val, durfee_ofFrobeniusSets, card_bitTopSet]
  let e : Fin d ↪o Fin (L - 1) := T.orderEmbOfFin hd_eq.symm
  have harm_eq (k : Fin d) :
      lam.1.frobeniusArm (d - 1 - k.1) = (e k).1 - onesBefore η.1 (e k).1 := by
    have htop : lam.1.frobeniusTop = bitTopSet η.1 := by
      change (frobeniusPhi η).1.frobeniusTop = _
      rw [frobeniusPhi_val, frobeniusTop_ofFrobeniusSets]
    have hf1 := Finset.orderEmbOfFin_unique (card_frobeniusTop lam.1)
      (fun r : Fin d ↦ mem_frobeniusTop_iff.mpr ⟨d - 1 - r.1, by omega, rfl⟩)
      (fun r₁ r₂ hlt ↦ frobeniusArm_lt_frobeniusArm (by have := r₂.2; omega)
        (by have := r₁.2; omega))
    have hf2 := Finset.orderEmbOfFin_unique (card_frobeniusTop lam.1)
      (fun r : Fin d ↦ htop ▸ Finset.mem_image.mpr
        ⟨e r, Finset.orderEmbOfFin_mem T hd_eq.symm r, rfl⟩)
      (fun r₁ r₂ hlt ↦ strictMonoOn_bitTop η.1 (Finset.orderEmbOfFin_mem T hd_eq.symm r₁)
        (Finset.orderEmbOfFin_mem T hd_eq.symm r₂) (e.strictMono hlt))
    exact congrFun (hf1.trans hf2.symm) k
  have hleg_eq (k : Fin d) : lam.1.frobeniusLeg (d - 1 - k.1) = onesBefore η.1 (e k).1 := by
    have hbot : lam.1.frobeniusBot = bitBotSet η.1 := by
      change (frobeniusPhi η).1.frobeniusBot = _
      rw [frobeniusPhi_val, frobeniusBot_ofFrobeniusSets]
    have hf1 := Finset.orderEmbOfFin_unique (card_frobeniusBot lam.1)
      (fun r : Fin d ↦ mem_frobeniusBot_iff.mpr ⟨d - 1 - r.1, by omega, rfl⟩)
      (fun r₁ r₂ hlt ↦ frobeniusLeg_lt_frobeniusLeg (by have := r₂.2; omega)
        (by have := r₁.2; omega))
    have hf2 := Finset.orderEmbOfFin_unique (card_frobeniusBot lam.1)
      (fun r : Fin d ↦ hbot ▸ Finset.mem_image.mpr
        ⟨e r, Finset.orderEmbOfFin_mem T hd_eq.symm r, rfl⟩)
      (fun r₁ r₂ hlt ↦ strictMonoOn_bitBot η.1 (Finset.orderEmbOfFin_mem T hd_eq.symm r₁)
        (Finset.orderEmbOfFin_mem T hd_eq.symm r₂) (e.strictMono hlt))
    exact congrFun (hf1.trans hf2.symm) k
  let A := frobeniusAlphaCum s lam.1
  let B := frobeniusBetaCum L s lam.1
  have hAB_vals (m : ℕ) (hm : m ≤ d + 1) :
      onesBefore η.1 (A m + B m) = A m ∧
        (∀ hm1 : 1 ≤ m, ∀ hmd : m ≤ d, A m + B m = (e ⟨m - 1, by omega⟩).1 + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [A, B, onesBefore_zero]
    · rcases le_or_gt m d with hmd | hgt
      · let km : Fin d := ⟨m - 1, by omega⟩
        have he0 : η.1 ⟨(e km).1, by omega⟩ = false :=
          (mem_zeroOneTransSet.mp (Finset.orderEmbOfFin_mem T hd_eq.symm km)).1
        have hAm : A m = onesBefore η.1 (e km).1 := by
          rw [show A m = frobeniusAlphaCum s lam.1 m from rfl,
            frobeniusAlphaCum_of_le s lam.1 (Nat.pos_of_ne_zero hm0) hmd,
            show lam.1.durfee - m = d - 1 - km.1 by dsimp [d, km]; omega, hleg_eq km]
        have hBm : B m = (e km).1 - onesBefore η.1 (e km).1 + 1 := by
          rw [show B m = frobeniusBetaCum L s lam.1 m from rfl,
            frobeniusBetaCum_of_le L s lam.1 (Nat.pos_of_ne_zero hm0) hmd,
            show lam.1.durfee - m = d - 1 - km.1 by dsimp [d, km]; omega, harm_eq km]
        have hsum_e : A m + B m = (e km).1 + 1 := by
          have := onesBefore_le_self η.1 (k := (e km).1) (by omega); omega
        refine ⟨?_, fun _ _ ↦ hsum_e⟩
        rw [hsum_e, onesBefore_succ η.1 (by omega), he0, hAm]; simp
      · obtain rfl : m = d + 1 := by omega
        have hPL : A (d + 1) + B (d + 1) = L := frobeniusCum_durfee_succ hs lam.1
        rw [hPL, onesBefore_self, η.2,
          show A (d + 1) = s from frobeniusAlphaCum_of_gt s lam.1 (Nat.lt_succ_self _)]
        exact ⟨rfl, fun _ hle ↦ absurd hle (by omega)⟩
  have hPL : A (d + 1) + B (d + 1) = L := frobeniusCum_durfee_succ hs lam.1
  ext p
  obtain ⟨k, hkd, hklo, hkhi⟩ := exists_block_of_lt (P := fun r ↦ A r + B r) rfl
    (fun r hr ↦ Nat.add_le_add ((frobeniusAlphaCum_step lam).1 r hr)
      ((frobeniusBetaCum_step lam).1 r hr)) (by omega : p.1 < A (d + 1) + B (d + 1))
  rw [frobeniusPhiInv_val, runBitFn_on_block (frobeniusAlphaCum_step lam).1
    (frobeniusBetaCum_step lam).1 hkd p hklo hkhi]
  have hno (j : Fin (L - 1)) (hjlo : A k + B k ≤ j.1) (hjhi : j.1 + 1 < A (k + 1) + B (k + 1))
      (hjT : j ∈ T) : False := by
    have hj_set : j ∈ (T : Set (Fin (L - 1))) := hjT
    rw [← Finset.range_orderEmbOfFin T hd_eq.symm] at hj_set
    obtain ⟨idx, rfl⟩ := hj_set
    have h1 := (hAB_vals (idx.1 + 1) (by omega)).2 (by omega) (by omega)
    rw [show (⟨idx.1 + 1 - 1, by omega⟩ : Fin d) = idx from Fin.ext (Nat.add_sub_cancel _ _)] at h1
    rcases lt_or_ge idx.1 k with hlt | hge
    · have := frobeniusPosCum_mono lam (a := idx.1 + 1) (b := k) (by omega) (by omega)
      dsimp only [A, B, e] at h1 hjlo; omega
    · have := frobeniusPosCum_mono lam (a := k + 1) (b := idx.1 + 1) (by omega) (by omega)
      dsimp only [A, B, e] at h1 hjhi; omega
  have hPk_le : A k + B k ≤ A (k + 1) + B (k + 1) :=
    frobeniusPosCum_mono lam (Nat.le_succ k) (by omega)
  have hPk1_L : A (k + 1) + B (k + 1) ≤ L := hPL ▸ frobeniusPosCum_mono lam (by omega) le_rfl
  rw [eq_decide_of_no_zeroOne_on_Ico η.1 hPk_le hPk1_L hno p hklo hkhi,
    (hAB_vals (k + 1) (by omega)).1, (hAB_vals k (by omega)).1]
  have := (frobeniusAlphaCum_step lam).1 k hkd; dsimp only [A, B]; congr 2; omega

/-- Energy preservation $E(\Phi^{-1}(\lambda)) = |\lambda|$ for every
$\lambda \in \mathscr{P}^{(s)}_{L - s}$. -/
@[simp] theorem bitEnergy_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    bitEnergy (frobeniusPhiInv hs lam).1 = lam.1.card := by
  rw [← card_frobeniusPhi (frobeniusPhiInv hs lam), frobeniusPhi_frobeniusPhiInv]

/-- Explicit energy-preserving Frobenius bijection
$\Phi : \mathcal{H}(L, s) \simeq \mathscr{P}^{(s)}_{L - s}$ for $s \le L$. -/
def frobeniusEquiv {L s : ℕ} (hs : s ≤ L) : BitSeq L s ≃ BoundedParts s (L - s) where
  toFun := frobeniusPhi
  invFun := frobeniusPhiInv hs
  left_inv := frobeniusPhiInv_frobeniusPhi hs
  right_inv := frobeniusPhi_frobeniusPhiInv hs

@[simp] theorem frobeniusEquiv_apply {L s : ℕ} (hs : s ≤ L) (η : BitSeq L s) :
    frobeniusEquiv hs η = frobeniusPhi η := by rfl
@[simp] theorem frobeniusEquiv_symm_apply {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    (frobeniusEquiv hs).symm lam = frobeniusPhiInv hs lam := by rfl
theorem frobeniusEquiv_vacuumBitSeq {L s : ℕ} (hs : s ≤ L) :
    (frobeniusEquiv hs (vacuumBitSeq hs)).1 = ⊥ := frobeniusPhi_vacuumBitSeq hs
theorem frobeniusEquiv_symm_bot {L s : ℕ} (hs : s ≤ L) :
    (frobeniusEquiv hs).symm ⟨⊥, by simp⟩ = vacuumBitSeq hs := frobeniusPhiInv_bot hs

/-- Energy preservation $|\Phi(\eta)| = E(\eta)$ for the bundled equivalence `frobeniusEquiv`. -/
theorem card_frobeniusEquiv {L s : ℕ} (hs : s ≤ L) (η : BitSeq L s) :
    (frobeniusEquiv hs η).1.card = bitEnergy η.1 := card_frobeniusPhi η

/-- Inverse energy preservation $E(\Phi^{-1}(\lambda)) = |\lambda|$ for `frobeniusEquiv.symm`. -/
theorem bitEnergy_frobeniusEquiv_symm {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    bitEnergy ((frobeniusEquiv hs).symm lam).1 = lam.1.card := bitEnergy_frobeniusPhiInv hs lam

end FrobeniusBijection

/-! ### 2. Figure 1 and Worked Example 6 (`L = 15, s = 7`) -/

section WorkedExample6

/-- Partition $\lambda = (7, 7, 5, 4, 4, 2, 1)$ with Frobenius representation
$F(\lambda) = (6, 5, 2, 0 \mid 6, 4, 2, 1)$ and energy $|\lambda| = 30$. -/
def fig1Diag : YoungDiagram :=
  ofRowLensFin ![7, 7, 5, 4, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Bit sequence $\eta = 101001100011010 \in \mathcal{H}(15, 7)$ of energy $E(\eta) = 30$. -/
def example6BitSeq : BitSeq 15 7 :=
  ⟨![true, false, true, false, false, true, true, false, false, false, true, true, false, true,
      false], by rw [bitWeight_def]; decide⟩

/-- Verification of the Frobenius coordinates $F(\lambda) = (6, 5, 2, 0 \mid 6, 4, 2, 1)$, Durfee
side $d(\lambda) = 4$, and cell count $|\lambda| = 30$ for $\lambda = (7, 7, 5, 4, 4, 2, 1)$. -/
theorem fig1_frobenius_representation :
    fig1Diag.durfee = 4 ∧ fig1Diag.frobeniusTop = {6, 5, 2, 0} ∧
      fig1Diag.frobeniusBot = {6, 4, 2, 1} ∧ fig1Diag.card = 30 := by
  have hd : fig1Diag.durfee = 4 := by
    have hlt : 3 < fig1Diag.durfee :=
      lt_durfee_iff.mpr ((mem_ofRowLensFin_iff _ _).mpr ⟨by decide, by decide⟩)
    have hnot : ¬ 4 < fig1Diag.durfee := fun h ↦ by
      obtain ⟨hi4, h4⟩ := (mem_ofRowLensFin_iff _ _).mp (lt_durfee_iff.mp h)
      revert hi4 h4; decide
    omega
  have htop : fig1Diag.frobeniusTop = {6, 5, 2, 0} := by
    rw [frobeniusTop_def, hd, show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusArm_eq_rowLen_sub, fig1Diag]
    rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩, rowLen_ofRowLensFin _ _ ⟨1, by decide⟩,
      rowLen_ofRowLensFin _ _ ⟨2, by decide⟩, rowLen_ofRowLensFin _ _ ⟨3, by decide⟩]; decide
  have hbot : fig1Diag.frobeniusBot = {6, 4, 2, 1} := by
    rw [frobeniusBot_def, hd, show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusLeg_eq_colLen_sub, fig1Diag,
      colLen_ofRowLensFin]; decide
  exact ⟨hd, htop, hbot, by rw [fig1Diag, card_ofRowLensFin]; decide⟩

/-- Verification of $\Phi(101001100011010) = (7, 7, 5, 4, 4, 2, 1)$ and
$E(\eta) = |\Phi(\eta)| = 30$ at $(L, s) = (15, 7)$. -/
theorem example6_frobeniusEquiv_and_energy :
    (frobeniusEquiv (by decide : 7 ≤ 15) example6BitSeq).1 = fig1Diag ∧
      bitEnergy example6BitSeq.1 = 30 ∧ fig1Diag.card = 30 := by
  obtain ⟨_, htop, hbot, hcard⟩ := fig1_frobenius_representation
  have hphi : (frobeniusEquiv (by decide : 7 ≤ 15) example6BitSeq).1 = fig1Diag := by
    apply eq_of_frobeniusTop_eq_and_frobeniusBot_eq
    · rw [frobeniusEquiv_apply, frobeniusPhi_val, frobeniusTop_ofFrobeniusSets, htop]; decide
    · rw [frobeniusEquiv_apply, frobeniusPhi_val, frobeniusBot_ofFrobeniusSets, hbot]; decide
  exact ⟨hphi, by rw [← card_frobeniusEquiv (by decide : 7 ≤ 15) example6BitSeq, hphi, hcard],
    hcard⟩

end WorkedExample6

/-! ### 3. Statistic $\mathcal{E}_1(\lambda; n)$ and Compatibility with $\varepsilon_1$ -/

section FrobeniusEps1

/-- Extended Frobenius leg sequence $y_i(\lambda; n)$ with $y_0 = n$ and
$y_i = \mathrm{frobeniusLeg}(\lambda, i - 1)$ for $i \ge 1$. -/
def frobeniusY (n : ℕ) (μ : YoungDiagram) (i : ℕ) : ℤ :=
  if i = 0 then (n : ℤ) else (μ.frobeniusLeg (i - 1) : ℤ)
theorem frobeniusY_def (n : ℕ) (μ : YoungDiagram) (i : ℕ) :
    frobeniusY n μ i = if i = 0 then (n : ℤ) else (μ.frobeniusLeg (i - 1) : ℤ) := by rfl
@[simp] theorem frobeniusY_zero (n : ℕ) (μ : YoungDiagram) : frobeniusY n μ 0 = (n : ℤ) := by rfl
@[simp] theorem frobeniusY_succ (n : ℕ) (μ : YoungDiagram) (i : ℕ) :
    frobeniusY n μ (i + 1) = (μ.frobeniusLeg i : ℤ) := by rfl

/-- Shifted Frobenius arm sequence $x_{i+1}(\lambda)$ with
$x_{i+1} = \mathrm{frobeniusArm}(\lambda, i)$ for $0 \le i < d(\lambda)$ and
$x_{d(\lambda)+1} = -1$ for $i \ge d(\lambda)$. -/
def frobeniusXNext (μ : YoungDiagram) (i : ℕ) : ℤ :=
  if i < μ.durfee then (μ.frobeniusArm i : ℤ) else -1
theorem frobeniusXNext_def (μ : YoungDiagram) (i : ℕ) :
    frobeniusXNext μ i = if i < μ.durfee then (μ.frobeniusArm i : ℤ) else -1 := by rfl
theorem frobeniusXNext_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    frobeniusXNext μ i = (μ.frobeniusArm i : ℤ) := by simp [frobeniusXNext_def, hi]
theorem frobeniusXNext_of_ge {μ : YoungDiagram} {i : ℕ} (hi : μ.durfee ≤ i) :
    frobeniusXNext μ i = -1 := by simp [frobeniusXNext_def, not_lt.mpr hi]
@[simp] theorem frobeniusXNext_durfee (μ : YoungDiagram) : frobeniusXNext μ μ.durfee = -1 :=
  frobeniusXNext_of_ge le_rfl

/-- Partition statistic
$\mathcal{E}_1(\lambda; n) = \max_{0 \le i \le d(\lambda)} (y_i - x_{i+1}) - 1$ with $y_0 = n$
and $x_{d(\lambda)+1} = -1$. -/
def frobeniusEps1 (μ : YoungDiagram) (n : ℕ) : ℕ :=
  Int.toNat (((Finset.range (μ.durfee + 1)).image fun i ↦
    frobeniusY n μ i - frobeniusXNext μ i).max' (by simp) - 1)
theorem frobeniusEps1_def (μ : YoungDiagram) (n : ℕ) :
    frobeniusEps1 μ n = Int.toNat (((Finset.range (μ.durfee + 1)).image fun i ↦
      frobeniusY n μ i - frobeniusXNext μ i).max' (by simp) - 1) := by rfl
@[simp] theorem frobeniusEps1_bot (n : ℕ) : frobeniusEps1 ⊥ n = n := by
  simp [frobeniusEps1_def, frobeniusY_def, frobeniusXNext_def]

/-- Exact integer value of $\mathcal{E}_1(\lambda; n)$ without `Int.toNat` truncation for every
Young diagram $\lambda$ and parameter $n \in \mathbb{N}$. -/
theorem coe_frobeniusEps1 (μ : YoungDiagram) (n : ℕ) :
    (frobeniusEps1 μ n : ℤ) =
      ((Finset.range (μ.durfee + 1)).image fun i ↦
        frobeniusY n μ i - frobeniusXNext μ i).max' (by simp) - 1 := by
  have hyd : 0 ≤ frobeniusY n μ μ.durfee := by rw [frobeniusY_def]; split_ifs <;> positivity
  have hge1 : 1 ≤ ((Finset.range (μ.durfee + 1)).image fun i ↦
      frobeniusY n μ i - frobeniusXNext μ i).max' (by simp) := by
    refine le_trans ?_ (Finset.le_max' _ (frobeniusY n μ μ.durfee - frobeniusXNext μ μ.durfee)
      (Finset.mem_image.mpr ⟨μ.durfee, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩))
    rw [frobeniusXNext_durfee]; omega
  rw [frobeniusEps1_def, Int.toNat_of_nonneg (by omega)]

theorem frobeniusEps1_le_iff {μ : YoungDiagram} {n r : ℕ} :
    frobeniusEps1 μ n ≤ r ↔
      ∀ i ≤ μ.durfee, frobeniusY n μ i - frobeniusXNext μ i - 1 ≤ (r : ℤ) := by
  rw [← Int.ofNat_le, coe_frobeniusEps1]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have := Finset.le_max'
      ((Finset.range (μ.durfee + 1)).image fun j ↦ frobeniusY n μ j - frobeniusXNext μ j) _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
    omega
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((Finset.range (μ.durfee + 1)).image fun j ↦ frobeniusY n μ j - frobeniusXNext μ j)
      (by simp))
    have := h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)); omega

/-- Upper bound $\mathcal{E}_1(\lambda; n) \le n$ whenever $\lambda$ has at most $n$ parts. -/
theorem frobeniusEps1_le_of_colLen_zero_le {μ : YoungDiagram} {n : ℕ} (hcol : μ.colLen 0 ≤ n) :
    frobeniusEps1 μ n ≤ n := by
  rw [frobeniusEps1_le_iff]; intro i hi
  have hx : -1 ≤ frobeniusXNext μ i := by rw [frobeniusXNext_def]; split_ifs <;> omega
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [frobeniusY_zero]; omega
  · have hne : μ ≠ ⊥ := mt durfee_eq_zero_iff.mpr (by omega)
    have hleg0 := (colLen_zero_eq_frobeniusLeg_zero_add_one hne).symm
    have hleg_le : μ.frobeniusLeg (i - 1) ≤ μ.frobeniusLeg 0 :=
      if h0 : i - 1 = 0 then by rw [h0]
      else (frobeniusLeg_lt_frobeniusLeg (Nat.pos_of_ne_zero h0) (by omega)).le
    rw [frobeniusY_def, ite_eq_right hi0]; omega

/-- Upper bound $\mathcal{E}_1(\lambda; s) \le s$ for every $\lambda \in \mathscr{P}^{(s)}_l$. -/
theorem frobeniusEps1_boundedParts_le {s l : ℕ} (lam : BoundedParts s l) :
    frobeniusEps1 lam.1 s ≤ s := frobeniusEps1_le_of_colLen_zero_le lam.2.1

private lemma pathEnc_runBitFn_ge_mid {L d : ℕ} {A B : ℕ → ℕ}
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hPL : A (d + 1) + B (d + 1) = L)
    (hA : ∀ k ≤ d, A k ≤ A (k + 1)) (hB : ∀ k ≤ d, B k ≤ B (k + 1)) :
    (∀ k ≤ d, pathEnc (runBitFn L d A B) (A (k + 1) + B k) = (B k : ℤ) - (A (k + 1) : ℤ)) ∧
      ∀ j ≤ L, ∃ k ≤ d,
        pathEnc (runBitFn L d A B) (A (k + 1) + B k) ≤ pathEnc (runBitFn L d A B) j := by
  have hPmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d + 1) : A a + B a ≤ A b + B b :=
    Nat.add_le_add (cum_mono_upto (fun k hk ↦ hA k (Nat.lt_succ_iff.mp hk)) hab hb)
      (cum_mono_upto (fun k hk ↦ hB k (Nat.lt_succ_iff.mp hk)) hab hb)
  obtain ⟨hend, hmid⟩ := onesBefore_runBitFn hA0 hB0 hPL hA hB
  have hval (k : ℕ) (hkd : k ≤ d) :
      pathEnc (runBitFn L d A B) (A (k + 1) + B k) = (B k : ℤ) - (A (k + 1) : ℤ) := by
    have hQL : A (k + 1) + B k ≤ L := by
      have := hPmono (k + 1) (d + 1) (by omega) le_rfl; have := hB k hkd; omega
    rw [pathEnc_eq_sub_two_mul_onesBefore _ hQL, hmid k hkd]; omega
  refine ⟨hval, fun j hjL ↦ ?_⟩
  have hblk : ∃ k ≤ d, A k + B k ≤ j ∧ j ≤ A (k + 1) + B (k + 1) := by
    rcases eq_or_lt_of_le hjL with rfl | hlt
    · exact ⟨d, le_rfl, hPL ▸ hPmono d (d + 1) (Nat.le_succ d) le_rfl, hPL.symm.le⟩
    · obtain ⟨k, hkd, h1, h2⟩ := exists_block_of_lt (P := fun r ↦ A r + B r) (by omega)
        (fun r hr ↦ Nat.add_le_add (hA r hr) (hB r hr)) (hPL.symm ▸ hlt)
      exact ⟨k, hkd, h1, h2.le⟩
  obtain ⟨k, hkd, hjlo, hjhi⟩ := hblk
  have h1 := add_onesBefore_le (runBitFn L d A B) hjlo hjL
  have h2 := onesBefore_mono (runBitFn L d A B) hjhi
  rw [hend k (by omega)] at h1; rw [hend (k + 1) (by omega)] at h2
  refine ⟨k, hkd, ?_⟩
  rw [hval k hkd, pathEnc_eq_sub_two_mul_onesBefore _ hjL]; omega

/-- Path-depth evaluation $\varepsilon_1(\Phi^{-1}(\lambda)) = \mathcal{E}_1(\lambda; s)$ for every
$\lambda \in \mathscr{P}^{(s)}_{L - s}$ with $s \le L$. -/
@[simp] theorem epsilonOne_frobeniusPhiInv {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    epsilonOne (frobeniusPhiInv hs lam).1 = frobeniusEps1 lam.1 s := by
  have hPL := frobeniusCum_durfee_succ hs lam.1
  obtain ⟨hval, hmin⟩ := pathEnc_runBitFn_ge_mid rfl rfl hPL
    (frobeniusAlphaCum_step lam).1 (frobeniusBetaCum_step lam).1
  have hQ_eq (k : ℕ) (hkd : k ≤ lam.1.durfee) :
      pathEnc (frobeniusPhiInv hs lam).1
        (frobeniusAlphaCum s lam.1 (k + 1) + frobeniusBetaCum L s lam.1 k) =
        -(frobeniusY s lam.1 (lam.1.durfee - k) - frobeniusXNext lam.1 (lam.1.durfee - k) - 1) := by
    rw [frobeniusPhiInv_val, hval k hkd]
    have hAk1 : (frobeniusAlphaCum s lam.1 (k + 1) : ℤ) =
        frobeniusY s lam.1 (lam.1.durfee - k) := by
      rcases eq_or_lt_of_le hkd with hEq | hlt
      · rw [hEq, Nat.sub_self, frobeniusY_zero,
          frobeniusAlphaCum_of_gt s lam.1 (Nat.lt_succ_self _)]
      · rw [frobeniusAlphaCum_of_le s lam.1 (by omega) hlt, frobeniusY_def,
          ite_eq_right (by omega), show lam.1.durfee - k - 1 = lam.1.durfee - (k + 1) by omega]
    have hBk : (frobeniusBetaCum L s lam.1 k : ℤ) =
        frobeniusXNext lam.1 (lam.1.durfee - k) + 1 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.sub_zero, frobeniusXNext_durfee, frobeniusBetaCum_zero]; simp
      · rw [frobeniusBetaCum_of_le L s lam.1 (Nat.pos_of_ne_zero hk0) hkd,
          frobeniusXNext_of_lt (by omega)]; omega
    omega
  rw [epsilonOne_eq_iff]
  refine ⟨fun j hjL ↦ ?_, ?_⟩
  · obtain ⟨k, hkd, hle⟩ := hmin j hjL
    rw [← frobeniusPhiInv_val hs] at hle
    have hbound := (frobeniusEps1_le_iff (μ := lam.1) (n := s)
      (r := frobeniusEps1 lam.1 s)).mp le_rfl (lam.1.durfee - k) (by omega)
    have hQ := hQ_eq k hkd; omega
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((Finset.range (lam.1.durfee + 1)).image fun r ↦
        frobeniusY s lam.1 r - frobeniusXNext lam.1 r) (by simp))
    have hid : i ≤ lam.1.durfee := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hkd : lam.1.durfee - i ≤ lam.1.durfee := Nat.sub_le _ _
    have hQL : frobeniusAlphaCum s lam.1 (lam.1.durfee - i + 1) +
        frobeniusBetaCum L s lam.1 (lam.1.durfee - i) ≤ L := by
      have h1 := frobeniusPosCum_mono lam (a := lam.1.durfee - i + 1) (b := lam.1.durfee + 1)
        (by omega) le_rfl
      have h2 := (frobeniusBetaCum_step lam).1 (lam.1.durfee - i) hkd; omega
    refine ⟨_, hQL, ?_⟩
    rw [hQ_eq (lam.1.durfee - i) hkd, show lam.1.durfee - (lam.1.durfee - i) = i by omega,
      coe_frobeniusEps1]; omega

/-- Compatibility $\varepsilon_1(\Phi^{-1}(\lambda)) = \mathcal{E}_1(\lambda; s)$ for
`(frobeniusEquiv hs).symm`. -/
theorem epsilonOne_frobeniusEquiv_symm {L s : ℕ} (hs : s ≤ L)
    (lam : BoundedParts s (L - s)) :
    epsilonOne ((frobeniusEquiv hs).symm lam).1 = frobeniusEps1 lam.1 s :=
  epsilonOne_frobeniusPhiInv hs lam

@[simp] theorem frobeniusEps1_frobeniusPhi {L s : ℕ} (η : BitSeq L s) :
    frobeniusEps1 (frobeniusPhi η).1 s = epsilonOne η.1 := by
  have hs : s ≤ L := by have := onesBefore_le_self η.1 le_rfl; rwa [onesBefore_self, η.2] at this
  have h := epsilonOne_frobeniusPhiInv hs (frobeniusPhi η)
  rwa [frobeniusPhiInv_frobeniusPhi hs, eq_comm] at h

/-- Compatibility $\mathcal{E}_1(\Phi(\eta); s) = \varepsilon_1(\eta)$ for every
$\eta \in \mathcal{H}(L, s)$ ($s \le L$). -/
theorem frobeniusEps1_frobeniusEquiv {L s : ℕ} (hs : s ≤ L) (η : BitSeq L s) :
    frobeniusEps1 (frobeniusEquiv hs η).1 s = epsilonOne η.1 :=
  frobeniusEps1_frobeniusPhi η

end FrobeniusEps1

/-! ### 4. Slices $\mathscr{P}^{(n; r)}_{n + a}$ and Andrews–Newman Corollary -/

section PartitionSlicesAndCorollary

/-- Restricted partition slice
$\mathscr{P}^{(n; r)}_l = \{\lambda \in \mathscr{P}^{(n)}_l \mid \mathcal{E}_1(\lambda; n) = r\}$.
-/
abbrev BoundedPartsEps (n l r : ℕ) : Type :=
  {lam : BoundedParts n l // frobeniusEps1 lam.1 n = r}

theorem isEmpty_boundedPartsEps_of_lt {n l r : ℕ} (h : n < r) :
    IsEmpty (BoundedPartsEps n l r) :=
  ⟨fun lam ↦ by have hle := frobeniusEps1_boundedParts_le lam.1; rw [lam.2] at hle; omega⟩

/-- Disjoint decomposition $\mathscr{P}^{(n)}_l = \coprod_{r=0}^n \mathscr{P}^{(n; r)}_l$ by the
statistic $\mathcal{E}_1(\bullet; n)$. -/
def boundedPartsEquivSigmaEps (n l : ℕ) :
    BoundedParts n l ≃ Σ r : Fin (n + 1), BoundedPartsEps n l r where
  toFun lam := ⟨⟨frobeniusEps1 lam.1 n, Nat.lt_succ_of_le (frobeniusEps1_boundedParts_le lam)⟩,
    ⟨lam, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by obtain ⟨⟨_, _⟩, ⟨_, hlam⟩⟩ := p; dsimp only at hlam; subst hlam; rfl

/-- Restricted energy-preserving Frobenius bijection
$\mathcal{H}^{(r)}(L, s) \simeq \mathscr{P}^{(s; r)}_{L - s}$ for $s \le L$ and
$r \in \mathbb{N}$. -/
def bitSeqEpsEquivBoundedPartsEps {L s : ℕ} (hs : s ≤ L) (r : ℕ) :
    BitSeqEps L s r ≃ BoundedPartsEps s (L - s) r where
  toFun η := ⟨frobeniusEquiv hs η.1, by rw [frobeniusEps1_frobeniusEquiv, η.2]⟩
  invFun lam := ⟨(frobeniusEquiv hs).symm lam.1, by rw [epsilonOne_frobeniusEquiv_symm, lam.2]⟩
  left_inv η := Subtype.ext ((frobeniusEquiv hs).left_inv η.1)
  right_inv lam := Subtype.ext ((frobeniusEquiv hs).right_inv lam.1)

@[simp] theorem bitSeqEpsEquivBoundedPartsEps_apply_val {L s : ℕ} (hs : s ≤ L) (r : ℕ)
    (η : BitSeqEps L s r) :
    (bitSeqEpsEquivBoundedPartsEps hs r η).1 = frobeniusPhi η.1 := by rfl
@[simp] theorem bitSeqEpsEquivBoundedPartsEps_symm_apply_val {L s : ℕ} (hs : s ≤ L) (r : ℕ)
    (lam : BoundedPartsEps s (L - s) r) :
    ((bitSeqEpsEquivBoundedPartsEps hs r).symm lam).1 = frobeniusPhiInv hs lam.1 := by rfl

/-- Energy preservation $|\Phi(\eta)| = E(\eta)$ on $\mathcal{H}^{(r)}(L, s)$. -/
theorem card_bitSeqEpsEquivBoundedPartsEps {L s : ℕ} (hs : s ≤ L) (r : ℕ)
    (η : BitSeqEps L s r) :
    (bitSeqEpsEquivBoundedPartsEps hs r η).1.1.card = bitEnergy η.1.1 :=
  card_frobeniusPhi η.1

/-- Energy preservation $E(\Phi^{-1}(\lambda)) = |\lambda|$ on $\mathscr{P}^{(s; r)}_{L - s}$. -/
theorem bitEnergy_bitSeqEpsEquivBoundedPartsEps_symm {L s : ℕ} (hs : s ≤ L) (r : ℕ)
    (lam : BoundedPartsEps s (L - s) r) :
    bitEnergy ((bitSeqEpsEquivBoundedPartsEps hs r).symm lam).1.1 = lam.1.1.card :=
  bitEnergy_frobeniusPhiInv hs lam.1

/-- Restricted partition function $Z^{(r)}_{L, s}(q)$ as a generating sum over
$\mathscr{P}^{(s; r)}_{L - s}$ for $s \le L$. -/
theorem bitZEps_eq_sum_boundedPartsEps (R : Type*) [Semiring R] {L s : ℕ} (hs : s ≤ L) (r : ℕ) :
    bitZEps R L s r =
      ∑ lam : BoundedPartsEps s (L - s) r, (Polynomial.X : R[X]) ^ lam.1.1.card := by
  rw [bitZEps_def]
  exact Fintype.sum_equiv (bitSeqEpsEquivBoundedPartsEps hs r) _ _ fun η ↦
    congrArg ((Polynomial.X : R[X]) ^ ·) (card_bitSeqEpsEquivBoundedPartsEps hs r η).symm

/-- Energy-preserving equivalence $\mathcal{H}^{(r)}(2n + a, n) \simeq \mathscr{P}^{(n; r)}_{n + a}$
specializing `bitSeqEpsEquivBoundedPartsEps` at $L = 2n + a, s = n$. -/
def bitSeqEpsTwoMulAddEquivBoundedPartsEps (n a r : ℕ) :
    BitSeqEps (2 * n + a) n r ≃ BoundedPartsEps n (n + a) r :=
  (bitSeqEpsEquivBoundedPartsEps (by omega : n ≤ 2 * n + a) r).trans
    (Equiv.cast (by rw [show 2 * n + a - n = n + a by omega]))

/-- Bit-sequence configuration sum representation
$Z^{(r)}_{2n + a, n}(q) = \sum_{\eta \in \mathcal{H}^{(r)}(2n + a, n)} q^{E(\eta)}$ over any
commutative ring `R`. -/
theorem bosonicZ_eq_sum_bitSeqEps {R : Type*} [CommRing R] (q : R) (n a r : ℕ) :
    bosonicZ q n a r = ∑ η : BitSeqEps (2 * n + a) n r, q ^ bitEnergy η.1.1 := by
  have hpoly := congrArg (Polynomial.evalRingHom q) (bitZEps_two_mul_add_a R n a r)
  rw [bitZEps_def, map_sum, map_bosonicZ, Polynomial.coe_evalRingHom, Polynomial.eval_X] at hpoly
  rw [← hpoly]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]

/-- Partition configuration sum representation
$Z^{(r)}_{2n + a, n}(q) = \sum_{\lambda \in \mathscr{P}^{(n; r)}_{n + a}} q^{|\lambda|}$ over any
commutative ring `R`. -/
theorem bosonicZ_eq_sum_boundedPartsEps {R : Type*} [CommRing R] (q : R) (n a r : ℕ) :
    bosonicZ q n a r = ∑ lam : BoundedPartsEps n (n + a) r, q ^ lam.1.1.card := by
  have hsub : 2 * n + a - n = n + a := by omega
  have hpoly := (bitZEps_two_mul_add_a R n a r).symm.trans
    (bitZEps_eq_sum_boundedPartsEps R (by omega : n ≤ 2 * n + a) r)
  have heval := congrArg (Polynomial.evalRingHom q) hpoly
  rw [map_bosonicZ, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  rw [heval]
  have hsum : ∀ l (hl : l = n + a),
      (∑ lam : BoundedPartsEps n l r,
        Polynomial.eval q ((Polynomial.X : R[X]) ^ lam.1.1.card)) =
        ∑ lam : BoundedPartsEps n (n + a) r, q ^ lam.1.1.card := by
    rintro _ rfl; refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X]
  exact hsum (2 * n + a - n) hsub

/-- Coefficient enumeration identity: the $q^M$-coefficient of $Z^{(r)}_{2n + a, n}(q)$ counts the
partitions in $\mathscr{P}^{(n)}_{n + a}$ of size $M$ satisfying $\mathcal{E}_1(\lambda; n) = r$. -/
theorem coeff_bosonicZ_eq_card_boundedPartsEps {R : Type*} [CommRing R] (n a r M : ℕ) :
    (bosonicZ (Polynomial.X : R[X]) n a r).coeff M =
      (Fintype.card {lam : BoundedPartsEps n (n + a) r // lam.1.1.card = M} : R) := by
  rw [bosonicZ_eq_sum_boundedPartsEps (Polynomial.X : R[X]) n a r, ← Polynomial.lcoeff_apply,
    map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hcard : Fintype.card {lam : BoundedPartsEps n (n + a) r // lam.1.1.card = M} =
      (Finset.univ.filter fun lam : BoundedPartsEps n (n + a) r ↦ M = lam.1.1.card).card := by
    rw [Fintype.card_subtype]; congr 1; ext lam; simp [eq_comm]
  rw [hcard, Finset.sum_boole]

/-- Combinatorial generating sum for the Andrews–Newman polynomial $B_n(q)$ over the subset of
$\mathscr{P}^{(n)}_{n + 1}$ with even $\mathcal{E}_1(\lambda; n)$ (answering Andrews–Newman
Question II (3)). -/
theorem andrewsNewmanB_eq_sum_boundedParts_even_eps1 {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    andrewsNewmanB q n =
      ∑ lam ∈ (Finset.univ : Finset (BoundedParts n (n + 1))).filter
        (fun lam ↦ Even (frobeniusEps1 lam.1 n)), q ^ lam.1.card := by
  classical
  rw [← sum_even_bosonicZ_eq_andrewsNewmanB q n]
  have hterm (m : ℕ) : bosonicZ q n 1 (2 * m) =
      ∑ lam ∈ (Finset.univ : Finset (BoundedParts n (n + 1))).filter
        (fun lam ↦ frobeniusEps1 lam.1 n = 2 * m), q ^ lam.1.card := by
    rw [bosonicZ_eq_sum_boundedPartsEps q n 1 (2 * m)]
    exact (Finset.sum_subtype
      ((Finset.univ : Finset (BoundedParts n (n + 1))).filter
        fun lam ↦ frobeniusEps1 lam.1 n = 2 * m)
      (p := fun lam : BoundedParts n (n + 1) ↦ frobeniusEps1 lam.1 n = 2 * m)
      (fun _ ↦ by simp) (fun lam ↦ q ^ lam.1.card)).symm
  simp_rw [hterm]
  have hdisj : ((Finset.range (n / 2 + 1) : Set ℕ)).PairwiseDisjoint fun m ↦
      (Finset.univ : Finset (BoundedParts n (n + 1))).filter
        (fun lam ↦ frobeniusEps1 lam.1 n = 2 * m) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun lam h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [← Finset.sum_biUnion hdisj]; congr 1; ext lam
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_, by omega⟩⟩
  have := frobeniusEps1_boundedParts_le lam; omega

/-- Coefficient enumeration identity for $B_n(q)$: the $q^M$-coefficient counts partitions in
$\mathscr{P}^{(n)}_{n + 1}$ of size $M$ with even $\mathcal{E}_1(\lambda; n)$. -/
theorem coeff_andrewsNewmanB_eq_card_boundedParts_even_eps1 {R : Type*} [CommRing R]
    (n M : ℕ) :
    (andrewsNewmanB (Polynomial.X : R[X]) n).coeff M =
      (Fintype.card {lam : BoundedParts n (n + 1) //
        Even (frobeniusEps1 lam.1 n) ∧ lam.1.card = M} : R) := by
  rw [andrewsNewmanB_eq_sum_boundedParts_even_eps1 (Polynomial.X : R[X]) n,
    ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Finset.filter_filter, Fintype.card_subtype]
  congr 2; ext lam; simp [eq_comm]

/-- Nonnegativity of all coefficients of the Andrews–Newman polynomial $B_n(q)$ in any ordered
commutative ring `R`. -/
theorem andrewsNewmanB_coeff_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (n M : ℕ) :
    (0 : R) ≤ (andrewsNewmanB (Polynomial.X : R[X]) n).coeff M := by
  rw [coeff_andrewsNewmanB_eq_card_boundedParts_even_eps1]; exact Nat.cast_nonneg _

end PartitionSlicesAndCorollary

end Papers.arxiv_2412_19503
