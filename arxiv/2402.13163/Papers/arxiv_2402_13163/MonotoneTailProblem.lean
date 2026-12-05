module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.TotJumpId

/-!
# Monotone Block-Tail Benchmark Problems $g_n$ on Baire Space

This module defines the monotone block-tail problems `monotoneTailProblem n` ($g_n$) from Section 4
(Theorem 4.5) of Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch
degrees* (`arXiv:2402.13163v2`), characterizes their valid output streams, and proves the base-case
strong equivalence $g_1 \equiv_{\mathrm{sW}} \chi_{\Pi^0_2 \to \Pi^0_1}$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_13163.freqBelowSet`, `Papers.arxiv_2402_13163.freqMinOrSelf`,
  `Papers.arxiv_2402_13163.eventually_ge_of_freqMinOrSelf_eq_self`.
- `Papers.arxiv_2402_13163.blockWord`, `Papers.arxiv_2402_13163.blockStreamOfList`,
  `Papers.arxiv_2402_13163.blockTailStream`, `Papers.arxiv_2402_13163.IsMonotoneTailAt`,
  `Papers.arxiv_2402_13163.isMonotoneTailAt_iff_exists_blockTailStream`.
- `Papers.arxiv_2402_13163.monotoneTailProblem`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4, Theorem 4.5,
  lines 1360–1380).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section MonotoneTailProblem

/-- Set $A^p_n := \{k < n \mid \exists^\infty j,\, p(j) = k\}$ (`jump.tex:1361`). -/
def freqBelowSet (n : ℕ) (p : ℕ → ℕ) : Set ℕ :=
  {k : ℕ | k < n ∧ ∃ᶠ j in Filter.atTop, p j = k}

/-- Definitional equality for `freqBelowSet`. -/
theorem freqBelowSet_def (n : ℕ) (p : ℕ → ℕ) :
    freqBelowSet n p = {k : ℕ | k < n ∧ ∃ᶠ j in Filter.atTop, p j = k} := by rfl

/-- Membership characterization for `freqBelowSet`. -/
@[simp, grind =] theorem mem_freqBelowSet_iff {n k : ℕ} {p : ℕ → ℕ} :
    k ∈ freqBelowSet n p ↔ k < n ∧ ∃ᶠ j in Filter.atTop, p j = k := Iff.rfl

/-- Target tail value $\min A^p_n$ when $A^p_n \neq \emptyset$, and $n$ otherwise
(`jump.tex:1364-1373`). -/
noncomputable def freqMinOrSelf (n : ℕ) (p : ℕ → ℕ) : ℕ := by
  classical
  exact if h : (freqBelowSet n p).Nonempty then Nat.find h else n

/-- `freqMinOrSelf n p` is always at most `n`. -/
theorem freqMinOrSelf_le (n : ℕ) (p : ℕ → ℕ) : freqMinOrSelf n p ≤ n := by
  classical
  dsimp only [freqMinOrSelf]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

/-- Characterization of `freqMinOrSelf n p = k` when `k < n`. -/
theorem freqMinOrSelf_eq_iff_of_lt {n k : ℕ} (hk : k < n) {p : ℕ → ℕ} :
    freqMinOrSelf n p = k ↔
      (∃ᶠ j in Filter.atTop, p j = k) ∧ ∀ c < k, ¬ ∃ᶠ j in Filter.atTop, p j = c := by
  classical
  dsimp only [freqMinOrSelf]
  refine ⟨fun heq ↦ ?_, fun ⟨hfk, hmin⟩ ↦ ?_⟩
  · split_ifs at heq with hne
    · subst heq
      exact ⟨(Nat.find_spec hne).2, fun c hc hfc ↦
        Nat.find_min hne hc ⟨hc.trans hk, hfc⟩⟩
    · omega
  · have hne : (freqBelowSet n p).Nonempty := ⟨k, hk, hfk⟩
    simp only [hne, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hne ⟨hk, hfk⟩) ?_
    by_contra hlt
    push Not at hlt
    exact hmin (Nat.find hne) hlt (Nat.find_spec hne).2

/-- Characterization of `freqMinOrSelf n p = n` ($A^p_n = \emptyset$). -/
theorem freqMinOrSelf_eq_self_iff {n : ℕ} {p : ℕ → ℕ} :
    freqMinOrSelf n p = n ↔ ∀ c < n, ¬ ∃ᶠ j in Filter.atTop, p j = c := by
  classical
  dsimp only [freqMinOrSelf]
  refine ⟨fun heq c hc hfc ↦ ?_, fun hall ↦ ?_⟩
  · have hne : (freqBelowSet n p).Nonempty := ⟨c, hc, hfc⟩
    simp only [hne, ↓reduceDIte] at heq
    have hlt_n : Nat.find hne < n := (Nat.find_spec hne).1
    omega
  · have hnot : ¬ (freqBelowSet n p).Nonempty := fun ⟨c, hc, hfc⟩ ↦ hall c hc hfc
    simp [hnot]

/-- When $A^p_n = \emptyset$, $p(j) \ge n$ holds eventually (and hence infinitely often). -/
theorem eventually_ge_of_freqMinOrSelf_eq_self {n : ℕ} {p : ℕ → ℕ}
    (h : freqMinOrSelf n p = n) : ∀ᶠ j in Filter.atTop, n ≤ p j := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  | succ m ih =>
    have hall := freqMinOrSelf_eq_self_iff.mp h
    have ihm : ∀ᶠ j in Filter.atTop, m ≤ p j :=
      ih (freqMinOrSelf_eq_self_iff.mpr fun c hc ↦ hall c (Nat.lt_succ_of_lt hc))
    have hne_m : ∀ᶠ j in Filter.atTop, p j ≠ m := by
      simpa [Filter.not_frequently] using hall m (Nat.lt_succ_self m)
    filter_upwards [ihm, hne_m] with j h1 h2
    omega

/-- Finite prefix word $0^{s(0)} 1^{s(1)} \dots (m-1)^{s(m-1)}$ of a block-tail stream. -/
def blockWord : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m + 1, s => blockWord m s ++ List.replicate (s.getD m 0) m

/-- `blockWord` is computable in `(m, s)`. -/
lemma computable_blockWord : Computable₂ blockWord := by
  have hrep : Computable₂ fun (s : List ℕ) (m : ℕ) ↦ List.replicate (s.getD m 0) m :=
    (Computable.list_map
      (computable_list_range.comp (computable_list_getD0.comp Computable.fst Computable.snd))
      (Computable.snd.comp Computable.fst).to₂).of_eq
      (g := fun sm : List ℕ × ℕ ↦ List.replicate (sm.1.getD sm.2 0) sm.2)
      (fun ⟨s, m⟩ ↦ by
        dsimp only
        have h : ∀ k : ℕ, List.map (fun _ ↦ m) (List.range k) = List.replicate k m := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [List.range_succ, List.map_append, ih, List.replicate_succ']; rfl
        exact h _) |>.to₂
  refine (Computable.nat_rec Computable.fst (Computable.const ([] : List ℕ))
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hrep.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂).of_eq
    (g := fun ms : ℕ × List ℕ ↦ blockWord ms.1 ms.2) (fun ⟨m, s⟩ ↦ ?_) |>.to₂
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [blockWord]; rw [← ih]

/-- Stream extending `blockWord m s` with constant tail $m^\mathbb{N}$. -/
def blockStreamOfList (m : ℕ) (s : List ℕ) (i : ℕ) : ℕ :=
  if i < (blockWord m s).length then (blockWord m s).getD i 0 else m

/-- For every `m`, `blockStreamOfList m` is computable in `(s, i)`. -/
lemma computable_blockStreamOfList (m : ℕ) : Computable₂ (blockStreamOfList m) := by
  have hbw : Computable fun si : List ℕ × ℕ ↦ blockWord m si.1 :=
    computable_blockWord.comp (Computable.const m) Computable.fst
  exact (computable_ite_prop
    (computable_nat_lt.comp Computable.snd (Computable.list_length.comp hbw))
    (computable_list_getD0.comp hbw Computable.snd)
    (Computable.const m)).to₂

/-- Exact block-tail stream $0^{\sigma(0)} 1^{\sigma(1)} \dots (m-1)^{\sigma(m-1)} m^\mathbb{N}$
(`jump.tex:1365-1372`). -/
def blockTailStream (m : ℕ) (σ : Fin m → ℕ) : ℕ → ℕ :=
  blockStreamOfList m (List.ofFn σ)

/-- Definitional equality for `blockTailStream`. -/
theorem blockTailStream_def (m : ℕ) (σ : Fin m → ℕ) :
    blockTailStream m σ = blockStreamOfList m (List.ofFn σ) := by rfl

private lemma blockWord_congr {m : ℕ} {s₁ s₂ : List ℕ}
    (h : ∀ c < m, s₁.getD c 0 = s₂.getD c 0) : blockWord m s₁ = blockWord m s₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [blockWord, ih fun c hc ↦ h c (Nat.lt_succ_of_lt hc), h m (Nat.lt_succ_self m)]

/-- Every `blockStreamOfList m s` coincides with a `blockTailStream m σ`. -/
lemma blockStreamOfList_eq_blockTailStream (m : ℕ) (s : List ℕ) :
    blockStreamOfList m s = blockTailStream m (fun c : Fin m ↦ s.getD c.1 0) := by
  have hbw : blockWord m s = blockWord m (List.ofFn fun c : Fin m ↦ s.getD c.1 0) :=
    blockWord_congr fun c hc ↦ by simp [List.getD_eq_getElem?_getD, hc]
  funext i; simp only [blockTailStream, blockStreamOfList, hbw]

private lemma blockWord_lt_and_pairwise (m : ℕ) (s : List ℕ) :
    (∀ x ∈ blockWord m s, x < m) ∧ List.Pairwise (· ≤ ·) (blockWord m s) := by
  induction m with
  | zero => simp [blockWord]
  | succ m ih =>
    obtain ⟨hlt, hpw⟩ := ih
    refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr ⟨hpw, ?_, fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact Nat.lt_succ_of_lt (hlt x h1)
      · rw [List.eq_of_mem_replicate h2]; exact Nat.lt_succ_self m
    · exact List.pairwise_replicate.mpr (.inr le_rfl)
    · rw [List.eq_of_mem_replicate hb]; exact (hlt a ha).le

/-- Predicate characterizing streams that are monotone, bounded by $m$, and eventually equal to
$m$. -/
def IsMonotoneTailAt (m : ℕ) (q : ℕ → ℕ) : Prop :=
  Monotone q ∧ (∀ i : ℕ, q i ≤ m) ∧ ∃ N : ℕ, ∀ i ≥ N, q i = m

/-- Unfolding characterization of `IsMonotoneTailAt`. -/
@[simp, grind =] theorem isMonotoneTailAt_iff {m : ℕ} {q : ℕ → ℕ} :
    IsMonotoneTailAt m q ↔ Monotone q ∧ (∀ i : ℕ, q i ≤ m) ∧ ∃ N : ℕ, ∀ i ≥ N, q i = m :=
  Iff.rfl

/-- Exact characterization of $0^{\sigma(0)} \dots (m-1)^{\sigma(m-1)} m^\mathbb{N}$ as monotone
streams bounded by $m$ and eventually equal to $m$. -/
theorem isMonotoneTailAt_iff_exists_blockTailStream {m : ℕ} {q : ℕ → ℕ} :
    IsMonotoneTailAt m q ↔ ∃ σ : Fin m → ℕ, q = blockTailStream m σ := by
  classical
  refine ⟨fun ⟨hmono, hle, N, hN⟩ ↦ ?_, ?_⟩
  · have hex : ∀ k ≤ m, ∃ i : ℕ, k ≤ q i := fun k hk ↦ ⟨N, hN N le_rfl ▸ hk⟩
    let cut (k : ℕ) : ℕ := if hk : k ≤ m then Nat.find (hex k hk) else N
    have hcut_lt : ∀ {k : ℕ} (hk : k ≤ m) (i : ℕ), i < cut k ↔ q i < k := fun {k} hk i ↦ by
      dsimp only [cut]; simp only [hk, ↓reduceDIte]
      refine ⟨fun hi ↦ lt_of_not_ge (Nat.find_min (hex k hk) hi), fun hqi ↦ ?_⟩
      by_contra hge
      exact absurd ((Nat.find_spec (hex k hk)).trans (hmono (not_lt.mp hge))) (not_le.mpr hqi)
    have hcut_mono : ∀ {c : ℕ} (hc : c < m), cut c ≤ cut (c + 1) := fun {c} hc ↦ by
      by_contra hgt; push Not at hgt
      have h2 : q (cut (c + 1)) < c := (hcut_lt hc.le (cut (c + 1))).mp hgt
      have h3 : ¬ q (cut (c + 1)) < c + 1 :=
        mt (hcut_lt (Nat.succ_le_of_lt hc) (cut (c + 1))).mpr (lt_irrefl _)
      omega
    let σ : Fin m → ℕ := fun c ↦ cut (c.1 + 1) - cut c.1
    let s : List ℕ := List.ofFn σ
    have hs_get : ∀ {c : ℕ} (hc : c < m), s.getD c 0 = cut (c + 1) - cut c := fun {c} hc ↦ by
      simp [s, σ, List.getD_eq_getElem?_getD, hc]
    have hbw : ∀ k (hk : k ≤ m), (blockWord k s).length = cut k ∧
        ∀ i (hi : i < (blockWord k s).length), (blockWord k s)[i] = q i := by
      intro k; induction k with
      | zero =>
        intro hk
        have hc0 : cut 0 = 0 := by
          by_contra hne
          exact Nat.not_lt_zero _ ((hcut_lt hk 0).mp (Nat.pos_of_ne_zero hne))
        simp [blockWord, hc0]
      | succ k ih =>
        intro hk
        obtain ⟨hlen_k, hval_k⟩ := ih (Nat.le_of_succ_le hk)
        have hcm := hcut_mono (Nat.lt_of_succ_le hk)
        have hlen_s : (blockWord (k + 1) s).length = cut (k + 1) := by
          simp only [blockWord, List.length_append, List.length_replicate, hlen_k,
            hs_get (Nat.lt_of_succ_le hk)]
          omega
        refine ⟨hlen_s, fun i hi ↦ ?_⟩
        simp only [blockWord]
        by_cases hik : i < (blockWord k s).length
        · rw [List.getElem_append_left hik]; exact hval_k i hik
        · rw [List.getElem_append_right (not_lt.mp hik), List.getElem_replicate]
          have hge_c : ¬ q i < k := mt (hcut_lt (Nat.le_of_succ_le hk) i).mpr (hlen_k ▸ hik)
          have hlt_c : q i < k + 1 := (hcut_lt hk i).mp (hlen_s ▸ hi)
          omega
    obtain ⟨hlen_m, hval_m⟩ := hbw m le_rfl
    refine ⟨σ, funext fun i ↦ ?_⟩
    dsimp only [blockTailStream, blockStreamOfList]
    split_ifs with hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact (hval_m i hi).symm
    · have hge_m : ¬ q i < m := mt (hcut_lt le_rfl i).mpr (hlen_m ▸ hi)
      have hle_m := hle i
      omega
  · rintro ⟨σ, rfl⟩
    obtain ⟨hlt, hpw⟩ := blockWord_lt_and_pairwise m (List.ofFn σ)
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, (blockWord m (List.ofFn σ)).length, fun i hi ↦ ?_⟩
    · dsimp only [blockTailStream, blockStreamOfList]
      rcases eq_or_lt_of_le hij with rfl | hlt_ij
      · exact le_rfl
      · by_cases hi : i < (blockWord m (List.ofFn σ)).length
        · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some]
          by_cases hj : j < (blockWord m (List.ofFn σ)).length
          · simp only [hj, ↓reduceIte, List.getElem?_eq_getElem hj, Option.getD_some]
            exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt_ij
          · simp only [hj, ↓reduceIte]
            exact (hlt _ (List.getElem_mem hi)).le
        · have hj : ¬ j < (blockWord m (List.ofFn σ)).length := by omega
          simp [hi, hj]
    · dsimp only [blockTailStream, blockStreamOfList]
      by_cases hi : i < (blockWord m (List.ofFn σ)).length
      · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
        exact (hlt _ (List.getElem_mem hi)).le
      · simp [hi]
    · dsimp only [blockTailStream, blockStreamOfList]
      have hni : ¬ i < (blockWord m (List.ofFn σ)).length := not_lt.mpr hi
      simp [hni]

/-- Benchmark problem $g_n$ (`jump.tex:1362-1374`): given $p \in \mathbb{N}^\mathbb{N}$, output a
block-tail stream $0^{\sigma(0)} \dots (m-1)^{\sigma(m-1)} m^\mathbb{N}$ where $m = \min A^p_n$ if
$A^p_n \neq \emptyset$ and $m = n$ otherwise. -/
def monotoneTailProblem (n : ℕ) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | ∃ σ : Fin (freqMinOrSelf n p) → ℕ, q = blockTailStream (freqMinOrSelf n p) σ}⟩

/-- Definitional equality for `monotoneTailProblem`. -/
theorem monotoneTailProblem_def (n : ℕ) : monotoneTailProblem n = ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | ∃ σ : Fin (freqMinOrSelf n p) → ℕ,
      q = blockTailStream (freqMinOrSelf n p) σ}⟩ := by rfl

/-- Input representation of `monotoneTailProblem n`. -/
@[simp, grind =] theorem monotoneTailProblem_ρX (n : ℕ) :
    (monotoneTailProblem n).ρX = Representation.idBaire := ofBaireMulti_ρX _

/-- Output representation of `monotoneTailProblem n`. -/
@[simp, grind =] theorem monotoneTailProblem_ρY (n : ℕ) :
    (monotoneTailProblem n).ρY = Representation.idBaire := ofBaireMulti_ρY _

/-- Baire reflection fixes `monotoneTailProblem n`. -/
@[simp, grind =] theorem toBaire_monotoneTailProblem (n : ℕ) :
    (monotoneTailProblem n).toBaire = monotoneTailProblem n := toBaire_ofBaireMulti _

/-- Membership characterization for `(monotoneTailProblem n).toMultifunction`. -/
@[simp, grind =] theorem mem_monotoneTailProblem_toMultifunction_iff {n : ℕ} {p q : ℕ → ℕ} :
    q ∈ (monotoneTailProblem n).toMultifunction p ↔
      ∃ σ : Fin (freqMinOrSelf n p) → ℕ, q = blockTailStream (freqMinOrSelf n p) σ := by
  simp [monotoneTailProblem]

/-- Monotone-tail characterization of `(monotoneTailProblem n).toMultifunction`. -/
theorem mem_monotoneTailProblem_iff_isMonotoneTailAt {n : ℕ} {p q : ℕ → ℕ} :
    q ∈ (monotoneTailProblem n).toMultifunction p ↔ IsMonotoneTailAt (freqMinOrSelf n p) q :=
  mem_monotoneTailProblem_toMultifunction_iff.trans isMonotoneTailAt_iff_exists_blockTailStream.symm

/-- Every `monotoneTailProblem n` has total domain `Set.univ`. -/
@[simp, grind =] theorem monotoneTailProblem_toMultifunction_dom (n : ℕ) :
    (monotoneTailProblem n).toMultifunction.dom = Set.univ := by
  ext p
  simp only [Multifunction.mem_dom_iff, Set.nonempty_def,
    mem_monotoneTailProblem_toMultifunction_iff, Set.mem_univ, iff_true]
  exact ⟨blockTailStream (freqMinOrSelf n p) fun _ ↦ 0, fun _ ↦ 0, rfl⟩

/-- Input domain of `monotoneTailProblem n` is `Set.univ`. -/
@[grind =] theorem monotoneTailProblem_dom (n : ℕ) :
    (monotoneTailProblem n).dom = Set.univ := monotoneTailProblem_toMultifunction_dom n

/-- Base case $n = 1$ (`jump.tex:1379`, strong form):
$g_1 \equiv_{\mathrm{sW}} \chi_{\Pi^0_2 \to \Pi^0_1}$. -/
theorem strongWeihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01 :
    StrongWeihrauchEquiv (monotoneTailProblem 1) chiPi02Pi01 := by
  refine ⟨?_, strong_baire_of_total chiPi02Pi01_ρX chiPi02Pi01_ρY
      (monotoneTailProblem_ρX 1) (monotoneTailProblem_ρY 1)
      IsType2Computable.id IsType2Computable.id fun p _ ↦ ?_⟩
  · let gOut (w : List ℕ) (i : ℕ) : ℕ :=
      if (List.range (i + 1)).any (fun j ↦ decide (w.getD j 0 ≠ 0)) then 1 else 0
    have hgOut : Computable₂ gOut := by
      have hany : Computable fun wi : List ℕ × ℕ ↦
          (List.range (wi.2 + 1)).any (fun j ↦ decide (wi.1.getD j 0 ≠ 0)) :=
        computable_list_any (computable_list_range.comp (Computable.succ.comp Computable.snd))
          (computable_not.comp ((computable_eq (α := ℕ)).comp
            (computable_list_getD0.comp (Computable.fst.comp Computable.fst) Computable.snd)
            (Computable.const 0))).to₂ |>.of_eq fun _ ↦ by rfl
      exact (computable_ite_bool hany (Computable.const 1) (Computable.const 0)).to₂
    let K (q : ℕ → ℕ) (i : ℕ) : ℕ := gOut (prefixWord q (i + 1)) i
    refine strong_baire_of_total (monotoneTailProblem_ρX 1) (monotoneTailProblem_ρY 1)
      chiPi02Pi01_ρX chiPi02Pi01_ρY IsType2Computable.id
      (isType2Computable_bounded (F := K) (Computable.succ.comp Computable.id) hgOut
        fun _ _ ↦ rfl)
      fun p _ ↦ ⟨by rw [Problem.dom_eq, chiPi02Pi01_toMultifunction_dom]; trivial, fun q hq ↦ ?_⟩
    rw [mem_chiPi02Pi01_toMultifunction_iff] at hq
    rw [mem_monotoneTailProblem_iff_isMonotoneTailAt]
    have hK_eq : ∀ q' i, K q' i = if ∃ j ≤ i, q' j ≠ 0 then 1 else 0 := fun q' i ↦ by
      dsimp only [K, gOut]
      have hany_iff : ((List.range (i + 1)).any
          (fun j ↦ decide ((prefixWord q' (i + 1)).getD j 0 ≠ 0))) = true ↔ ∃ j ≤ i, q' j ≠ 0 := by
        simp only [List.any_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
          rw [getD_prefixWord q' (Nat.lt_succ_of_le hj) 0]
      by_cases h2 : ∃ j ≤ i, q' j ≠ 0
      · rw [hany_iff.mpr h2]; simp only [h2, ↓reduceIte]
      · have h1 : ((List.range (i + 1)).any
            (fun j ↦ decide ((prefixWord q' (i + 1)).getD j 0 ≠ 0))) = false :=
          Bool.eq_false_iff.mpr (mt hany_iff.mp h2)
        rw [h1]; simp only [Bool.false_eq_true, h2, ↓reduceIte]
    classical
    by_cases hf : ∃ᶠ j in Filter.atTop, p j = 0
    · have hfm : freqMinOrSelf 1 p = 0 :=
        (freqMinOrSelf_eq_iff_of_lt Nat.zero_lt_one).mpr ⟨hf, fun c hc ↦ by omega⟩
      have hq0 : ∀ j, q j = 0 := hq.mp hf
      have hK0 : ∀ i, K q i = 0 := fun i ↦ by rw [hK_eq]; simp [hq0]
      rw [hfm]
      exact ⟨fun a b _ ↦ by rw [hK0 a, hK0 b], fun i ↦ by rw [hK0 i], 0, fun i _ ↦ hK0 i⟩
    · have hfm : freqMinOrSelf 1 p = 1 :=
        freqMinOrSelf_eq_self_iff.mpr fun c hc ↦ by
          have hc0 : c = 0 := by omega
          subst hc0; exact hf
      have hnot_q0 : ¬ ∀ j, q j = 0 := mt hq.mpr hf
      push Not at hnot_q0
      obtain ⟨j₀, hj₀⟩ := hnot_q0
      rw [hfm]
      refine ⟨fun a b hab ↦ ?_, fun i ↦ by rw [hK_eq]; split_ifs <;> omega,
        j₀, fun i hi ↦ by
          rw [hK_eq]
          have hex_i : ∃ j ≤ i, q j ≠ 0 := ⟨j₀, hi, hj₀⟩
          simp only [hex_i, ↓reduceIte]⟩
      rw [hK_eq, hK_eq]
      by_cases ha : ∃ j ≤ a, q j ≠ 0
      · obtain ⟨j, hja, hjne⟩ := ha
        have hb : ∃ j ≤ b, q j ≠ 0 := ⟨j, hja.trans hab, hjne⟩
        have ha' : ∃ j ≤ a, q j ≠ 0 := ⟨j, hja, hjne⟩
        simp only [ha', hb, ↓reduceIte, le_rfl]
      · simp only [ha, ↓reduceIte, Nat.zero_le]
  · refine ⟨by rw [monotoneTailProblem_dom]; trivial, fun q hq ↦ ?_⟩
    rw [mem_monotoneTailProblem_iff_isMonotoneTailAt] at hq
    rw [mem_chiPi02Pi01_toMultifunction_iff]
    classical
    by_cases hf : ∃ᶠ j in Filter.atTop, p j = 0
    · have hfm : freqMinOrSelf 1 p = 0 :=
        (freqMinOrSelf_eq_iff_of_lt Nat.zero_lt_one).mpr ⟨hf, fun c hc ↦ by omega⟩
      rw [hfm] at hq
      exact iff_of_true hf fun i ↦ Nat.eq_zero_of_le_zero (hq.2.1 i)
    · have hfm : freqMinOrSelf 1 p = 1 :=
        freqMinOrSelf_eq_self_iff.mpr fun c hc ↦ by
          have hc0 : c = 0 := by omega
          subst hc0; exact hf
      rw [hfm] at hq
      obtain ⟨N, hN⟩ := hq.2.2
      exact iff_of_false hf fun hall ↦ by have := hall N; rw [hN N le_rfl] at this; omega

/-- Base case $n = 1$ (`jump.tex:1379`):
$g_1 \equiv_{\mathrm{W}} \chi_{\Pi^0_2 \to \Pi^0_1}$. -/
theorem weihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01 :
    WeihrauchEquiv (monotoneTailProblem 1) chiPi02Pi01 :=
  strongWeihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01.weihrauchEquiv

end MonotoneTailProblem

end Papers.arxiv_2402_13163
