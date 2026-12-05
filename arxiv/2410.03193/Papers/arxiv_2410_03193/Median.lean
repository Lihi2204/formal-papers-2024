module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Defs
public import PaperLib.Combinatorics.SimpleGraph.MedianEmbedding

import Mathlib.Tactic

/-!
# Hypercube Embeddings, Jacobsthal Non-Induced Example, and Median Property of Horadam Cubes

This module formalizes Section 5 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`),
under standard Lean axioms:

* the block encoding `sigmaBlock` and induced hypercube embedding
  `sigmaEmbedding : horadamCube a b n ↪g hypercubeGraph ((a + b - 1) * n)` for `1 ≤ a`, `1 ≤ b`
  (`exists_embedding_horadamCube_hypercubeGraph`);
* concrete block images for $a = 3, b = 2$ and $a = 1, b = 2$, the vertex-count inequality
  `card_jacobsthal_lt_two_pow` ($s^{1,2}_n < 2^n$ for $n \ge 1$), and the injective
  non-induced homomorphism `jacobsthalTauHom : horadamCube 1 2 n →g hypercubeGraph n` together
  with both $n = 4$ non-edge counterexamples `0001 ~? 0020` and `0200 ~? 0010`;
* connectedness `connected_horadamCube` for `1 ≤ a`, median-closedness
  `isMedianClosed_range_sigmaEmbedding`, the median-graph theorem
  `isMedianGraph_horadamCube` via Mulder's characterization
  `SimpleGraph.IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed`, and the explicit
  $a = 3, b = 2, n = 3$ median check `median v042 v204 v110 = v112`.

## Main declarations

* `Papers.arxiv_2410_03193.sigmaBlock`, `Papers.arxiv_2410_03193.sigmaFun`,
  `Papers.arxiv_2410_03193.sigmaEmbedding`,
  `Papers.arxiv_2410_03193.exists_embedding_horadamCube_hypercubeGraph`
* `Papers.arxiv_2410_03193.card_jacobsthal_lt_two_pow`,
  `Papers.arxiv_2410_03193.jacobsthalTauFun`, `Papers.arxiv_2410_03193.jacobsthalTauHom`,
  `Papers.arxiv_2410_03193.jacobsthalTauHom_injective`,
  `Papers.arxiv_2410_03193.jacobsthalTauHom_four_not_embedding`
* `Papers.arxiv_2410_03193.connected_horadamCube`,
  `Papers.arxiv_2410_03193.isMedianClosed_range_sigmaEmbedding`,
  `Papers.arxiv_2410_03193.isMedianGraph_horadamCube`

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2410.03193v1`),
including Theorem `\label{tm: Horadam_embedding}`, both Remarks, Figure
`\label{fig:embedd of Jac into hypercube}`, Mulder's theorem, Theorem 8, and the median example
at line 767.

## Formalization notes

In `main.tex` line 667 (Remark 1), $\sigma(04)$ for $a = 3, b = 2$ is printed as `1110001` (7 bits,
missing a zero in the second chunk), whereas line 767 gives the true 8-bit image `11100001`.
-/

public section

namespace Papers.arxiv_2410_03193

open LinearRecurrence SimpleGraph

/-! ### 1. Hypercube embedding $\sigma : \Pi^{a,b}_n \hookrightarrow Q_{(a+b-1)n}$ -/

private def IsPairHead (a n : ℕ) (w : Fin n → ℕ) (i : Fin n) : Prop :=
  ∃ hi : i.val + 1 < n, w i = 0 ∧ a ≤ w ⟨i.val + 1, hi⟩

private instance instDecidableIsPairHead (a n : ℕ) (w : Fin n → ℕ) (i : Fin n) :
    Decidable (IsPairHead a n w i) :=
  if hi : i.val + 1 < n then
    if h : w i = 0 ∧ a ≤ w ⟨i.val + 1, hi⟩ then
      isTrue ⟨hi, h.1, h.2⟩
    else
      isFalse fun ⟨_, h0, ha⟩ ↦ h ⟨h0, ha⟩
  else
    isFalse fun ⟨hi', _, _⟩ ↦ hi hi'

/-- Binary block encoding for coordinate `i : Fin n` and offset `j : Fin (a + b - 1)` of a
Horadam vertex `v : HoradamVertex a b n`: letters `k < a` not heading a pair `0 l` map to
`0^{k+1} 1^{a-1-k} 0^{b-1}`, a `0` heading `0 l` maps to `1^a 0^{b-1}`, and `l ≥ a` maps to
`0^a 1^{l-a} 0^{a+b-1-l}`. -/
def sigmaBlock (a b n : ℕ) (v : HoradamVertex a b n) (i : Fin n)
    (j : Fin (a + b - 1)) : Bool :=
  if a ≤ v.1 i then
    decide (a ≤ j.val ∧ j.val < v.1 i)
  else if hi : i.val + 1 < n then
    if v.1 i = 0 ∧ a ≤ v.1 ⟨i.val + 1, hi⟩ then
      decide (j.val < a)
    else
      decide (v.1 i < j.val ∧ j.val < a)
  else
    decide (v.1 i < j.val ∧ j.val < a)

/-- Definitional unfolding of `sigmaBlock`. -/
theorem sigmaBlock_def (a b n : ℕ) (v : HoradamVertex a b n) (i : Fin n)
    (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j =
      if a ≤ v.1 i then
        decide (a ≤ j.val ∧ j.val < v.1 i)
      else if hi : i.val + 1 < n then
        if v.1 i = 0 ∧ a ≤ v.1 ⟨i.val + 1, hi⟩ then
          decide (j.val < a)
        else
          decide (v.1 i < j.val ∧ j.val < a)
      else
        decide (v.1 i < j.val ∧ j.val < a) := by
  rfl

/-- Evaluation of `sigmaBlock` on a second-half pair letter `a ≤ v.1 i`. -/
theorem sigmaBlock_of_ge {a b n : ℕ} {v : HoradamVertex a b n} {i : Fin n}
    (hle : a ≤ v.1 i) (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j = decide (a ≤ j.val ∧ j.val < v.1 i) := by
  rw [sigmaBlock_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]

/-- Evaluation of `sigmaBlock` on the leading `0` of a two-letter primitive block `0 l`. -/
theorem sigmaBlock_of_pairHead {a b n : ℕ} (ha : 1 ≤ a) {v : HoradamVertex a b n} {i : Fin n}
    (hi : i.val + 1 < n) (h0 : v.1 i = 0) (hle : a ≤ v.1 ⟨i.val + 1, hi⟩)
    (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j = decide (j.val < a) := by
  dsimp only [sigmaBlock]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
  simp [hi, h0, hle]

/-- Evaluation of `sigmaBlock` on a standalone letter `v.1 i < a` not heading a pair `0 l`. -/
theorem sigmaBlock_of_single {a b n : ℕ} {v : HoradamVertex a b n} {i : Fin n}
    (hlt : v.1 i < a) (hnot : ∀ hi : i.val + 1 < n, ¬ (v.1 i = 0 ∧ a ≤ v.1 ⟨i.val + 1, hi⟩))
    (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j = decide (v.1 i < j.val ∧ j.val < a) := by
  dsimp only [sigmaBlock]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
  by_cases hi : i.val + 1 < n
  · simp [hi, hnot hi]
  · simp [hi]

private lemma sigmaBlock_eq_of_isPairHead {a b n : ℕ} (ha : 1 ≤ a) {v : HoradamVertex a b n}
    {i : Fin n} (hp : IsPairHead a n v.1 i) (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j = decide (j.val < a) := by
  rcases hp with ⟨hi, h0, hle⟩
  exact sigmaBlock_of_pairHead ha hi h0 hle j

private lemma sigmaBlock_eq_of_not_isPairHead {a b n : ℕ} {v : HoradamVertex a b n} {i : Fin n}
    (hlt : v.1 i < a) (hnp : ¬ IsPairHead a n v.1 i) (j : Fin (a + b - 1)) :
    sigmaBlock a b n v i j = decide (v.1 i < j.val ∧ j.val < a) :=
  sigmaBlock_of_single hlt (fun hi h ↦ hnp ⟨hi, h.1, h.2⟩) j

private lemma sigmaBlock_zero_eq_true_iff {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (v : HoradamVertex a b n) (i : Fin n) :
    sigmaBlock a b n v i ⟨0, by omega⟩ = true ↔ IsPairHead a n v.1 i := by
  by_cases hle : a ≤ v.1 i
  · rw [sigmaBlock_of_ge hle]
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨h, _⟩; omega
    · rintro ⟨_, h0, _⟩; omega
  · push Not at hle
    by_cases hp : IsPairHead a n v.1 i
    · rw [sigmaBlock_eq_of_isPairHead ha hp]
      simpa using ⟨fun _ ↦ hp, fun _ ↦ ha⟩
    · rw [sigmaBlock_eq_of_not_isPairHead hle hp]
      simp [hp]

private lemma ge_iff_of_prev_sigmaBlock_zero_eq {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u v : HoradamVertex a b n} (i : Fin n)
    (hprev : ∀ k : Fin n, i.val = k.val + 1 →
      sigmaBlock a b n u k ⟨0, by omega⟩ = sigmaBlock a b n v k ⟨0, by omega⟩) :
    a ≤ u.1 i ↔ a ≤ v.1 i := by
  have hmem : ∀ w : HoradamVertex a b n,
      a ≤ w.1 i ↔ ∃ k : Fin n, i.val = k.val + 1 ∧ IsPairHead a n w.1 k := by
    intro w
    constructor
    · intro hle
      obtain ⟨k, hk, hw0⟩ := ((isHoradamList_ofFn_iff ha w.1).mp w.2).2 i hle
      have hi : k.val + 1 < n := by omega
      have hidx : (⟨k.val + 1, hi⟩ : Fin n) = i := Fin.ext hk.symm
      exact ⟨k, hk, hi, hw0, hidx ▸ hle⟩
    · rintro ⟨k, hk, hi, _, hle⟩
      have hidx : (⟨k.val + 1, hi⟩ : Fin n) = i := Fin.ext hk.symm
      exact hidx ▸ hle
  rw [hmem u, hmem v]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  rw [← sigmaBlock_zero_eq_true_iff ha hb u k, ← sigmaBlock_zero_eq_true_iff ha hb v k,
    hprev k hk]

private lemma eq_of_sigmaBlock_eq {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u v : HoradamVertex a b n} (i : Fin n)
    (hchunk : ∀ j : Fin (a + b - 1), sigmaBlock a b n u i j = sigmaBlock a b n v i j)
    (hge : a ≤ u.1 i ↔ a ≤ v.1 i) :
    u.1 i = v.1 i := by
  have hp_iff : IsPairHead a n u.1 i ↔ IsPairHead a n v.1 i := by
    rw [← sigmaBlock_zero_eq_true_iff ha hb u i, ← sigmaBlock_zero_eq_true_iff ha hb v i,
      hchunk ⟨0, by omega⟩]
  by_cases hpu : IsPairHead a n u.1 i
  · have hpv : IsPairHead a n v.1 i := hp_iff.mp hpu
    rcases hpu with ⟨_, hu0, _⟩
    rcases hpv with ⟨_, hv0, _⟩
    exact hu0.trans hv0.symm
  · have hpv : ¬ IsPairHead a n v.1 i := fun h ↦ hpu (hp_iff.mpr h)
    by_cases hau : a ≤ u.1 i
    · have hav : a ≤ v.1 i := hge.mp hau
      have hu_lt : u.1 i < a + b := horadamVertex_lt u i
      have hv_lt : v.1 i < a + b := horadamVertex_lt v i
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hj : sigmaBlock a b n u i ⟨u.1 i, by omega⟩ =
            sigmaBlock a b n v i ⟨u.1 i, by omega⟩ := hchunk _
        rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav] at hj
        simp only [decide_eq_decide] at hj
        have hr : a ≤ u.1 i ∧ u.1 i < v.1 i := ⟨hau, hlt⟩
        have hl := hj.mpr hr
        omega
      · have hj : sigmaBlock a b n u i ⟨v.1 i, by omega⟩ =
            sigmaBlock a b n v i ⟨v.1 i, by omega⟩ := hchunk _
        rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav] at hj
        simp only [decide_eq_decide] at hj
        have hl : a ≤ v.1 i ∧ v.1 i < u.1 i := ⟨hav, hlt⟩
        have hr := hj.mp hl
        omega
    · have hu_lt : u.1 i < a := by omega
      have hv_lt : v.1 i < a := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hj : sigmaBlock a b n u i ⟨v.1 i, by omega⟩ =
            sigmaBlock a b n v i ⟨v.1 i, by omega⟩ := hchunk _
        rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
          sigmaBlock_eq_of_not_isPairHead hv_lt hpv] at hj
        simp only [decide_eq_decide] at hj
        have hl : u.1 i < v.1 i ∧ v.1 i < a := ⟨hlt, hv_lt⟩
        have hr := hj.mp hl
        omega
      · have hj : sigmaBlock a b n u i ⟨u.1 i, by omega⟩ =
            sigmaBlock a b n v i ⟨u.1 i, by omega⟩ := hchunk _
        rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
          sigmaBlock_eq_of_not_isPairHead hv_lt hpv] at hj
        simp only [decide_eq_decide] at hj
        have hr : v.1 i < u.1 i ∧ u.1 i < a := ⟨hlt, hu_lt⟩
        have hl := hj.mpr hr
        omega

/-- Row-major product indexing equivalence `Fin n × Fin (a + b - 1) ≃ Fin ((a + b - 1) * n)`
matching concatenation of `n` binary blocks of length `a + b - 1`. -/
def sigmaIndexEquiv (a b n : ℕ) : Fin n × Fin (a + b - 1) ≃ Fin ((a + b - 1) * n) :=
  finProdFinEquiv.trans
    { toFun := Fin.cast (Nat.mul_comm n (a + b - 1))
      invFun := Fin.cast (Nat.mul_comm (a + b - 1) n)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Definitional unfolding of `sigmaIndexEquiv`. -/
theorem sigmaIndexEquiv_def (a b n : ℕ) (p : Fin n × Fin (a + b - 1)) :
    (sigmaIndexEquiv a b n p : ℕ) = p.2.val + (a + b - 1) * p.1.val := by
  rfl

/-- Hypercube image map $\sigma : \mathcal{S}^{a,b}_n \to \{0,1\}^{(a+b-1)n}$ obtained by
concatenating the primitive block encodings `sigmaBlock`. -/
def sigmaFun (a b n : ℕ) (v : HoradamVertex a b n) : Fin ((a + b - 1) * n) → Bool :=
  fun k ↦
    let p := (sigmaIndexEquiv a b n).symm k
    sigmaBlock a b n v p.1 p.2

/-- Definitional unfolding of `sigmaFun`. -/
theorem sigmaFun_def (a b n : ℕ) (v : HoradamVertex a b n) :
    sigmaFun a b n v = fun k ↦
      let p := (sigmaIndexEquiv a b n).symm k
      sigmaBlock a b n v p.1 p.2 := by
  rfl

/-- Evaluation of `sigmaFun` at a row-major block index `sigmaIndexEquiv a b n p`. -/
@[simp, grind =]
theorem sigmaFun_apply_sigmaIndexEquiv (a b n : ℕ) (v : HoradamVertex a b n)
    (p : Fin n × Fin (a + b - 1)) :
    sigmaFun a b n v (sigmaIndexEquiv a b n p) = sigmaBlock a b n v p.1 p.2 := by
  simp only [sigmaFun, Equiv.symm_apply_apply]

/-- Injectivity of `sigmaFun a b n` for `1 ≤ a` and `1 ≤ b`. -/
theorem sigmaFun_injective (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Injective (sigmaFun a b n) := by
  intro u v huv
  have hblock : ∀ i j, sigmaBlock a b n u i j = sigmaBlock a b n v i j := fun i j ↦ by
    have hk := congrFun huv (sigmaIndexEquiv a b n (i, j))
    simpa only [sigmaFun_apply_sigmaIndexEquiv] using hk
  apply Subtype.ext
  ext i
  exact eq_of_sigmaBlock_eq ha hb i (hblock i)
    (ge_iff_of_prev_sigmaBlock_zero_eq ha hb i fun k _ ↦ hblock k ⟨0, by omega⟩)

private lemma sigmaFun_adj_step {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u v : HoradamVertex a b n} {i₀ : Fin n} (hstep : u.1 i₀ + 1 = v.1 i₀)
    (hother : ∀ i : Fin n, i ≠ i₀ → u.1 i = v.1 i) :
    (hypercubeGraph ((a + b - 1) * n)).Adj (sigmaFun a b n u) (sigmaFun a b n v) := by
  have hadj_block : ∃ (i₁ : Fin n) (j₁ : Fin (a + b - 1)),
      sigmaBlock a b n u i₁ j₁ ≠ sigmaBlock a b n v i₁ j₁ ∧
      ∀ (i : Fin n) (j : Fin (a + b - 1)), (i, j) ≠ (i₁, j₁) →
        sigmaBlock a b n u i j = sigmaBlock a b n v i j := by
    have hpair_eq : ∀ i : Fin n, i ≠ i₀ → i.val + 1 ≠ i₀.val →
        (IsPairHead a n u.1 i ↔ IsPairHead a n v.1 i) := by
      intro i hi1 hi2
      constructor <;> rintro ⟨hi', h0, hle⟩
      · refine ⟨hi', ?_, ?_⟩
        · rw [← hother i hi1]; exact h0
        · rw [← hother ⟨i.val + 1, hi'⟩ (Fin.ne_of_val_ne (by dsimp only; exact hi2))]
          exact hle
      · refine ⟨hi', ?_, ?_⟩
        · rw [hother i hi1]; exact h0
        · rw [hother ⟨i.val + 1, hi'⟩ (Fin.ne_of_val_ne (by dsimp only; exact hi2))]
          exact hle
    have hchunk_other : ∀ i : Fin n, i ≠ i₀ → i.val + 1 ≠ i₀.val →
        ∀ j, sigmaBlock a b n u i j = sigmaBlock a b n v i j := by
      intro i hi1 hi2 j
      have hui : u.1 i = v.1 i := hother i hi1
      by_cases hge : a ≤ u.1 i
      · have hge' : a ≤ v.1 i := hui ▸ hge
        rw [sigmaBlock_of_ge hge, sigmaBlock_of_ge hge', hui]
      · have hlt : u.1 i < a := by omega
        have hlt' : v.1 i < a := hui ▸ hlt
        by_cases hpu : IsPairHead a n u.1 i
        · have hpv : IsPairHead a n v.1 i := (hpair_eq i hi1 hi2).mp hpu
          rw [sigmaBlock_eq_of_isPairHead ha hpu, sigmaBlock_eq_of_isPairHead ha hpv]
        · have hpv : ¬ IsPairHead a n v.1 i := fun h ↦ hpu ((hpair_eq i hi1 hi2).mpr h)
          rw [sigmaBlock_eq_of_not_isPairHead hlt hpu, sigmaBlock_eq_of_not_isPairHead hlt' hpv,
            hui]
    by_cases h1 : u.1 i₀ + 1 < a
    · have hu_lt : u.1 i₀ < a := by omega
      have hv_lt : v.1 i₀ < a := by omega
      have hnpu : ¬ IsPairHead a n u.1 i₀ := by
        rintro ⟨hi', _, hle⟩
        have hv_next : a ≤ v.1 ⟨i₀.val + 1, hi'⟩ := by
          rw [← hother ⟨i₀.val + 1, hi'⟩ (Fin.ne_of_val_ne (by simp))]
          exact hle
        obtain ⟨k, hk, hvk⟩ := ((isHoradamList_ofFn_iff ha v.1).mp v.2).2 ⟨i₀.val + 1, hi'⟩ hv_next
        have hki : k = i₀ := Fin.ext (by simp at hk; omega)
        subst hki
        omega
      have hnpv : ¬ IsPairHead a n v.1 i₀ := by
        rintro ⟨_, hv0, _⟩
        omega
      have hprev_eq : ∀ i : Fin n, i.val + 1 = i₀.val →
          ∀ j, sigmaBlock a b n u i j = sigmaBlock a b n v i j := by
        intro i hi_eq j
        have hi_ne : i ≠ i₀ := Fin.ne_of_val_ne (by omega)
        have hui : u.1 i = v.1 i := hother i hi_ne
        have hnp_u : ¬ IsPairHead a n u.1 i := by
          rintro ⟨hi', _, hle⟩
          have hidx : (⟨i.val + 1, hi'⟩ : Fin n) = i₀ := Fin.ext hi_eq
          rw [hidx] at hle
          omega
        have hnp_v : ¬ IsPairHead a n v.1 i := by
          rintro ⟨hi', _, hle⟩
          have hidx : (⟨i.val + 1, hi'⟩ : Fin n) = i₀ := Fin.ext hi_eq
          rw [hidx] at hle
          omega
        by_cases hge : a ≤ u.1 i
        · have hge' : a ≤ v.1 i := hui ▸ hge
          rw [sigmaBlock_of_ge hge, sigmaBlock_of_ge hge', hui]
        · rw [sigmaBlock_eq_of_not_isPairHead (by omega) hnp_u,
            sigmaBlock_eq_of_not_isPairHead (by omega) hnp_v, hui]
      let j₁ : Fin (a + b - 1) := ⟨v.1 i₀, by omega⟩
      refine ⟨i₀, j₁, ?_, fun i j hij ↦ ?_⟩
      · rw [sigmaBlock_eq_of_not_isPairHead hu_lt hnpu,
          sigmaBlock_eq_of_not_isPairHead hv_lt hnpv]
        simp only [j₁, ne_eq, decide_eq_decide]
        omega
      · by_cases hi : i = i₀
        · subst i
          have hj_ne : j.val ≠ v.1 i₀ := fun h ↦ hij (Prod.ext rfl (Fin.ext h))
          rw [sigmaBlock_eq_of_not_isPairHead hu_lt hnpu,
            sigmaBlock_eq_of_not_isPairHead hv_lt hnpv]
          simp only [decide_eq_decide]
          omega
        · by_cases hi2 : i.val + 1 = i₀.val
          · exact hprev_eq i hi2 j
          · exact hchunk_other i hi hi2 j
    · by_cases h2 : u.1 i₀ + 1 = a
      · have hv_a : v.1 i₀ = a := by omega
        have hu_lt : u.1 i₀ < a := by omega
        obtain ⟨k, hk, hvk0⟩ := ((isHoradamList_ofFn_iff ha v.1).mp v.2).2 i₀ (by omega)
        have hk_ne : k ≠ i₀ := Fin.ne_of_val_ne (by omega)
        have huk0 : u.1 k = 0 := (hother k hk_ne).trans hvk0
        have hi₀_bound : k.val + 1 < n := by omega
        have hk_idx : (⟨k.val + 1, hi₀_bound⟩ : Fin n) = i₀ := Fin.ext hk.symm
        have hpk_v : IsPairHead a n v.1 k := ⟨hi₀_bound, hvk0, by rw [hk_idx]; omega⟩
        have hnpk_u : ¬ IsPairHead a n u.1 k := by
          rintro ⟨hi', _, hle⟩
          have hidx : (⟨k.val + 1, hi'⟩ : Fin n) = i₀ := Fin.ext hk.symm
          rw [hidx] at hle
          omega
        have hnpu : ¬ IsPairHead a n u.1 i₀ := by
          rintro ⟨hi', _, hle⟩
          have hv_next : a ≤ v.1 ⟨i₀.val + 1, hi'⟩ := by
            rw [← hother ⟨i₀.val + 1, hi'⟩ (Fin.ne_of_val_ne (by simp))]
            exact hle
          obtain ⟨m, hm, hvm0⟩ :=
            ((isHoradamList_ofFn_iff ha v.1).mp v.2).2 ⟨i₀.val + 1, hi'⟩ hv_next
          have hmi : m = i₀ := Fin.ext (by simp at hm; omega)
          subst hmi
          omega
        have hi₀_eq : ∀ j, sigmaBlock a b n u i₀ j = sigmaBlock a b n v i₀ j := fun j ↦ by
          rw [sigmaBlock_eq_of_not_isPairHead hu_lt hnpu, sigmaBlock_of_ge (by omega)]
          simp only [decide_eq_decide]
          omega
        refine ⟨k, ⟨0, by omega⟩, ?_, fun i j hij ↦ ?_⟩
        · rw [sigmaBlock_eq_of_not_isPairHead (by omega) hnpk_u,
            sigmaBlock_eq_of_isPairHead ha hpk_v, huk0]
          simp only [ne_eq, decide_eq_decide]
          omega
        · by_cases hi : i = k
          · subst i
            have hj_ne : j.val ≠ 0 := fun h ↦ hij (Prod.ext rfl (Fin.ext h))
            rw [sigmaBlock_eq_of_not_isPairHead (by omega) hnpk_u,
              sigmaBlock_eq_of_isPairHead ha hpk_v, huk0]
            simp only [decide_eq_decide]
            omega
          · by_cases hi0 : i = i₀
            · subst i; exact hi₀_eq j
            · have hi2 : i.val + 1 ≠ i₀.val := fun h ↦ hi (Fin.ext (by omega))
              exact hchunk_other i hi0 hi2 j
      · have hau : a ≤ u.1 i₀ := by omega
        have hav : a ≤ v.1 i₀ := by omega
        have hv_lt : v.1 i₀ < a + b := horadamVertex_lt v i₀
        have hprev_eq : ∀ i : Fin n, i.val + 1 = i₀.val →
            ∀ j, sigmaBlock a b n u i j = sigmaBlock a b n v i j := by
          intro i hi_eq j
          have hi_ne : i ≠ i₀ := Fin.ne_of_val_ne (by omega)
          have hui : u.1 i = v.1 i := hother i hi_ne
          have hp_iff : IsPairHead a n u.1 i ↔ IsPairHead a n v.1 i := by
            have hi' : i.val + 1 < n := by omega
            have hidx : (⟨i.val + 1, hi'⟩ : Fin n) = i₀ := Fin.ext hi_eq
            constructor <;> rintro ⟨hi'', h0, _⟩
            · have hidx'' : (⟨i.val + 1, hi''⟩ : Fin n) = i₀ := Fin.ext hi_eq
              exact ⟨hi'', hui ▸ h0, hidx'' ▸ hav⟩
            · have hidx'' : (⟨i.val + 1, hi''⟩ : Fin n) = i₀ := Fin.ext hi_eq
              exact ⟨hi'', hui.symm ▸ h0, hidx'' ▸ hau⟩
          by_cases hge : a ≤ u.1 i
          · rw [sigmaBlock_of_ge hge, sigmaBlock_of_ge (hui ▸ hge), hui]
          · by_cases hpu : IsPairHead a n u.1 i
            · rw [sigmaBlock_eq_of_isPairHead ha hpu,
                sigmaBlock_eq_of_isPairHead ha (hp_iff.mp hpu)]
            · rw [sigmaBlock_eq_of_not_isPairHead (by omega) hpu,
                sigmaBlock_eq_of_not_isPairHead (by omega) (fun h ↦ hpu (hp_iff.mpr h)), hui]
        let j₁ : Fin (a + b - 1) := ⟨u.1 i₀, by omega⟩
        refine ⟨i₀, j₁, ?_, fun i j hij ↦ ?_⟩
        · rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
          simp only [j₁, ne_eq, decide_eq_decide]
          omega
        · by_cases hi : i = i₀
          · subst i
            have hj_ne : j.val ≠ u.1 i₀ := fun h ↦ hij (Prod.ext rfl (Fin.ext h))
            rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
            simp only [decide_eq_decide]
            omega
          · by_cases hi2 : i.val + 1 = i₀.val
            · exact hprev_eq i hi2 j
            · exact hchunk_other i hi hi2 j
  rcases hadj_block with ⟨i₁, j₁, hne, heq⟩
  refine ⟨sigmaIndexEquiv a b n (i₁, j₁), ?_, fun k hk ↦ ?_⟩
  · simpa only [sigmaFun_apply_sigmaIndexEquiv] using hne
  · let p := (sigmaIndexEquiv a b n).symm k
    have hk_eq : k = sigmaIndexEquiv a b n p := ((sigmaIndexEquiv a b n).apply_symm_apply k).symm
    have hp_ne : p ≠ (i₁, j₁) := fun h ↦ hk (by rw [hk_eq, h])
    rw [hk_eq, sigmaFun_apply_sigmaIndexEquiv, sigmaFun_apply_sigmaIndexEquiv]
    exact heq p.1 p.2 hp_ne

private lemma sigmaFun_adj_zero_flip {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u v : HoradamVertex a b n} {i₀ : Fin n}
    (hu0 : sigmaBlock a b n u i₀ ⟨0, by omega⟩ = false)
    (hv0 : sigmaBlock a b n v i₀ ⟨0, by omega⟩ = true)
    (hother : ∀ (i : Fin n) (j : Fin (a + b - 1)), (i, j) ≠ (i₀, ⟨0, by omega⟩) →
      sigmaBlock a b n u i j = sigmaBlock a b n v i j) :
    (horadamCube a b n).Adj u v := by
  have hpv : IsPairHead a n v.1 i₀ := (sigmaBlock_zero_eq_true_iff ha hb v i₀).mp hv0
  have hnpu : ¬ IsPairHead a n u.1 i₀ := by
    rw [← sigmaBlock_zero_eq_true_iff ha hb u i₀, hu0]
    decide
  rcases hpv with ⟨hi₁_lt, hvi₀, hvi₁_ge⟩
  let i₁ : Fin n := ⟨i₀.val + 1, hi₁_lt⟩
  have hi₀_ne_i₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁])
  have hge_other : ∀ i : Fin n, i ≠ i₁ → (a ≤ u.1 i ↔ a ≤ v.1 i) := fun i hi ↦
    ge_iff_of_prev_sigmaBlock_zero_eq ha hb i fun k hk ↦
      hother k ⟨0, by omega⟩ fun h ↦ hi (Fin.ext (by
        have hk0 : k = i₀ := congrArg Prod.fst h
        subst hk0
        simp [i₁, hk]))
  have hau₀_lt : u.1 i₀ < a := by
    by_contra h
    have hge : a ≤ u.1 i₀ := by omega
    have hgv : a ≤ v.1 i₀ := (hge_other i₀ hi₀_ne_i₁).mp hge
    omega
  have hui₀ : u.1 i₀ = 0 := by
    by_contra hne0
    have hu_pos : 1 ≤ u.1 i₀ := by omega
    have hj_eq : sigmaBlock a b n u i₀ ⟨u.1 i₀, by omega⟩ =
        sigmaBlock a b n v i₀ ⟨u.1 i₀, by omega⟩ :=
      hother i₀ ⟨u.1 i₀, by omega⟩ fun h ↦ hne0 (by
        have := congrArg Fin.val (congrArg Prod.snd h)
        simpa using this)
    rw [sigmaBlock_eq_of_not_isPairHead hau₀_lt hnpu,
      sigmaBlock_of_pairHead ha hi₁_lt hvi₀ hvi₁_ge] at hj_eq
    simp only [decide_eq_decide] at hj_eq
    omega
  have hui₁_lt : u.1 i₁ < a := by
    by_contra h
    have hle' : a ≤ u.1 ⟨i₀.val + 1, hi₁_lt⟩ := by dsimp only [i₁] at h; omega
    exact hnpu ⟨hi₁_lt, hui₀, hle'⟩
  have hnpu₁ : ¬ IsPairHead a n u.1 i₁ := by
    intro hpu₁
    have h0u := (sigmaBlock_zero_eq_true_iff ha hb u i₁).mpr hpu₁
    have h0v : sigmaBlock a b n v i₁ ⟨0, by omega⟩ = true :=
      (hother i₁ ⟨0, by omega⟩ fun h ↦ hi₀_ne_i₁ (congrArg Prod.fst h).symm).symm.trans h0u
    have hpv₁ := (sigmaBlock_zero_eq_true_iff ha hb v i₁).mp h0v
    rcases hpv₁ with ⟨_, hv0', _⟩
    have hvi₁_ge' : a ≤ v.1 i₁ := hvi₁_ge
    omega
  have hu₁_eq : u.1 i₁ = a - 1 := by
    by_contra hne
    have hj_eq : sigmaBlock a b n u i₁ ⟨a - 1, by omega⟩ =
        sigmaBlock a b n v i₁ ⟨a - 1, by omega⟩ :=
      hother i₁ ⟨a - 1, by omega⟩ fun h ↦ hi₀_ne_i₁ (congrArg Prod.fst h).symm
    rw [sigmaBlock_eq_of_not_isPairHead hui₁_lt hnpu₁, sigmaBlock_of_ge hvi₁_ge] at hj_eq
    simp only [decide_eq_decide] at hj_eq
    have hl : u.1 i₁ < a - 1 ∧ a - 1 < a := by omega
    have hr := hj_eq.mp hl
    omega
  have hv₁_eq : v.1 i₁ = a := by
    by_contra hne
    have hv_lt : v.1 i₁ < a + b := horadamVertex_lt v i₁
    have hvi₁_ge' : a ≤ v.1 i₁ := hvi₁_ge
    have hj_eq : sigmaBlock a b n u i₁ ⟨a, by omega⟩ =
        sigmaBlock a b n v i₁ ⟨a, by omega⟩ :=
      hother i₁ ⟨a, by omega⟩ fun h ↦ hi₀_ne_i₁ (congrArg Prod.fst h).symm
    rw [sigmaBlock_eq_of_not_isPairHead hui₁_lt hnpu₁, sigmaBlock_of_ge hvi₁_ge] at hj_eq
    simp only [decide_eq_decide] at hj_eq
    have hr : a ≤ a ∧ a < v.1 i₁ := ⟨le_rfl, by omega⟩
    have hl := hj_eq.mpr hr
    omega
  rw [horadamCube_adj]
  refine ⟨i₁, Or.inl (by omega), fun i hi ↦ ?_⟩
  by_cases hi0 : i = i₀
  · subst hi0; exact hui₀.trans hvi₀.symm
  · exact eq_of_sigmaBlock_eq ha hb i
      (fun j ↦ hother i j fun h ↦ hi0 (congrArg Prod.fst h))
      (hge_other i hi)

/-- Induced-subgraph adjacency characterization for `sigmaFun`: `sigmaFun a b n u` and
`sigmaFun a b n v` are adjacent in `Q_{(a+b-1)n}` if and only if `u` and `v` are adjacent in
`\Pi^{a,b}_n`. -/
theorem sigmaFun_adj_iff (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (u v : HoradamVertex a b n) :
    (hypercubeGraph ((a + b - 1) * n)).Adj (sigmaFun a b n u) (sigmaFun a b n v) ↔
      (horadamCube a b n).Adj u v := by
  constructor
  · rintro ⟨k₀, hk₀_ne, hk₀_eq⟩
    let p₀ := (sigmaIndexEquiv a b n).symm k₀
    let i₀ := p₀.1
    let j₀ := p₀.2
    have hne : sigmaBlock a b n u i₀ j₀ ≠ sigmaBlock a b n v i₀ j₀ := by
      have hk := hk₀_ne
      have hk_eq : k₀ = sigmaIndexEquiv a b n (i₀, j₀) := by
        simp [i₀, j₀, p₀]
      rw [hk_eq, sigmaFun_apply_sigmaIndexEquiv, sigmaFun_apply_sigmaIndexEquiv] at hk
      exact hk
    have hother : ∀ (i : Fin n) (j : Fin (a + b - 1)), (i, j) ≠ (i₀, j₀) →
        sigmaBlock a b n u i j = sigmaBlock a b n v i j := by
      intro i j hij
      have hk_ne : sigmaIndexEquiv a b n (i, j) ≠ k₀ := fun h ↦ hij (by
        have := congrArg (sigmaIndexEquiv a b n).symm h
        simpa [p₀, i₀, j₀] using this)
      have hk := hk₀_eq (sigmaIndexEquiv a b n (i, j)) hk_ne
      simpa only [sigmaFun_apply_sigmaIndexEquiv] using hk
    by_cases hj₀ : j₀.val = 0
    · have hj₀_eq : j₀ = ⟨0, by omega⟩ := Fin.ext hj₀
      rw [hj₀_eq] at hne hother
      cases hu0 : sigmaBlock a b n u i₀ ⟨0, by omega⟩ <;>
        cases hv0 : sigmaBlock a b n v i₀ ⟨0, by omega⟩
      · exact False.elim (hne (hu0.trans hv0.symm))
      · exact sigmaFun_adj_zero_flip ha hb hu0 hv0 hother
      · exact (sigmaFun_adj_zero_flip ha hb hv0 hu0 fun i j hij ↦ (hother i j hij).symm).symm
      · exact False.elim (hne (hu0.trans hv0.symm))
    · have hzero_eq : ∀ i : Fin n,
          sigmaBlock a b n u i ⟨0, by omega⟩ = sigmaBlock a b n v i ⟨0, by omega⟩ := fun i ↦
        hother i ⟨0, by omega⟩ fun h ↦ hj₀ (by
          have := congrArg Fin.val (congrArg Prod.snd h)
          simpa using this.symm)
      have hge_all : ∀ i : Fin n, a ≤ u.1 i ↔ a ≤ v.1 i := fun i ↦
        ge_iff_of_prev_sigmaBlock_zero_eq ha hb i fun k _ ↦ hzero_eq k
      have huv_other : ∀ i : Fin n, i ≠ i₀ → u.1 i = v.1 i := fun i hi ↦
        eq_of_sigmaBlock_eq ha hb i
          (fun j ↦ hother i j fun h ↦ hi (congrArg Prod.fst h))
          (hge_all i)
      have hp_iff : IsPairHead a n u.1 i₀ ↔ IsPairHead a n v.1 i₀ := by
        rw [← sigmaBlock_zero_eq_true_iff ha hb u i₀, ← sigmaBlock_zero_eq_true_iff ha hb v i₀,
          hzero_eq i₀]
      by_cases hpu : IsPairHead a n u.1 i₀
      · have hpv : IsPairHead a n v.1 i₀ := hp_iff.mp hpu
        exfalso
        apply hne
        rw [sigmaBlock_eq_of_isPairHead ha hpu, sigmaBlock_eq_of_isPairHead ha hpv]
      · have hpv : ¬ IsPairHead a n v.1 i₀ := fun h ↦ hpu (hp_iff.mpr h)
        by_cases hau : a ≤ u.1 i₀
        · have hav : a ≤ v.1 i₀ := (hge_all i₀).mp hau
          have hu_lt : u.1 i₀ < a + b := horadamVertex_lt u i₀
          have hv_lt : v.1 i₀ < a + b := horadamVertex_lt v i₀
          have hj_diff : ∀ j : Fin (a + b - 1),
              sigmaBlock a b n u i₀ j ≠ sigmaBlock a b n v i₀ j → j = j₀ := fun j hj ↦
            by_contra fun hne_j ↦ hj (hother i₀ j fun h ↦ hne_j (congrArg Prod.snd h))
          have hne_uv : u.1 i₀ ≠ v.1 i₀ := fun heq ↦ hne (by
            rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav, heq])
          rw [horadamCube_adj]
          refine ⟨i₀, ?_, huv_other⟩
          rcases lt_or_gt_of_ne hne_uv with hlt | hlt
          · left
            by_contra hnot
            have h1 : (⟨u.1 i₀, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have h2 : (⟨u.1 i₀ + 1, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have hval := congrArg Fin.val (h1.trans h2.symm)
            simp only at hval
            omega
          · right
            by_contra hnot
            have h1 : (⟨v.1 i₀, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have h2 : (⟨v.1 i₀ + 1, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_of_ge hau, sigmaBlock_of_ge hav]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have hval := congrArg Fin.val (h1.trans h2.symm)
            simp only at hval
            omega
        · have hav : ¬ a ≤ v.1 i₀ := fun h ↦ hau ((hge_all i₀).mpr h)
          have hu_lt : u.1 i₀ < a := by omega
          have hv_lt : v.1 i₀ < a := by omega
          have hj_diff : ∀ j : Fin (a + b - 1),
              sigmaBlock a b n u i₀ j ≠ sigmaBlock a b n v i₀ j → j = j₀ := fun j hj ↦
            by_contra fun hne_j ↦ hj (hother i₀ j fun h ↦ hne_j (congrArg Prod.snd h))
          have hne_uv : u.1 i₀ ≠ v.1 i₀ := fun heq ↦ hne (by
            rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
              sigmaBlock_eq_of_not_isPairHead hv_lt hpv, heq])
          rw [horadamCube_adj]
          refine ⟨i₀, ?_, huv_other⟩
          rcases lt_or_gt_of_ne hne_uv with hlt | hlt
          · left
            by_contra hnot
            have h1 : (⟨u.1 i₀ + 1, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
                sigmaBlock_eq_of_not_isPairHead hv_lt hpv]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have h2 : (⟨v.1 i₀, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
                sigmaBlock_eq_of_not_isPairHead hv_lt hpv]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have hval := congrArg Fin.val (h1.trans h2.symm)
            simp only at hval
            omega
          · right
            by_contra hnot
            have h1 : (⟨v.1 i₀ + 1, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
                sigmaBlock_eq_of_not_isPairHead hv_lt hpv]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have h2 : (⟨u.1 i₀, by omega⟩ : Fin (a + b - 1)) = j₀ := hj_diff _ (by
              rw [sigmaBlock_eq_of_not_isPairHead hu_lt hpu,
                sigmaBlock_eq_of_not_isPairHead hv_lt hpv]
              simp only [ne_eq, decide_eq_decide]
              omega)
            have hval := congrArg Fin.val (h1.trans h2.symm)
            simp only at hval
            omega
  · intro hadj
    rw [horadamCube_adj] at hadj
    rcases hadj with ⟨i₀, hstep | hstep, hother⟩
    · exact sigmaFun_adj_step ha hb hstep hother
    · exact (sigmaFun_adj_step ha hb hstep fun i hi ↦ (hother i hi).symm).symm

/-- Induced graph embedding $\sigma : \Pi^{a,b}_n \hookrightarrow Q_{(a+b-1)n}$ for `1 ≤ a` and
`1 ≤ b`. -/
def sigmaEmbedding (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    horadamCube a b n ↪g hypercubeGraph ((a + b - 1) * n) where
  toFun := sigmaFun a b n
  inj' := sigmaFun_injective a b n ha hb
  map_rel_iff' := sigmaFun_adj_iff a b n ha hb _ _

/-- Definitional unfolding of `sigmaEmbedding`. -/
theorem sigmaEmbedding_def (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (sigmaEmbedding a b n ha hb : HoradamVertex a b n → Fin ((a + b - 1) * n) → Bool) =
      sigmaFun a b n := by
  rfl

/-- Application lemma for `sigmaEmbedding`. -/
@[simp, grind =]
theorem sigmaEmbedding_apply (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (v : HoradamVertex a b n) :
    sigmaEmbedding a b n ha hb v = sigmaFun a b n v := by
  rfl

/-- For any `a ≥ 1` and `b ≥ 1`, the Horadam cube $\Pi^{a,b}_n$ embeds as an induced subgraph of
the hypercube $Q_{(a+b-1)n}$. -/
theorem exists_embedding_horadamCube_hypercubeGraph (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nonempty (horadamCube a b n ↪g hypercubeGraph ((a + b - 1) * n)) :=
  ⟨sigmaEmbedding a b n ha hb⟩

/-! ### 2. Concrete block examples and non-induced Jacobsthal homomorphism -/

/-- Concrete `sigmaEmbedding` images for $a = 3, b = 2$ (`0 ↦ 0110`, `1 ↦ 0010`, `2 ↦ 0000`,
`03 ↦ 11100000`, `04 ↦ 11100001`). Note `main.tex` line 667 omits one zero in `04`, while
line 767 writes `11100001`. -/
theorem sigmaEmbedding_three_two_examples :
    let v0 : HoradamVertex 3 2 1 :=
      ⟨![0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v1 : HoradamVertex 3 2 1 :=
      ⟨![1], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v2 : HoradamVertex 3 2 1 :=
      ⟨![2], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v03 : HoradamVertex 3 2 2 :=
      ⟨![0, 3], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v04 : HoradamVertex 3 2 2 :=
      ⟨![0, 4], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    sigmaEmbedding 3 2 1 (by omega) (by omega) v0 = ![false, true, true, false] ∧
    sigmaEmbedding 3 2 1 (by omega) (by omega) v1 = ![false, false, true, false] ∧
    sigmaEmbedding 3 2 1 (by omega) (by omega) v2 = ![false, false, false, false] ∧
    sigmaEmbedding 3 2 2 (by omega) (by omega) v03 =
      ![true, true, true, false, false, false, false, false] ∧
    sigmaEmbedding 3 2 2 (by omega) (by omega) v04 =
      ![true, true, true, false, false, false, false, true] := by
  decide

/-- Concrete `sigmaEmbedding` images for the Jacobsthal cube $a = 1, b = 2$
(`0 ↦ 00`, `01 ↦ 1000`, `02 ↦ 1001`). -/
theorem sigmaEmbedding_one_two_examples :
    let v0 : HoradamVertex 1 2 1 :=
      ⟨![0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v01 : HoradamVertex 1 2 2 :=
      ⟨![0, 1], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v02 : HoradamVertex 1 2 2 :=
      ⟨![0, 2], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    sigmaEmbedding 1 2 1 (by omega) (by omega) v0 = ![false, false] ∧
    sigmaEmbedding 1 2 2 (by omega) (by omega) v01 = ![true, false, false, false] ∧
    sigmaEmbedding 1 2 2 (by omega) (by omega) v02 = ![true, false, false, true] := by
  decide

/-- For every `1 ≤ n`, the Jacobsthal vertex count $s^{1,2}_n = \frac{2}{3} 2^n +
\frac{1}{3} (-1)^n$ is strictly smaller than $2^n$. -/
theorem card_jacobsthal_lt_two_pow (n : ℕ) (hn : 1 ≤ n) : horadamCount 1 2 n < 2 ^ n := by
  have hcf := horadamCount_one_two_closed_form n
  have hneg : (-1 : ℤ) ^ n ≤ 1 := by
    rcases Nat.even_or_odd n with hev | hod
    · rw [hev.neg_one_pow]
    · rw [hod.neg_one_pow]; norm_num
  have hpow2 : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hp : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith
  have hlt : (horadamCount 1 2 n : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
    push_cast
    have hpow1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ']
    linarith
  exact Int.ofNat_lt.mp hlt

/-- For every `1 ≤ n`, `HoradamVertex 1 2 n` has strictly fewer vertices than `Fin n → Bool`. -/
theorem card_horadamVertex_one_two_lt (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (HoradamVertex 1 2 n) < Fintype.card (Fin n → Bool) := by
  rw [card_horadamVertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact card_jacobsthal_lt_two_pow n hn

/-- Coordinatewise compressed binary encoding $\tau : \mathcal{S}^{1,2}_n \to \{0,1\}^n$ sending
primitive blocks `0 ↦ 0`, `01 ↦ 10`, and `02 ↦ 11`. -/
def jacobsthalTauFun (n : ℕ) (v : HoradamVertex 1 2 n) (i : Fin n) : Bool :=
  if 1 ≤ v.1 i then
    decide (v.1 i = 2)
  else if hi : i.val + 1 < n then
    decide (1 ≤ v.1 ⟨i.val + 1, hi⟩)
  else
    false

/-- Definitional unfolding of `jacobsthalTauFun`. -/
theorem jacobsthalTauFun_def (n : ℕ) (v : HoradamVertex 1 2 n) :
    jacobsthalTauFun n v = fun i ↦
      if 1 ≤ v.1 i then
        decide (v.1 i = 2)
      else if hi : i.val + 1 < n then
        decide (1 ≤ v.1 ⟨i.val + 1, hi⟩)
      else
        false := by
  rfl

private lemma jacobsthalTauFun_of_ge {n : ℕ} {v : HoradamVertex 1 2 n} {i : Fin n}
    (h : 1 ≤ v.1 i) : jacobsthalTauFun n v i = decide (v.1 i = 2) := by
  simp [jacobsthalTauFun, h]

private lemma jacobsthalTauFun_of_zero_lt {n : ℕ} {v : HoradamVertex 1 2 n} {i : Fin n}
    (h0 : v.1 i = 0) (hi : i.val + 1 < n) :
    jacobsthalTauFun n v i = decide (1 ≤ v.1 ⟨i.val + 1, hi⟩) := by
  simp [jacobsthalTauFun, h0, hi]

private lemma jacobsthalTauFun_of_zero_end {n : ℕ} {v : HoradamVertex 1 2 n} {i : Fin n}
    (h0 : v.1 i = 0) (hi : ¬ i.val + 1 < n) : jacobsthalTauFun n v i = false := by
  simp [jacobsthalTauFun, h0, hi]

/-- Injectivity of `jacobsthalTauFun n`. -/
theorem jacobsthalTauFun_injective (n : ℕ) : Function.Injective (jacobsthalTauFun n) := by
  intro u v huv
  have hcoord : ∀ k : ℕ, ∀ hk : k < n, u.1 ⟨k, hk⟩ = v.1 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hu0 : u.1 ⟨0, hk⟩ = 0 := by
        by_contra hne
        obtain ⟨j, hj, _⟩ := ((isHoradamList_ofFn_iff (by omega) u.1).mp u.2).2 ⟨0, hk⟩ (by omega)
        simp at hj
      have hv0 : v.1 ⟨0, hk⟩ = 0 := by
        by_contra hne
        obtain ⟨j, hj, _⟩ := ((isHoradamList_ofFn_iff (by omega) v.1).mp v.2).2 ⟨0, hk⟩ (by omega)
        simp at hj
      exact hu0.trans hv0.symm
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hprev := ih hk'
      by_cases hu_prev : u.1 ⟨k, hk'⟩ = 0
      · have hv_prev : v.1 ⟨k, hk'⟩ = 0 := hprev.symm.trans hu_prev
        have hτ_prev : jacobsthalTauFun n u ⟨k, hk'⟩ = jacobsthalTauFun n v ⟨k, hk'⟩ :=
          congrFun huv ⟨k, hk'⟩
        rw [jacobsthalTauFun_of_zero_lt hu_prev hk, jacobsthalTauFun_of_zero_lt hv_prev hk,
          decide_eq_decide] at hτ_prev
        by_cases hu_ge : 1 ≤ u.1 ⟨k + 1, hk⟩
        · have hv_ge : 1 ≤ v.1 ⟨k + 1, hk⟩ := hτ_prev.mp hu_ge
          have hu_lt : u.1 ⟨k + 1, hk⟩ < 3 := horadamVertex_lt u ⟨k + 1, hk⟩
          have hv_lt : v.1 ⟨k + 1, hk⟩ < 3 := horadamVertex_lt v ⟨k + 1, hk⟩
          have hτ_curr : jacobsthalTauFun n u ⟨k + 1, hk⟩ = jacobsthalTauFun n v ⟨k + 1, hk⟩ :=
            congrFun huv ⟨k + 1, hk⟩
          rw [jacobsthalTauFun_of_ge hu_ge, jacobsthalTauFun_of_ge hv_ge,
            decide_eq_decide] at hτ_curr
          omega
        · have hv_not : ¬ 1 ≤ v.1 ⟨k + 1, hk⟩ := fun h ↦ hu_ge (hτ_prev.mpr h)
          omega
      · have hu_lt : u.1 ⟨k + 1, hk⟩ < 1 := by
          by_contra h
          obtain ⟨j, hj, hu_j0⟩ :=
            ((isHoradamList_ofFn_iff (by omega) u.1).mp u.2).2 ⟨k + 1, hk⟩ (by omega)
          have hjk : j = ⟨k, hk'⟩ := Fin.ext (by simp at hj ⊢; omega)
          rw [hjk] at hu_j0
          exact hu_prev hu_j0
        have hv_lt : v.1 ⟨k + 1, hk⟩ < 1 := by
          by_contra h
          obtain ⟨j, hj, hv_j0⟩ :=
            ((isHoradamList_ofFn_iff (by omega) v.1).mp v.2).2 ⟨k + 1, hk⟩ (by omega)
          have hjk : j = ⟨k, hk'⟩ := Fin.ext (by simp at hj ⊢; omega)
          rw [hjk] at hv_j0
          exact hu_prev (hprev.trans hv_j0)
        omega
  apply Subtype.ext
  ext i
  exact hcoord i.val i.isLt

private lemma jacobsthalTauFun_map_adj_step {n : ℕ} {u v : HoradamVertex 1 2 n} {i₀ : Fin n}
    (hstep : u.1 i₀ + 1 = v.1 i₀) (hother : ∀ i : Fin n, i ≠ i₀ → u.1 i = v.1 i) :
    (hypercubeGraph n).Adj (jacobsthalTauFun n u) (jacobsthalTauFun n v) := by
  have hu_lt : u.1 i₀ < 3 := horadamVertex_lt u i₀
  have hv_lt : v.1 i₀ < 3 := horadamVertex_lt v i₀
  by_cases hu0 : u.1 i₀ = 0
  · have hv1 : v.1 i₀ = 1 := by omega
    obtain ⟨k, hk, hvk0⟩ := ((isHoradamList_ofFn_iff (by omega) v.1).mp v.2).2 i₀ (by omega)
    have hk_ne : k ≠ i₀ := Fin.ne_of_val_ne (by omega)
    have huk0 : u.1 k = 0 := (hother k hk_ne).trans hvk0
    have hk1_lt : k.val + 1 < n := by omega
    have hk1_eq : (⟨k.val + 1, hk1_lt⟩ : Fin n) = i₀ := Fin.ext hk.symm
    have hother_eq : ∀ i : Fin n, i ≠ k → jacobsthalTauFun n u i = jacobsthalTauFun n v i := by
      intro i hi
      by_cases hi₀ : i = i₀
      · subst i
        have hu_next_zero : ∀ hnext : i₀.val + 1 < n, u.1 ⟨i₀.val + 1, hnext⟩ = 0 := by
          intro hnext
          by_contra hne0
          have hv_next : 1 ≤ v.1 ⟨i₀.val + 1, hnext⟩ := by
            rw [← hother ⟨i₀.val + 1, hnext⟩ (Fin.ne_of_val_ne (by simp))]
            omega
          obtain ⟨m, hm, hvm0⟩ :=
            ((isHoradamList_ofFn_iff (by omega) v.1).mp v.2).2 ⟨i₀.val + 1, hnext⟩ hv_next
          have hmi : m = i₀ := Fin.ext (by simp at hm; omega)
          subst hmi
          omega
        by_cases hnext : i₀.val + 1 < n
        · rw [jacobsthalTauFun_of_zero_lt hu0 hnext, jacobsthalTauFun_of_ge (by omega),
            hu_next_zero hnext, hv1]
          rfl
        · rw [jacobsthalTauFun_of_zero_end hu0 hnext, jacobsthalTauFun_of_ge (by omega), hv1]
          rfl
      · have hui : u.1 i = v.1 i := hother i hi₀
        by_cases hge : 1 ≤ u.1 i
        · rw [jacobsthalTauFun_of_ge hge, jacobsthalTauFun_of_ge (hui ▸ hge), hui]
        · have hu_i0 : u.1 i = 0 := by omega
          have hv_i0 : v.1 i = 0 := hui.symm.trans hu_i0
          by_cases hnext : i.val + 1 < n
          · have hnext_ne : (⟨i.val + 1, hnext⟩ : Fin n) ≠ i₀ :=
              Fin.ne_of_val_ne (by intro h; apply hi; exact Fin.ext (by simp at h; omega))
            rw [jacobsthalTauFun_of_zero_lt hu_i0 hnext, jacobsthalTauFun_of_zero_lt hv_i0 hnext,
              hother _ hnext_ne]
          · rw [jacobsthalTauFun_of_zero_end hu_i0 hnext, jacobsthalTauFun_of_zero_end hv_i0 hnext]
    refine ⟨k, ?_, hother_eq⟩
    rw [jacobsthalTauFun_of_zero_lt huk0 hk1_lt, jacobsthalTauFun_of_zero_lt hvk0 hk1_lt,
      hk1_eq, hu0, hv1]
    simp
  · have hu1 : u.1 i₀ = 1 := by omega
    have hv2 : v.1 i₀ = 2 := by omega
    refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
    · rw [jacobsthalTauFun_of_ge (by omega), jacobsthalTauFun_of_ge (by omega), hu1, hv2]
      simp
    · have hui : u.1 i = v.1 i := hother i hi
      by_cases hge : 1 ≤ u.1 i
      · rw [jacobsthalTauFun_of_ge hge, jacobsthalTauFun_of_ge (hui ▸ hge), hui]
      · have hu_i0 : u.1 i = 0 := by omega
        have hv_i0 : v.1 i = 0 := hui.symm.trans hu_i0
        by_cases hnext : i.val + 1 < n
        · by_cases hi_prev : (⟨i.val + 1, hnext⟩ : Fin n) = i₀
          · rw [jacobsthalTauFun_of_zero_lt hu_i0 hnext, jacobsthalTauFun_of_zero_lt hv_i0 hnext,
              hi_prev, hu1, hv2]
            simp
          · rw [jacobsthalTauFun_of_zero_lt hu_i0 hnext, jacobsthalTauFun_of_zero_lt hv_i0 hnext,
              hother _ hi_prev]
        · rw [jacobsthalTauFun_of_zero_end hu_i0 hnext, jacobsthalTauFun_of_zero_end hv_i0 hnext]

/-- Injective graph homomorphism $\tau : \Pi^{1,2}_n \to Q_n$ mapping primitive blocks
`0 ↦ [false]`, `01 ↦ [true, false]`, `02 ↦ [true, true]`. -/
def jacobsthalTauHom (n : ℕ) : horadamCube 1 2 n →g hypercubeGraph n where
  toFun := jacobsthalTauFun n
  map_rel' {u v} hadj := by
    rw [horadamCube_adj] at hadj
    rcases hadj with ⟨i₀, hstep | hstep, hother⟩
    · exact jacobsthalTauFun_map_adj_step hstep hother
    · exact (jacobsthalTauFun_map_adj_step hstep fun i hi ↦ (hother i hi).symm).symm

/-- Definitional unfolding of `jacobsthalTauHom`. -/
theorem jacobsthalTauHom_def (n : ℕ) :
    (jacobsthalTauHom n : HoradamVertex 1 2 n → Fin n → Bool) = jacobsthalTauFun n := by
  rfl

/-- Application lemma for `jacobsthalTauHom`. -/
@[simp, grind =]
theorem jacobsthalTauHom_apply (n : ℕ) (v : HoradamVertex 1 2 n) :
    jacobsthalTauHom n v = jacobsthalTauFun n v := by
  rfl

/-- `jacobsthalTauHom n` is injective on vertices. -/
theorem jacobsthalTauHom_injective (n : ℕ) : Function.Injective (jacobsthalTauHom n) :=
  jacobsthalTauFun_injective n

/-- Both $n = 4$ non-edge counterexamples showing that `jacobsthalTauHom 4` is not an induced
subgraph embedding of $\Pi^{1,2}_4$ into $Q_4$: `(0001, 0020)` and `(0200, 0010)` map to adjacent
vertices in $Q_4$ (`0010 ~ 0110` and `1100 ~ 0100`) while failing adjacency in $\Pi^{1,2}_4$. -/
theorem jacobsthalTauHom_four_not_embedding :
    let v0001 : HoradamVertex 1 2 4 :=
      ⟨![0, 0, 0, 1], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v0020 : HoradamVertex 1 2 4 :=
      ⟨![0, 0, 2, 0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v0200 : HoradamVertex 1 2 4 :=
      ⟨![0, 2, 0, 0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v0010 : HoradamVertex 1 2 4 :=
      ⟨![0, 0, 1, 0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    jacobsthalTauHom 4 v0001 = ![false, false, true, false] ∧
    jacobsthalTauHom 4 v0020 = ![false, true, true, false] ∧
    (hypercubeGraph 4).Adj (jacobsthalTauHom 4 v0001) (jacobsthalTauHom 4 v0020) ∧
    ¬ (horadamCube 1 2 4).Adj v0001 v0020 ∧
    jacobsthalTauHom 4 v0200 = ![true, true, false, false] ∧
    jacobsthalTauHom 4 v0010 = ![false, true, false, false] ∧
    (hypercubeGraph 4).Adj (jacobsthalTauHom 4 v0200) (jacobsthalTauHom 4 v0010) ∧
    ¬ (horadamCube 1 2 4).Adj v0200 v0010 := by
  simp only [horadamCube_adj]
  decide

/-! ### 3. Connectedness, median closure, and median graph theorem -/

private lemma reachable_horadamVertexZero (a b n : ℕ) (ha : 1 ≤ a) :
    ∀ (s : ℕ) (v : HoradamVertex a b n), (∑ i : Fin n, v.1 i) ≤ s →
      (horadamCube a b n).Reachable v (horadamVertexZero a b n ha) := by
  intro s
  induction s with
  | zero =>
    intro v hsum
    have hv : v = horadamVertexZero a b n ha := by
      apply Subtype.ext
      ext i
      have hi : v.1 i ≤ ∑ j : Fin n, v.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [horadamVertexZero_apply]
      omega
    rw [hv]
  | succ s ih =>
    intro v hsum
    by_cases hall : ∀ i : Fin n, v.1 i = 0
    · have hv : v = horadamVertexZero a b n ha := by
        apply Subtype.ext
        ext i
        rw [horadamVertexZero_apply]
        exact hall i
      rw [hv]
    · push Not at hall
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < v.1 i
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
      let i₀ : Fin n := S.max' hS
      have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS
      have hi₀_pos : 0 < v.1 i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hgt_zero : ∀ j : Fin n, i₀ < j → v.1 j = 0 := by
        intro j hj
        by_contra hne0
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne0⟩
        exact absurd (Finset.le_max' S j hj_mem) (not_le_of_gt hj)
      let wFun : Fin n → ℕ := Function.update v.1 i₀ (v.1 i₀ - 1)
      have hw : IsHoradamList a b (List.ofFn wFun) := by
        rw [isHoradamList_ofFn_iff ha]
        refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
        · have hv_lt : v.1 i < a + b := horadamVertex_lt v i
          by_cases hi : i = i₀
          · subst hi; simp only [wFun, Function.update_self]; omega
          · simp only [wFun, Function.update_of_ne hi]; exact hv_lt
        · have hle_v : a ≤ v.1 i := by
            by_cases hi : i = i₀
            · subst hi; simp only [wFun, Function.update_self] at hle; omega
            · simp only [wFun, Function.update_of_ne hi] at hle; exact hle
          obtain ⟨k, hk, hvk0⟩ := ((isHoradamList_ofFn_iff ha v.1).mp v.2).2 i hle_v
          have hk_ne : k ≠ i₀ := by
            intro heq
            subst heq
            have hi_gt : i₀ < i := Fin.lt_def.mpr (by omega)
            have hi0 := hgt_zero i hi_gt
            omega
          exact ⟨k, hk, by simp only [wFun, Function.update_of_ne hk_ne]; exact hvk0⟩
      let v' : HoradamVertex a b n := ⟨wFun, hw⟩
      have hadj : (horadamCube a b n).Adj v v' := by
        rw [horadamCube_adj]
        refine ⟨i₀, Or.inr ?_, fun j hj ↦ ?_⟩
        · simp only [v', wFun, Function.update_self]; omega
        · simp only [v', wFun, Function.update_of_ne hj]
      have hsum_v : ∑ i : Fin n, v.1 i = v.1 i₀ + ∑ i ∈ Finset.univ.erase i₀, v.1 i :=
        (Finset.add_sum_erase Finset.univ v.1 (Finset.mem_univ i₀)).symm
      have hsum_v' : ∑ i : Fin n, v'.1 i = v'.1 i₀ + ∑ i ∈ Finset.univ.erase i₀, v'.1 i :=
        (Finset.add_sum_erase Finset.univ v'.1 (Finset.mem_univ i₀)).symm
      have hsum_rest :
          ∑ i ∈ Finset.univ.erase i₀, v'.1 i = ∑ i ∈ Finset.univ.erase i₀, v.1 i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [v', wFun, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hv'_sum : ∑ i : Fin n, v'.1 i ≤ s := by
        have hv'i₀ : v'.1 i₀ = v.1 i₀ - 1 := by simp [v', wFun]
        omega
      exact hadj.reachable.trans (ih v' hv'_sum)

/-- For any `1 ≤ a`, the Horadam cube $\Pi^{a,b}_n$ is connected. -/
theorem connected_horadamCube (a b n : ℕ) (ha : 1 ≤ a) : (horadamCube a b n).Connected := by
  let _ : Nonempty (HoradamVertex a b n) := ⟨horadamVertexZero a b n ha⟩
  exact ⟨fun u v ↦ (reachable_horadamVertexZero a b n ha _ u le_rfl).trans
    (reachable_horadamVertexZero a b n ha _ v le_rfl).symm⟩

private def natMed3 (p q r : ℕ) : ℕ :=
  max (min p q) (min (max p q) r)

private lemma natMed3_le_iff {p q r k : ℕ} :
    natMed3 p q r ≤ k ↔ (p ≤ k ∧ q ≤ k) ∨ (q ≤ k ∧ r ≤ k) ∨ (r ≤ k ∧ p ≤ k) := by
  simp only [natMed3]
  omega

private lemma le_natMed3_iff {p q r k : ℕ} :
    k ≤ natMed3 p q r ↔ (k ≤ p ∧ k ≤ q) ∨ (k ≤ q ∧ k ≤ r) ∨ (k ≤ r ∧ k ≤ p) := by
  simp only [natMed3]
  omega

private lemma natMed3_eq_zero_iff {p q r : ℕ} :
    natMed3 p q r = 0 ↔ (p = 0 ∧ q = 0) ∨ (q = 0 ∧ r = 0) ∨ (r = 0 ∧ p = 0) := by
  simp only [natMed3]
  omega

private lemma natMed3_eq_of_eq_of_le {p q r k : ℕ} (hp : p ≤ k) (hq : q ≤ k) (hr : r ≤ k) :
    (natMed3 p q r = k ↔ (p = k ∧ q = k) ∨ (q = k ∧ r = k) ∨ (r = k ∧ p = k)) := by
  simp only [natMed3]
  omega

private lemma natMed3_pos_iff {p q r : ℕ} :
    0 < natMed3 p q r ↔ (0 < p ∧ 0 < q) ∨ (0 < q ∧ 0 < r) ∨ (0 < r ∧ 0 < p) := by
  simp only [natMed3]
  omega

private lemma median3_decide_le (p q r j : ℕ) :
    Bool.median3 (decide (p ≤ j)) (decide (q ≤ j)) (decide (r ≤ j)) =
      decide (natMed3 p q r ≤ j) := by
  rw [Bool.median3_def]
  by_cases hp : p ≤ j <;> by_cases hq : q ≤ j <;> by_cases hr : r ≤ j <;>
    simp [natMed3, hp, hq, hr]

private lemma natMed3_add_left (a p q r : ℕ) :
    a + natMed3 p q r = natMed3 (a + p) (a + q) (a + r) := by
  simp only [natMed3]
  omega

private lemma median3_decide_lt (p q r j : ℕ) :
    Bool.median3 (decide (j < p)) (decide (j < q)) (decide (j < r)) =
      decide (j < natMed3 p q r) := by
  rw [Bool.median3_def]
  by_cases hp : j < p <;> by_cases hq : j < q <;> by_cases hr : j < r <;>
    simp [natMed3, hp, hq, hr]

private def blockAlpha (a n : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  if a ≤ w i then a
  else if IsPairHead a n w i then 0
  else w i + 1

private def blockBeta (a n : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  if a ≤ w i then w i - a else 0

private lemma blockAlpha_le (a n : ℕ) (w : Fin n → ℕ) (i : Fin n) : blockAlpha a n w i ≤ a := by
  by_cases h1 : a ≤ w i
  · simp [blockAlpha, h1]
  · by_cases h2 : IsPairHead a n w i
    · simp [blockAlpha, h1, h2]
    · simp [blockAlpha, h1, h2]; omega

private lemma blockBeta_lt {a b n : ℕ} (hb : 1 ≤ b) (w : HoradamVertex a b n) (i : Fin n) :
    blockBeta a n w.1 i < b := by
  have hw := horadamVertex_lt w i
  by_cases h : a ≤ w.1 i
  · simp [blockBeta, h]; omega
  · simp [blockBeta, h]; omega

private lemma sigmaBlock_eq_decide_alpha {a b n : ℕ} (ha : 1 ≤ a) (w : HoradamVertex a b n)
    (i : Fin n) {j : Fin (a + b - 1)} (hj : j.val < a) :
    sigmaBlock a b n w i j = decide (blockAlpha a n w.1 i ≤ j.val) := by
  by_cases hle : a ≤ w.1 i
  · rw [sigmaBlock_of_ge hle]
    simp only [blockAlpha, hle, ↓reduceIte, decide_eq_decide]
    omega
  · by_cases hp : IsPairHead a n w.1 i
    · rw [sigmaBlock_eq_of_isPairHead ha hp]
      simp only [blockAlpha, hle, hp, ↓reduceIte, hj, decide_true, Nat.zero_le]
    · rw [sigmaBlock_eq_of_not_isPairHead (by omega) hp]
      simp only [blockAlpha, hle, hp, ↓reduceIte, decide_eq_decide]
      omega

private lemma sigmaBlock_eq_decide_beta {a b n : ℕ} (ha : 1 ≤ a) (w : HoradamVertex a b n)
    (i : Fin n) {j : Fin (a + b - 1)} (hj : a ≤ j.val) :
    sigmaBlock a b n w i j = decide (j.val < a + blockBeta a n w.1 i) := by
  by_cases hle : a ≤ w.1 i
  · rw [sigmaBlock_of_ge hle]
    simp only [blockBeta, hle, ↓reduceIte, decide_eq_decide]
    omega
  · by_cases hp : IsPairHead a n w.1 i
    · rw [sigmaBlock_eq_of_isPairHead ha hp]
      simp only [blockBeta, hle, ↓reduceIte, decide_eq_decide]
      omega
    · rw [sigmaBlock_eq_of_not_isPairHead (by omega) hp]
      simp only [blockBeta, hle, ↓reduceIte, decide_eq_decide]
      omega

private lemma blockAlpha_eq_zero_iff {a n : ℕ} (ha : 1 ≤ a) (w : Fin n → ℕ) (i : Fin n) :
    blockAlpha a n w i = 0 ↔ IsPairHead a n w i := by
  by_cases h1 : a ≤ w i
  · simp only [blockAlpha, h1, ↓reduceIte]
    constructor
    · intro h; omega
    · rintro ⟨_, h0, _⟩; omega
  · by_cases h2 : IsPairHead a n w i
    · simp [blockAlpha, h1, h2]
    · simp [blockAlpha, h1, h2]

private lemma blockBeta_pos_imp_prev_zero {a b n : ℕ} (ha : 1 ≤ a) (w : HoradamVertex a b n)
    (i : Fin n) (hpos : 0 < blockBeta a n w.1 i) :
    ∃ (_ : i.val ≠ 0), blockAlpha a n w.1 ⟨i.val - 1, by omega⟩ = 0 := by
  have hle : a ≤ w.1 i := by
    by_contra h
    simp [blockBeta, h] at hpos
  obtain ⟨k, hk, hw0⟩ := ((isHoradamList_ofFn_iff ha w.1).mp w.2).2 i hle
  have hi0 : i.val ≠ 0 := by omega
  have hki : k = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hki] at hw0
  have hi1 : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hi1⟩ : Fin n) = i :=
    Fin.ext (by simp; omega)
  have hle' : a ≤ w.1 ⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hi1⟩ := by rwa [hidx]
  refine ⟨hi0, (blockAlpha_eq_zero_iff ha w.1 _).mpr ⟨hi1, hw0, hle'⟩⟩

/-- The image of `sigmaEmbedding a b n ha hb` in `Q_{(a+b-1)n}` is closed under the ternary
coordinatewise Boolean median `Subcube.median`. -/
theorem isMedianClosed_range_sigmaEmbedding (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Subcube.IsMedianClosed (Set.range (sigmaEmbedding a b n ha hb)) := by
  rintro _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
  let α : Fin n → ℕ := fun i ↦
    natMed3 (blockAlpha a n u.1 i) (blockAlpha a n v.1 i) (blockAlpha a n w.1 i)
  let β : Fin n → ℕ := fun i ↦
    natMed3 (blockBeta a n u.1 i) (blockBeta a n v.1 i) (blockBeta a n w.1 i)
  have hα_le : ∀ i, α i ≤ a := fun i ↦
    natMed3_le_iff.mpr (Or.inl ⟨blockAlpha_le a n u.1 i, blockAlpha_le a n v.1 i⟩)
  have hβ_lt : ∀ i, β i < b := fun i ↦ by
    have h1 := blockBeta_lt hb u i
    have h2 := blockBeta_lt hb v i
    have h3 := blockBeta_lt hb w i
    simp only [β, natMed3]
    omega
  have hα_zero_next : ∀ k : Fin n, α k = 0 →
      ∃ hk : k.val + 1 < n, α ⟨k.val + 1, hk⟩ = a := by
    intro k hk0
    have hmed0 : (blockAlpha a n u.1 k = 0 ∧ blockAlpha a n v.1 k = 0) ∨
        (blockAlpha a n v.1 k = 0 ∧ blockAlpha a n w.1 k = 0) ∨
        (blockAlpha a n w.1 k = 0 ∧ blockAlpha a n u.1 k = 0) :=
      natMed3_eq_zero_iff.mp hk0
    have hstep : ∀ x y : HoradamVertex a b n,
        blockAlpha a n x.1 k = 0 → blockAlpha a n y.1 k = 0 →
        ∃ hk : k.val + 1 < n, blockAlpha a n x.1 ⟨k.val + 1, hk⟩ = a ∧
          blockAlpha a n y.1 ⟨k.val + 1, hk⟩ = a := by
      intro x y hx hy
      obtain ⟨hkx, _, hlex⟩ := (blockAlpha_eq_zero_iff ha x.1 k).mp hx
      obtain ⟨_, _, hley⟩ := (blockAlpha_eq_zero_iff ha y.1 k).mp hy
      exact ⟨hkx, by simp [blockAlpha, hlex], by simp [blockAlpha, hley]⟩
    rcases hmed0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hk, ha1, ha2⟩ := hstep u v h1 h2
      refine ⟨hk, (natMed3_eq_of_eq_of_le (blockAlpha_le _ _ _ _) (blockAlpha_le _ _ _ _)
        (blockAlpha_le _ _ _ _)).mpr (Or.inl ⟨ha1, ha2⟩)⟩
    · obtain ⟨hk, ha1, ha2⟩ := hstep v w h1 h2
      refine ⟨hk, (natMed3_eq_of_eq_of_le (blockAlpha_le _ _ _ _) (blockAlpha_le _ _ _ _)
        (blockAlpha_le _ _ _ _)).mpr (Or.inr (Or.inl ⟨ha1, ha2⟩))⟩
    · obtain ⟨hk, ha1, ha2⟩ := hstep w u h1 h2
      refine ⟨hk, (natMed3_eq_of_eq_of_le (blockAlpha_le _ _ _ _) (blockAlpha_le _ _ _ _)
        (blockAlpha_le _ _ _ _)).mpr (Or.inr (Or.inr ⟨ha1, ha2⟩))⟩
  have hβ_pos_prev : ∀ i : Fin n, 0 < β i →
      i.val ≠ 0 ∧ α ⟨i.val - 1, by omega⟩ = 0 := by
    intro i hpos
    rcases natMed3_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hi0, ha1⟩ := blockBeta_pos_imp_prev_zero ha u i h1
      obtain ⟨_, ha2⟩ := blockBeta_pos_imp_prev_zero ha v i h2
      exact ⟨hi0, natMed3_eq_zero_iff.mpr (Or.inl ⟨ha1, ha2⟩)⟩
    · obtain ⟨hi0, ha1⟩ := blockBeta_pos_imp_prev_zero ha v i h1
      obtain ⟨_, ha2⟩ := blockBeta_pos_imp_prev_zero ha w i h2
      exact ⟨hi0, natMed3_eq_zero_iff.mpr (Or.inr (Or.inl ⟨ha1, ha2⟩))⟩
    · obtain ⟨hi0, ha1⟩ := blockBeta_pos_imp_prev_zero ha w i h1
      obtain ⟨_, ha2⟩ := blockBeta_pos_imp_prev_zero ha u i h2
      exact ⟨hi0, natMed3_eq_zero_iff.mpr (Or.inr (Or.inr ⟨ha1, ha2⟩))⟩
  let prevZero : Fin n → Bool := fun i ↦
    if hi : i.val ≠ 0 then decide (α ⟨i.val - 1, by omega⟩ = 0) else false
  let zFun : Fin n → ℕ := fun i ↦
    if prevZero i then a + β i else α i - 1
  have hz_horadam : IsHoradamList a b (List.ofFn zFun) := by
    rw [isHoradamList_ofFn_iff ha]
    refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
    · dsimp only [zFun]
      split_ifs with hpz
      · have := hβ_lt i; omega
      · have := hα_le i; omega
    · have hpz : prevZero i = true := by
        by_contra hnot
        have hlt : zFun i < a := by
          have h1 := hα_le i
          simp only [zFun, Bool.not_eq_true] at hnot ⊢
          rw [hnot]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        omega
      have hi0 : i.val ≠ 0 := by
        by_contra h0
        simp [prevZero, h0] at hpz
      have hα_prev : α ⟨i.val - 1, by omega⟩ = 0 := by
        simpa [prevZero, hi0] using hpz
      have hprev_not : prevZero ⟨i.val - 1, by omega⟩ = false := by
        by_cases hm : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0
        · dsimp only [prevZero]
          split_ifs with hhm
          · simp only [decide_eq_false_iff_not]
            intro hα_pp
            obtain ⟨hk, hα_curr⟩ := hα_zero_next _ hα_pp
            have hidx : (⟨(⟨i.val - 1 - 1, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) =
                ⟨i.val - 1, by omega⟩ := by
              apply Fin.ext
              simp only
              have : i.val - 1 ≠ 0 := hm
              omega
            rw [hidx, hα_prev] at hα_curr
            omega
          · exfalso; apply hhm; simpa using hm
        · simp [prevZero, hm]
      refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
      simp [zFun, hprev_not, hα_prev]
  let z : HoradamVertex a b n := ⟨zFun, hz_horadam⟩
  refine ⟨z, ?_⟩
  ext k
  let p := (sigmaIndexEquiv a b n).symm k
  have hk_eq : k = sigmaIndexEquiv a b n p := ((sigmaIndexEquiv a b n).apply_symm_apply k).symm
  rw [hk_eq, Subcube.median_apply, sigmaEmbedding_apply, sigmaEmbedding_apply,
    sigmaEmbedding_apply, sigmaEmbedding_apply, sigmaFun_apply_sigmaIndexEquiv,
    sigmaFun_apply_sigmaIndexEquiv, sigmaFun_apply_sigmaIndexEquiv,
    sigmaFun_apply_sigmaIndexEquiv]
  let i := p.1
  let j := p.2
  change sigmaBlock a b n z i j =
    Bool.median3 (sigmaBlock a b n u i j) (sigmaBlock a b n v i j) (sigmaBlock a b n w i j)
  symm
  have hα_z : blockAlpha a n z.1 i = α i := by
    by_cases hpz : prevZero i = true
    · have hge_z : a ≤ z.1 i := by
        change a ≤ zFun i
        simp only [zFun, hpz, ↓reduceIte]
        omega
      have hi0 : i.val ≠ 0 := by
        by_contra h0; simp [prevZero, h0] at hpz
      have hα_prev : α ⟨i.val - 1, by omega⟩ = 0 := by
        simpa [prevZero, hi0] using hpz
      obtain ⟨hk, hα_curr⟩ := hα_zero_next ⟨i.val - 1, by omega⟩ hα_prev
      have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) = i :=
        Fin.ext (by simp; omega)
      rw [hidx] at hα_curr
      simp [blockAlpha, hge_z, hα_curr]
    · have hpzf : prevZero i = false := Bool.eq_false_iff.mpr hpz
      have hlt_z : z.1 i < a := by
        have := hα_le i
        change zFun i < a
        simp only [zFun, hpzf, Bool.false_eq_true, ↓reduceIte]
        omega
      by_cases hα0 : α i = 0
      · have hz0 : z.1 i = 0 := by
          change zFun i = 0
          simp [zFun, hpzf, hα0]
        obtain ⟨hi1, hα_next⟩ := hα_zero_next i hα0
        have hpz_next : prevZero ⟨i.val + 1, hi1⟩ = true := by
          dsimp only [prevZero]
          split_ifs with hne0
          · simp only [decide_eq_true_eq]
            have hidx : (⟨(⟨i.val + 1, hi1⟩ : Fin n).val - 1, by omega⟩ : Fin n) = i :=
              Fin.ext (by simp)
            rwa [hidx]
          · simp at hne0
        have hge_next : a ≤ z.1 ⟨i.val + 1, hi1⟩ := by
          change a ≤ zFun ⟨i.val + 1, hi1⟩
          simp only [zFun, hpz_next, ↓reduceIte]
          omega
        have hp_z : IsPairHead a n z.1 i := ⟨hi1, hz0, hge_next⟩
        simp [blockAlpha, not_le_of_gt hlt_z, hp_z, hα0]
      · have hnp_z : ¬ IsPairHead a n z.1 i := by
          rintro ⟨hi1, _, hge_next⟩
          have hpz_next : prevZero ⟨i.val + 1, hi1⟩ = true := by
            by_contra hnot
            have hnotf : prevZero ⟨i.val + 1, hi1⟩ = false := Bool.eq_false_iff.mpr hnot
            have hlt_next : z.1 ⟨i.val + 1, hi1⟩ < a := by
              have := hα_le ⟨i.val + 1, hi1⟩
              change zFun ⟨i.val + 1, hi1⟩ < a
              simp only [zFun, hnotf, Bool.false_eq_true, ↓reduceIte]
              omega
            omega
          have hi1_ne : (⟨i.val + 1, hi1⟩ : Fin n).val ≠ 0 := by simp
          have hαi : α i = 0 := by
            have hd : decide (α ⟨(⟨i.val + 1, hi1⟩ : Fin n).val - 1, by omega⟩ = 0) = true := by
              simpa [prevZero, hi1_ne] using hpz_next
            have hidx : (⟨(⟨i.val + 1, hi1⟩ : Fin n).val - 1, by omega⟩ : Fin n) = i :=
              Fin.ext (by simp)
            rw [hidx, decide_eq_true_eq] at hd
            exact hd
          exact hα0 hαi
        have hzi_eq : z.1 i = α i - 1 := by
          change zFun i = α i - 1
          simp [zFun, hpzf]
        have hzi_lt : z.1 i < a := hlt_z
        simp only [blockAlpha, hnp_z, ↓reduceIte]
        split_ifs <;> omega
  have hβ_z : blockBeta a n z.1 i = β i := by
    by_cases hpz : prevZero i = true
    · change blockBeta a n zFun i = β i
      simp only [blockBeta, zFun, hpz, ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
      omega
    · have hpzf : prevZero i = false := Bool.eq_false_iff.mpr hpz
      have hβ0 : β i = 0 := by
        by_contra hne0
        obtain ⟨hi0, hα_prev⟩ := hβ_pos_prev i (Nat.pos_of_ne_zero hne0)
        have : prevZero i = true := by simpa [prevZero, hi0] using hα_prev
        exact hpz this
      have hlt_z : z.1 i < a := by
        have := hα_le i
        change zFun i < a
        simp only [zFun, hpzf, Bool.false_eq_true, ↓reduceIte]
        omega
      simp [blockBeta, not_le_of_gt hlt_z, hβ0]
  by_cases hj : j.val < a
  · rw [sigmaBlock_eq_decide_alpha ha u i hj, sigmaBlock_eq_decide_alpha ha v i hj,
      sigmaBlock_eq_decide_alpha ha w i hj, sigmaBlock_eq_decide_alpha ha z i hj,
      median3_decide_le, hα_z]
  · have hj_ge : a ≤ j.val := by omega
    rw [sigmaBlock_eq_decide_beta ha u i hj_ge, sigmaBlock_eq_decide_beta ha v i hj_ge,
      sigmaBlock_eq_decide_beta ha w i hj_ge, sigmaBlock_eq_decide_beta ha z i hj_ge,
      median3_decide_lt, ← natMed3_add_left, hβ_z]

/-- For all `a ≥ 1`, `b ≥ 1`, and `n : ℕ`, the Horadam cube $\Pi^{a,b}_n$ is a median graph. -/
theorem isMedianGraph_horadamCube (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PaperLib.SimpleGraph.IsMedianGraph (horadamCube a b n) :=
  PaperLib.SimpleGraph.IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed
    (connected_horadamCube a b n ha)
    (sigmaEmbedding a b n ha hb)
    (isMedianClosed_range_sigmaEmbedding a b n ha hb)

/-- Explicit median verification in $\Pi^{3,2}_3$: the median of `042`, `204`, and `110` is
`112`. -/
theorem median_three_two_three_example :
    let v042 : HoradamVertex 3 2 3 :=
      ⟨![0, 4, 2], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v204 : HoradamVertex 3 2 3 :=
      ⟨![2, 0, 4], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v110 : HoradamVertex 3 2 3 :=
      ⟨![1, 1, 0], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    let v112 : HoradamVertex 3 2 3 :=
      ⟨![1, 1, 2], (isHoradamList_ofFn_iff (by omega) _).mpr (by decide)⟩
    (isMedianGraph_horadamCube 3 2 3 (by omega) (by omega)).median v042 v204 v110 = v112 := by
  intro v042 v204 v110 v112
  have hmed := PaperLib.SimpleGraph.IsMedianGraph.embedding_median_eq_of_isMedianClosed
    (isMedianGraph_horadamCube 3 2 3 (by omega) (by omega))
    (sigmaEmbedding 3 2 3 (by omega) (by omega))
    (isMedianClosed_range_sigmaEmbedding 3 2 3 (by omega) (by omega)) v042 v204 v110
  exact (sigmaEmbedding 3 2 3 (by omega) (by omega)).injective (hmed.trans (by decide))

end Papers.arxiv_2410_03193
