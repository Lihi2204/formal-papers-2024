module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.SetDisjointness
public import Papers.arxiv_2407_17686.OneLayerModels

/-!
# Communication-Protocol Reduction for $p$-Bit $1$-Layer Transformers

This module formalizes Yao's set-disjointness lower bound, the repeating set-disjointness motif
sequence, and deterministic interactive communication protocol simulations for the $p$-bit
$1$-layer transformer architectures defined in `OneLayerModels.lean` under standard Lean axioms:

1. **Yao's set-disjointness lower bound (`theorem_yao_lb`, `theorem_yao_lb_nonempty`)**: any
   $c$-bit deterministic two-party interactive protocol computing `setDisjointness n` satisfies
   $n \le c$, including when Alice's input is restricted to nonempty indicator vectors.
2. **Repeating motif reduction and communication protocol (`disjointnessSeq`,
   `condKGram_disjointnessSeq_one`, `exists_protocol_of_*`)**: for every Markov order $k \ge 2$, any
   $p$-bit $1$-layer transformer (`PBitsOneLayerTransformer`, `SignedOneLayerTransformer`,
   `CodebookOneLayerTransformer`, `FloatOneLayerTransformer`, or `QuantizedOneLayerTransformer`)
   approximating `condKGram k` on ternary sequences of length $T$ (`m * (k + 1) + k ≤ T`) to
   additive error at most $1 / (3 T)$ induces an explicit $(2 p H + d p + 1)$-bit deterministic
   interactive protocol for set disjointness.

## Main declarations

- `Papers.arxiv_2407_17686.theorem_yao_lb`,
  `Papers.arxiv_2407_17686.theorem_yao_lb_nonempty`.
- `Papers.arxiv_2407_17686.disjointnessSeq`,
  `Papers.arxiv_2407_17686.mem_matchIndices_disjointnessSeq_iff`,
  `Papers.arxiv_2407_17686.matchIndices_disjointnessSeq_nonempty`,
  `Papers.arxiv_2407_17686.condKGram_disjointnessSeq_one`,
  `Papers.arxiv_2407_17686.exists_protocol_of_pBitsOneLayerTransformer`,
  `Papers.arxiv_2407_17686.exists_protocol_of_signedOneLayerTransformer`,
  `Papers.arxiv_2407_17686.exists_protocol_of_codebookOneLayerTransformer`,
  `Papers.arxiv_2407_17686.exists_protocol_of_floatOneLayerTransformer`,
  `Papers.arxiv_2407_17686.exists_protocol_of_quantizedOneLayerTransformer`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `appendix.tex:673-675`: `theorem_yao_lb`, `theorem_yao_lb_nonempty`.
- `constant-depth.tex:193-199` and `appendix.tex:679-722`: `disjointnessSeq`,
  `condKGram_disjointnessSeq_one`, and the `exists_protocol_of_*` protocol reductions.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Yao's Set-Disjointness Communication Lower Bound -/

/-- Yao's deterministic communication complexity lower bound: any `c`-bit deterministic two-party
interactive protocol computing `CommunicationComplexity.setDisjointness n` requires at least `n`
bits of communication. -/
theorem theorem_yao_lb {n c : ℕ}
    {P : CommunicationComplexity.InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool c}
    (hP : P.Computes (CommunicationComplexity.setDisjointness n)) :
    n ≤ c :=
  P.le_of_computes_setDisjointness hP

/-- Nonempty-input strengthening of Yao's set-disjointness lower bound: when Alice's input is
restricted to nonempty indicator vectors `{a : Fin n → Bool // ∃ i, a i = true}`, any `c`-bit
deterministic interactive protocol computing `CommunicationComplexity.setDisjointness n` still
satisfies `n ≤ c`. -/
theorem theorem_yao_lb_nonempty {n c : ℕ}
    {P : CommunicationComplexity.InteractiveProtocol
      {a : Fin n → Bool // ∃ i, a i = true} (Fin n → Bool) Bool c}
    (hP : P.Computes (fun p ↦ CommunicationComplexity.setDisjointness n (p.1.1, p.2))) :
    n ≤ c :=
  P.le_of_computes_nonemptySetDisjointness hP

/-! ### Part 2: Repeating Motif Sequence and Conditional $k$-Gram Intersection Formula -/

private lemma block_idx_lt {k m T j r : ℕ} (hT : m * (k + 1) + k ≤ T) (hj : j < m)
    (hr : r < k + 1) :
    T - (m * (k + 1) + k) + j * (k + 1) + r < T := by
  have hmul : j * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) hj
  omega

/-- Repeating motif sequence in `Fin T → Fin 3` encoding two `m`-bit indicator strings
`a, b : Fin m → Bool` for order `k`:
- leading `pad = T - (m * (k + 1) + k)` positions equal `0`;
- each block `j : Fin m` of length `k + 1` consists of `k - 1` copies of `2`, followed by
  `if a j then 1 else 0`, followed by `if b j then 1 else 0`;
- the final length-`k` query suffix consists of `k - 1` copies of `2` followed by `1` at `T - 1`. -/
def disjointnessSeq (k m T : ℕ) (a b : Fin m → Bool) (t : Fin T) : Fin 3 :=
  if hpad : t.val < T - (m * (k + 1) + k) then 0
  else if hm : t.val < T - (m * (k + 1) + k) + m * (k + 1) then
    let off := t.val - (T - (m * (k + 1) + k))
    let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
    let r := off % (k + 1)
    if r < k - 1 then 2
    else if r = k - 1 then (if a j then 1 else 0)
    else (if b j then 1 else 0)
  else
    if t.val < T - 1 then 2 else 1

lemma disjointnessSeq_def (k m T : ℕ) (a b : Fin m → Bool) :
    disjointnessSeq k m T a b = fun t ↦
      if hpad : t.val < T - (m * (k + 1) + k) then 0
      else if hm : t.val < T - (m * (k + 1) + k) + m * (k + 1) then
        let off := t.val - (T - (m * (k + 1) + k))
        let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
        let r := off % (k + 1)
        if r < k - 1 then 2
        else if r = k - 1 then (if a j then 1 else 0)
        else (if b j then 1 else 0)
      else
        if t.val < T - 1 then 2 else 1 := by rfl

/-- Position `pad + j * (k + 1) + (k - 1)` holding Alice's bit `a j` in `disjointnessSeq`. -/
def aliceMotifIdx (k m T : ℕ) (hT : m * (k + 1) + k ≤ T) (hk : 1 ≤ k) (j : Fin m) : Fin T :=
  ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + (k - 1), block_idx_lt hT j.isLt (by omega)⟩

/-- Position `pad + j * (k + 1) + k` holding Bob's bit `b j` in `disjointnessSeq`. -/
def bobMotifIdx (k m T : ℕ) (hT : m * (k + 1) + k ≤ T) (j : Fin m) : Fin T :=
  ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + k, block_idx_lt hT j.isLt (by omega)⟩

private lemma bobMotifIdx_injective {k m T : ℕ} (hT : m * (k + 1) + k ≤ T) :
    Function.Injective (bobMotifIdx k m T hT) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  dsimp only [bobMotifIdx] at hval
  have hmul : j₁.val * (k + 1) = j₂.val * (k + 1) := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k + 1) hmul)

private lemma disjointnessSeq_last {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) :
    disjointnessSeq k m T a b ⟨T - 1, by omega⟩ = 1 := by
  dsimp only [disjointnessSeq]
  split_ifs <;> first | rfl | omega

private lemma disjointnessSeq_suffix_two {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) {u : ℕ} (hu1 : 1 ≤ u) (huk : u < k) :
    disjointnessSeq k m T a b ⟨T - 1 - u, by omega⟩ = 2 := by
  dsimp only [disjointnessSeq]
  split_ifs <;> first | rfl | omega

private lemma div_mod_block (k j r : ℕ) (hr : r < k + 1) :
    (j * (k + 1) + r) / (k + 1) = j ∧ (j * (k + 1) + r) % (k + 1) = r := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm j (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  · rw [Nat.mul_comm j (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma disjointnessSeq_block {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) {r : ℕ} (hr : r < k + 1) :
    disjointnessSeq k m T a b
      ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + r, block_idx_lt hT j.isLt hr⟩ =
      if r < k - 1 then 2
      else if r = k - 1 then (if a j then 1 else 0)
      else (if b j then 1 else 0) := by
  have hmul : j.val * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) j.isLt
  rcases div_mod_block k j.val r hr with ⟨hdiv, hmod⟩
  have h1 : ¬ (T - (m * (k + 1) + k) + j.val * (k + 1) + r < T - (m * (k + 1) + k)) := by omega
  have h2 : T - (m * (k + 1) + k) + j.val * (k + 1) + r <
      T - (m * (k + 1) + k) + m * (k + 1) := by omega
  have hoff : T - (m * (k + 1) + k) + j.val * (k + 1) + r - (T - (m * (k + 1) + k)) =
      j.val * (k + 1) + r := by omega
  dsimp only [disjointnessSeq]
  simp only [h1, h2, ↓reduceDIte, hoff, hdiv, hmod, Fin.eta]

private lemma disjointnessSeq_aliceMotifIdx {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) :
    disjointnessSeq k m T a b (aliceMotifIdx k m T hT hk j) = if a j then 1 else 0 := by
  rw [aliceMotifIdx, disjointnessSeq_block hT a b j (by omega : k - 1 < k + 1)]
  simp

private lemma disjointnessSeq_bobMotifIdx {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) :
    disjointnessSeq k m T a b (bobMotifIdx k m T hT j) = if b j then 1 else 0 := by
  rw [bobMotifIdx, disjointnessSeq_block hT a b j (by omega : k < k + 1)]
  have h1 : ¬ (k < k - 1) := by omega
  have h2 : k ≠ k - 1 := by omega
  simp [h1, h2]

private lemma eq_two_imp_block_lt {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) {t : Fin T}
    (ht_lt : t.val < T - k)
    (h2 : disjointnessSeq k m T a b t = 2) :
    T - (m * (k + 1) + k) ≤ t.val ∧
      (t.val - (T - (m * (k + 1) + k))) % (k + 1) < k - 1 := by
  have hpad_not : ¬ t.val < T - (m * (k + 1) + k) := by
    intro hlt
    dsimp only [disjointnessSeq] at h2
    simp only [hlt, ↓reduceDIte] at h2
    exact absurd h2 (by decide)
  have h_in_motif : t.val < T - (m * (k + 1) + k) + m * (k + 1) := by omega
  refine ⟨by omega, ?_⟩
  by_contra hrem
  dsimp only [disjointnessSeq] at h2
  simp only [hpad_not, h_in_motif, ↓reduceDIte, hrem, ↓reduceIte] at h2
  split_ifs at h2 <;> exact absurd h2 (by decide)

/-- Exact characterization of `matchIndices k` on `disjointnessSeq`: the causal matching positions
at `T - 1` are in bijection with `{j : Fin m | a j = true}` via `bobMotifIdx`. -/
theorem mem_matchIndices_disjointnessSeq_iff {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b : Fin m → Bool) (i : Fin T) :
    i ∈ matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩ ↔
      ∃ j : Fin m, a j = true ∧ i = bobMotifIdx k m T hT j := by
  constructor
  · intro hi
    rcases mem_matchIndices_iff.mp hi with ⟨hi_le, hhm⟩
    rcases historyMatches_iff.mp hhm with ⟨hki, _, hmatch⟩
    dsimp only at hi_le hmatch
    have h_ik_two : disjointnessSeq k m T a b ⟨i.val - k, by omega⟩ = 2 := by
      have hm1 := hmatch ⟨k - 1, by omega⟩
      dsimp only at hm1
      have hidx1 : (⟨i.val - (k - 1 + 1), by omega⟩ : Fin T) = ⟨i.val - k, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx1] at hm1
      exact hm1.trans (disjointnessSeq_suffix_two hT a b (by omega) (by omega))
    rcases eq_two_imp_block_lt hT a b (t := ⟨i.val - k, by omega⟩) (by dsimp only; omega)
      h_ik_two with ⟨hpad_le, hrem_lt⟩
    dsimp only at hpad_le hrem_lt
    have hoff_lt : i.val - k - (T - (m * (k + 1) + k)) < m * (k + 1) := by omega
    let j : Fin m :=
      ⟨(i.val - k - (T - (m * (k + 1) + k))) / (k + 1),
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff_lt⟩
    let r₀ := (i.val - k - (T - (m * (k + 1) + k))) % (k + 1)
    have hr₀_lt : r₀ < k - 1 := hrem_lt
    have hoff_eq : i.val - k - (T - (m * (k + 1) + k)) = j.val * (k + 1) + r₀ := by
      simpa [j, r₀, Nat.mul_comm] using
        (Nat.div_add_mod (i.val - k - (T - (m * (k + 1) + k))) (k + 1)).symm
    have hi_eq : i.val = T - (m * (k + 1) + k) + j.val * (k + 1) + r₀ + k := by omega
    have hr₀_zero : r₀ = 0 := by
      by_contra hr₀_ne
      have hm_r := hmatch ⟨r₀, by omega⟩
      dsimp only at hm_r
      have hrhs : disjointnessSeq k m T a b ⟨T - 1 - r₀, by omega⟩ = 2 :=
        disjointnessSeq_suffix_two hT a b (by omega) (by omega)
      have hlhs_idx : (⟨i.val - (r₀ + 1), by omega⟩ : Fin T) =
          aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [aliceMotifIdx]; omega
      rw [hlhs_idx, hrhs, disjointnessSeq_aliceMotifIdx (by omega) hT a b j] at hm_r
      by_cases haj : a j = true <;> simp [haj] at hm_r
    have hi_bob : i = bobMotifIdx k m T hT j := by
      ext; dsimp only [bobMotifIdx]; omega
    have ha_true : a j = true := by
      have hm0 := hmatch ⟨0, by omega⟩
      dsimp only at hm0
      have hlhs_idx : (⟨i.val - 1, by omega⟩ : Fin T) = aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [aliceMotifIdx]; omega
      rw [hlhs_idx, show (⟨T - 1 - 0, by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ by rfl,
        disjointnessSeq_aliceMotifIdx (by omega) hT a b j,
        disjointnessSeq_last (by omega) hT a b] at hm0
      by_cases haj : a j = true
      · exact haj
      · simp [haj] at hm0
    exact ⟨j, ha_true, hi_bob⟩
  · rintro ⟨j, haj, rfl⟩
    have hmul : j.val * (k + 1) + (k + 1) ≤ m * (k + 1) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) j.isLt
    rw [mem_matchIndices_iff]
    refine ⟨by dsimp only [bobMotifIdx]; omega, ?_⟩
    rw [historyMatches_iff]
    refine ⟨by dsimp only [bobMotifIdx]; omega, by dsimp only; omega, fun u ↦ ?_⟩
    by_cases hu0 : u.val = 0
    · have hlhs : (⟨(bobMotifIdx k m T hT j).val - (u.val + 1), by omega⟩ : Fin T) =
          aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [bobMotifIdx, aliceMotifIdx]; omega
      have hrhs : (⟨T - 1 - u.val, by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hlhs, hrhs, disjointnessSeq_aliceMotifIdx (by omega) hT a b j,
        disjointnessSeq_last (by omega) hT a b, haj]
      simp
    · have hu1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
      have hrhs : disjointnessSeq k m T a b ⟨T - 1 - u.val, by omega⟩ = 2 :=
        disjointnessSeq_suffix_two hT a b hu1 u.isLt
      have hlhs_eq : (⟨(bobMotifIdx k m T hT j).val - (u.val + 1), by omega⟩ : Fin T) =
          ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + (k - 1 - u.val),
            block_idx_lt hT j.isLt (by omega)⟩ := by
        ext; dsimp only [bobMotifIdx]; omega
      have hr_lt : k - 1 - u.val < k - 1 := by omega
      rw [show (⟨(T - 1) - u.val, _⟩ : Fin T) = ⟨T - 1 - u.val, by omega⟩ from rfl,
        hrhs, hlhs_eq, disjointnessSeq_block hT a b j (r := k - 1 - u.val) (by omega)]
      simp [hr_lt]

/-- Whenever `a` is nonempty (`∃ j, a j = true`), `matchIndices k` on `disjointnessSeq` at `T - 1`
is nonempty. -/
theorem matchIndices_disjointnessSeq_nonempty {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a : Fin m → Bool} (ha : ∃ j : Fin m, a j = true)
    (b : Fin m → Bool) :
    (matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩).Nonempty := by
  rcases ha with ⟨j, hj⟩
  exact ⟨bobMotifIdx k m T hT j,
    (mem_matchIndices_disjointnessSeq_iff hk hT a b _).mpr ⟨j, hj, rfl⟩⟩

/-- Empirical conditional $k$-gram probability of symbol `1` on `disjointnessSeq` equals
`|{j | a j = true ∧ b j = true}| / |{j | a j = true}|`. -/
theorem condKGram_disjointnessSeq_one {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b : Fin m → Bool) :
    condKGram k (disjointnessSeq k m T a b) 1 =
      ((Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card : ℝ) /
        ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) := by
  have hT_pos : 0 < T := by omega
  rw [condKGram_of_pos k hT_pos]
  let emb : Fin m ↪ Fin T := ⟨bobMotifIdx k m T hT, bobMotifIdx_injective hT⟩
  have hM_eq : matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩ =
      (Finset.univ.filter (fun j : Fin m ↦ a j = true)).map emb := by
    ext i
    simp only [mem_matchIndices_disjointnessSeq_iff hk hT a b i, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨j, hj, hi⟩ ↦ ⟨j, hj, hi.symm⟩, fun ⟨j, hj, hi⟩ ↦ ⟨j, hj, hi.symm⟩⟩
  have hN_eq : (matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩).filter
        (fun i ↦ disjointnessSeq k m T a b i = 1) =
      (Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).map emb := by
    ext i
    simp only [Finset.mem_filter, mem_matchIndices_disjointnessSeq_iff hk hT a b i,
      Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨j, haj, rfl⟩, hbi⟩
      rw [disjointnessSeq_bobMotifIdx (by omega) hT a b j] at hbi
      by_cases hbj : b j = true
      · exact ⟨j, ⟨haj, hbj⟩, rfl⟩
      · simp [hbj] at hbi
    · rintro ⟨j, ⟨haj, hbj⟩, rfl⟩
      refine ⟨⟨j, haj, rfl⟩, ?_⟩
      rw [disjointnessSeq_bobMotifIdx (by omega) hT a b j, hbj]
      simp
  rw [hN_eq, hM_eq, Finset.card_map, Finset.card_map]

private lemma condKGram_disjointnessSeq_eq_zero_of_false {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a b : Fin m → Bool}
    (hdisj : CommunicationComplexity.setDisjointness m (a, b) = false) :
    condKGram k (disjointnessSeq k m T a b) 1 = 0 := by
  rw [condKGram_disjointnessSeq_one hk hT a b]
  have hemp : Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ ⟨haj, hbj⟩
    have hbf := CommunicationComplexity.setDisjointness_eq_false_iff.mp hdisj j haj
    exact Bool.false_ne_true (hbf.symm.trans hbj)
  simp [hemp]

private lemma one_div_le_condKGram_disjointnessSeq_of_true {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a b : Fin m → Bool}
    (hinter : CommunicationComplexity.setDisjointness m (a, b) = true) :
    1 / (T : ℝ) ≤ condKGram k (disjointnessSeq k m T a b) 1 := by
  rw [condKGram_disjointnessSeq_one hk hT a b]
  rcases CommunicationComplexity.setDisjointness_eq_true_iff.mp hinter with ⟨j₀, hj₀⟩
  have hnum_pos : 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hden_pos : 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ a j = true)).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.1⟩⟩
  have hden_le_m : (Finset.univ.filter (fun j : Fin m ↦ a j = true)).card ≤ m :=
    (Finset.card_le_univ _).trans (by simp)
  have hm_le_mul : m ≤ m * (k + 1) := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ k + 1)
  have hm_lt_T : m < T := by omega
  have hden_pos_real : (0 : ℝ) < ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) :=
    by exact_mod_cast (show 0 < _ by omega)
  have hden_le_T : ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) ≤ (T : ℝ) :=
    by exact_mod_cast (hden_le_m.trans hm_lt_T.le)
  calc 1 / (T : ℝ)
      ≤ 1 / ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) :=
        one_div_le_one_div_of_le hden_pos_real hden_le_T
    _ ≤ ((Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card : ℝ) /
          ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos_real.le
        exact_mod_cast hnum_pos

/-! ### Part 4: Binary Word Encoding, Interactive Protocol Simulation, and Lower Bounds -/

private def encodeNatBits (p x : ℕ) : Fin p → Bool :=
  fun r ↦ x.testBit r.val

private def decodeNatBits (p : ℕ) (bits : Fin p → Bool) : ℕ :=
  ∑ r : Fin p, if bits r then 2 ^ r.val else 0

private lemma decodeNatBits_encodeNatBits {p x : ℕ} (hx : x < 2 ^ p) :
    decodeNatBits p (encodeNatBits p x) = x := by
  induction p generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp [decodeNatBits]
  | succ p ih =>
    rw [decodeNatBits, Fin.sum_univ_succ]
    have h0 : (if encodeNatBits (p + 1) x 0 then 2 ^ (0 : Fin (p + 1)).val else 0) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod <;>
        simp [encodeNatBits, Nat.testBit_zero, hmod]
    have hrest :
        (∑ i : Fin p,
          if encodeNatBits (p + 1) x i.succ then 2 ^ i.succ.val else 0) =
          2 * decodeNatBits p (encodeNatBits p (x / 2)) := by
      rw [decodeNatBits, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [encodeNatBits, Fin.val_succ, Nat.testBit_succ]
      by_cases hb : (x / 2).testBit i.val = true <;> simp [hb, pow_succ']
    have hdiv_lt : x / 2 < 2 ^ p := by
      rw [pow_succ'] at hx
      omega
    rw [h0, hrest, ih hdiv_lt]
    omega

private lemma partialTranscript_le {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y)
    {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ c) (i : Fin m₁) :
    P.partialTranscript x y m₂ hm₂ ⟨i.val, lt_of_lt_of_le i.isLt h₁₂⟩ =
      P.partialTranscript x y m₁ (h₁₂.trans hm₂) i := by
  induction m₂ with
  | zero =>
    have hm₁ : m₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst hm₁
    exact Fin.elim0 i
  | succ r ih =>
    by_cases heq : m₁ = r + 1
    · subst heq
      rfl
    · have hm₁r : m₁ ≤ r := by omega
      have hi_lt : i.val < r := lt_of_lt_of_le i.isLt hm₁r
      rw [P.partialTranscript_succ_lt x y r hm₂ hi_lt]
      exact ih hm₁r (Nat.le_of_succ_le hm₂)

private lemma transcript_apply_eq_stepBit {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y) (t : Fin c) :
    P.transcript x y t = P.stepBit x y t (P.partialTranscript x y t.val t.isLt.le) := by
  rw [CommunicationComplexity.InteractiveProtocol.transcript_eq]
  have h := partialTranscript_le P x y (m₁ := t.val + 1) (m₂ := c) t.isLt le_rfl
    ⟨t.val, Nat.lt_succ_self t.val⟩
  exact h.trans (P.partialTranscript_succ_self x y t.val t.isLt)

private lemma partialTranscript_eq_transcript {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y)
    {m : ℕ} (hm : m ≤ c) (s : Fin m) :
    P.partialTranscript x y m hm s =
      P.transcript x y ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ := by
  symm
  rw [CommunicationComplexity.InteractiveProtocol.transcript_eq]
  exact partialTranscript_le P x y hm le_rfl s

private lemma disjointnessSeq_eq_on_aliceSet {k m T : ℕ} (hk : 1 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b₁ b₂ : Fin m → Bool) {i : Fin T}
    (hi : i ∈ Finset.univ.image (aliceMotifIdx k m T hT hk)) :
    disjointnessSeq k m T a b₁ i = disjointnessSeq k m T a b₂ i := by
  rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
  rw [disjointnessSeq_aliceMotifIdx hk hT a b₁ j, disjointnessSeq_aliceMotifIdx hk hT a b₂ j]

private lemma disjointnessSeq_eq_off_aliceSet {k m T : ℕ} (hk : 1 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a₁ a₂ b : Fin m → Bool) {i : Fin T}
    (hi : i ∉ Finset.univ.image (aliceMotifIdx k m T hT hk)) :
    disjointnessSeq k m T a₁ b i = disjointnessSeq k m T a₂ b i := by
  dsimp only [disjointnessSeq]
  by_cases h1 : i.val < T - (m * (k + 1) + k)
  · simp [h1]
  · by_cases h2 : i.val < T - (m * (k + 1) + k) + m * (k + 1)
    · simp only [h1, h2, ↓reduceDIte]
      let off := i.val - (T - (m * (k + 1) + k))
      by_cases h3 : off % (k + 1) < k - 1
      · simp [off, h3]
      · by_cases h4 : off % (k + 1) = k - 1
        · exfalso
          let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
          have hoff_eq : off = j.val * (k + 1) + (k - 1) := by
            have hdiv := (Nat.div_add_mod off (k + 1)).symm
            rw [h4, Nat.mul_comm (k + 1)] at hdiv
            exact hdiv
          have hi_eq : i = aliceMotifIdx k m T hT hk j := by
            ext; dsimp only [aliceMotifIdx]; omega
          exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hi_eq.symm⟩)
        · simp [off, h3, h4]
    · simp [h1, h2]

private lemma bit_idx_lt_pH {H p h r : ℕ} (hh : h < H) (hr : r < p) :
    h * p + r < p * H := by
  have hmul : h * p + p ≤ p * H := by
    calc h * p + p = (h + 1) * p := (Nat.succ_mul h p).symm
      _ ≤ H * p := Nat.mul_le_mul_right p hh
      _ = p * H := Nat.mul_comm H p
  omega

private lemma bit_idx_lt_dp {d p coord r : ℕ} (hc : coord < d) (hr : r < p) :
    coord * p + r < d * p := by
  have hmul : coord * p + p ≤ d * p := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right p hc
  omega

private lemma decodeNatBits_lt (p : ℕ) (bits : Fin p → Bool) : decodeNatBits p bits < 2 ^ p := by
  induction p with
  | zero => simp [decodeNatBits]
  | succ p ih =>
    rw [decodeNatBits, Fin.sum_univ_succ, pow_succ']
    have h0 : (if bits 0 then 2 ^ (0 : Fin (p + 1)).val else 0) ≤ 1 := by
      split_ifs <;> simp
    have hrest : (∑ i : Fin p, if bits i.succ then 2 ^ i.succ.val else 0) =
        2 * decodeNatBits p (fun i ↦ bits i.succ) := by
      rw [decodeNatBits, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hb : bits i.succ <;> simp [hb, pow_succ']
    have hlt := ih (fun i ↦ bits i.succ)
    omega

private lemma exists_protocol_of_pBit_stages {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (alice1 : (Fin m → Bool) → Fin H → Fin (2 ^ p))
    (bobMerge1 : (Fin m → Bool) → Fin H → Fin (2 ^ p) → Fin (2 ^ p))
    (total1 : (Fin m → Bool) → (Fin m → Bool) → Fin H → Fin (2 ^ p))
    (alice2 : (Fin m → Bool) → (Fin H → Fin (2 ^ p)) → Fin d → Fin (2 ^ p))
    (bobPred : (Fin m → Bool) → (Fin H → Fin (2 ^ p)) → (Fin d → Fin (2 ^ p)) → ℝ)
    (predict : (Fin T → Fin 3) → Fin 3 → ℝ)
    (hMerge1 : ∀ a b : Fin m → Bool, (∃ j, a j = true) → ∀ h : Fin H,
      bobMerge1 b h (alice1 a h) = total1 a b h)
    (hPred : ∀ a b : Fin m → Bool, (∃ j, a j = true) →
      bobPred b (total1 a b) (alice2 a (total1 a b)) = predict (disjointnessSeq k m T a b) 1)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  classical
  have hT_pos : 0 < T := by omega
  have h2pH : 2 * p * H = 2 * (p * H) := Nat.mul_assoc 2 p H
  have hpH_comm : H * p = p * H := Nat.mul_comm H p
  let c := 2 * p * H + d * p + 1
  let aliceSpeaksFn (t : Fin c) : Bool :=
    decide (t.val < p * H ∨ (2 * p * H ≤ t.val ∧ t.val < 2 * p * H + d * p))
  let aliceBitFn (t : Fin c) (aSub : {a : Fin m → Bool // ∃ i, a i = true})
      (hist : Fin t.val → Bool) : Bool :=
    if ht1 : t.val < p * H then
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht1
      let h : Fin H := ⟨t.val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      encodeNatBits p (alice1 aSub.1 h).val ⟨t.val % p, Nat.mod_lt _ hp⟩
    else if ht3 : 2 * p * H ≤ t.val ∧ t.val < 2 * p * H + d * p then
      let v := t.val - 2 * p * H
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht3
      let coord : Fin d := ⟨v / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      let Z : Fin H → Fin (2 ^ p) := fun h ↦
        ⟨decodeNatBits p (fun r ↦ hist ⟨p * H + h.val * p + r.val, by
          have hbnd := bit_idx_lt_pH h.isLt r.isLt; omega⟩),
          decodeNatBits_lt p _⟩
      encodeNatBits p (alice2 aSub.1 Z coord).val ⟨v % p, Nat.mod_lt _ hp⟩
    else false
  let bobBitFn (t : Fin c) (b : Fin m → Bool) (hist : Fin t.val → Bool) : Bool :=
    if ht2 : p * H ≤ t.val ∧ t.val < 2 * p * H then
      let u := t.val - p * H
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht2
      let h : Fin H := ⟨u / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      let aWord : Fin (2 ^ p) :=
        ⟨decodeNatBits p (fun r ↦ hist ⟨h.val * p + r.val, by
          have hbnd := bit_idx_lt_pH h.isLt r.isLt; omega⟩),
          decodeNatBits_lt p _⟩
      encodeNatBits p (bobMerge1 b h aWord).val ⟨u % p, Nat.mod_lt _ hp⟩
    else if ht4 : t.val = 2 * p * H + d * p then
      let Z : Fin H → Fin (2 ^ p) := fun h ↦
        ⟨decodeNatBits p (fun r ↦ hist ⟨p * H + h.val * p + r.val, by
          have hbnd := bit_idx_lt_pH h.isLt r.isLt; omega⟩),
          decodeNatBits_lt p _⟩
      let A2 : Fin d → Fin (2 ^ p) := fun coord ↦
        ⟨decodeNatBits p (fun r ↦ hist ⟨2 * p * H + coord.val * p + r.val, by
          have hbnd := bit_idx_lt_dp coord.isLt r.isLt; omega⟩),
          decodeNatBits_lt p _⟩
      decide (1 / (2 * (T : ℝ)) < bobPred b Z A2)
    else false
  let P : CommunicationComplexity.InteractiveProtocol
      {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool c :=
    { aliceSpeaks := aliceSpeaksFn
      aliceBit := aliceBitFn
      bobBit := bobBitFn
      out := fun τ ↦ τ ⟨2 * p * H + d * p, Nat.lt_succ_self _⟩ }
  refine ⟨P, fun aSub b ↦ ?_⟩
  let a := aSub.1
  let seq := disjointnessSeq k m T a b
  have hphase1 : ∀ (h : Fin H) (r : Fin p),
      P.transcript aSub b ⟨h.val * p + r.val, by
        have hbnd := bit_idx_lt_pH h.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (alice1 a h).val r := by
    intro h r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    let tVal := h.val * p + r.val
    have ht1 : tVal < p * H := bit_idx_lt_pH h.isLt r.isLt
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = true := decide_eq_true (Or.inl ht1)
    rw [hsp]
    change aliceBitFn ⟨tVal, ht_lt_c⟩ aSub (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [aliceBitFn]
    simp only [ht1, ↓reduceDIte]
    rcases div_mod_block (p - 1) h.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hh_eq : (⟨tVal / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin H) = h := by
      ext; simp [tVal, hdiv]
    have hr_eq : (⟨tVal % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by
      ext; simp [tVal, hmod]
    simp only [hh_eq, hr_eq]
    rfl
  have hphase2 : ∀ (h : Fin H) (r : Fin p),
      P.transcript aSub b ⟨p * H + h.val * p + r.val, by
        have hbnd := bit_idx_lt_pH h.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (total1 a b h).val r := by
    intro h r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    have hbnd := bit_idx_lt_pH h.isLt r.isLt
    let tVal := p * H + h.val * p + r.val
    have ht2 : p * H ≤ tVal ∧ tVal < 2 * p * H :=
      ⟨by dsimp only [tVal]; omega, by dsimp only [tVal]; omega⟩
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = false := by
      dsimp only [P, aliceSpeaksFn]; rw [decide_eq_false_iff_not]; dsimp only [tVal]; omega
    rw [hsp]
    change bobBitFn ⟨tVal, ht_lt_c⟩ b (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [bobBitFn]
    simp only [ht2, and_self, ↓reduceDIte]
    have hu : tVal - p * H = h.val * p + r.val := by dsimp only [tVal]; omega
    rcases div_mod_block (p - 1) h.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hh_eq : (⟨(tVal - p * H) / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin H) = h :=
      by ext; simp [hu, hdiv]
    have hr_eq : (⟨(tVal - p * H) % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by ext; simp [hu, hmod]
    simp only [hh_eq, hr_eq]
    have hhist : (fun r' : Fin p ↦
        P.partialTranscript aSub b tVal ht_lt_c.le ⟨(tVal - p * H) / p * p + r'.val, by
          have := bit_idx_lt_pH ((Nat.div_lt_iff_lt_mul hp).mpr (by omega) : (tVal - p * H) / p < H)
            r'.isLt
          omega⟩) =
        encodeNatBits p (alice1 a h).val := by
      ext r'
      rw [partialTranscript_eq_transcript]
      convert hphase1 h r' using 2
      ext
      simp [hu, hdiv]
    have haWord : (⟨decodeNatBits p (fun r' : Fin p ↦
        P.partialTranscript aSub b tVal ht_lt_c.le ⟨(tVal - p * H) / p * p + r'.val, by
          have := bit_idx_lt_pH ((Nat.div_lt_iff_lt_mul hp).mpr (by omega) : (tVal - p * H) / p < H)
            r'.isLt
          omega⟩), decodeNatBits_lt p _⟩ : Fin (2 ^ p)) = alice1 a h := by
      ext; dsimp only
      rw [hhist, decodeNatBits_encodeNatBits (alice1 a h).isLt]
    rw [haWord, hMerge1 a b aSub.2 h]
  have hphase3 : ∀ (coord : Fin d) (r : Fin p),
      P.transcript aSub b ⟨2 * p * H + coord.val * p + r.val, by
        have hbnd := bit_idx_lt_dp coord.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (alice2 a (total1 a b) coord).val r := by
    intro coord r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    have hbnd := bit_idx_lt_dp coord.isLt r.isLt
    let tVal := 2 * p * H + coord.val * p + r.val
    have ht1_not : ¬ tVal < p * H := by dsimp only [tVal]; omega
    have ht3 : 2 * p * H ≤ tVal ∧ tVal < 2 * p * H + d * p :=
      ⟨by dsimp only [tVal]; omega, by dsimp only [tVal]; omega⟩
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = true := decide_eq_true (Or.inr ht3)
    rw [hsp]
    change aliceBitFn ⟨tVal, ht_lt_c⟩ aSub (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [aliceBitFn]
    simp only [ht1_not, ht3, and_self, ↓reduceDIte]
    have hv : tVal - 2 * p * H = coord.val * p + r.val := by dsimp only [tVal]; omega
    rcases div_mod_block (p - 1) coord.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hcoord_eq :
        (⟨(tVal - 2 * p * H) / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin d) = coord := by
      ext; simp [hv, hdiv]
    have hr_eq : (⟨(tVal - 2 * p * H) % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by
      ext; simp [hv, hmod]
    simp only [hcoord_eq, hr_eq]
    have hZ_eq : (fun h : Fin H ↦
        (⟨decodeNatBits p (fun r' : Fin p ↦
          P.partialTranscript aSub b tVal ht_lt_c.le ⟨p * H + h.val * p + r'.val, by
            have := bit_idx_lt_pH h.isLt r'.isLt; dsimp only [tVal]; omega⟩),
          decodeNatBits_lt p _⟩ : Fin (2 ^ p))) = total1 a b := by
      ext h; dsimp only
      have hbits : (fun r' : Fin p ↦
          P.partialTranscript aSub b tVal ht_lt_c.le ⟨p * H + h.val * p + r'.val, by
            have := bit_idx_lt_pH h.isLt r'.isLt; dsimp only [tVal]; omega⟩) =
          encodeNatBits p (total1 a b h).val := by
        ext r'
        rw [partialTranscript_eq_transcript, hphase2 h r']
      rw [hbits, decodeNatBits_encodeNatBits (total1 a b h).isLt]
    rw [hZ_eq]
  let tFinal : Fin c := ⟨2 * p * H + d * p, Nat.lt_succ_self _⟩
  change P.transcript aSub b tFinal = CommunicationComplexity.setDisjointness m (a, b)
  rw [transcript_apply_eq_stepBit P aSub b tFinal,
    CommunicationComplexity.InteractiveProtocol.stepBit_eq]
  have hsp_final : P.aliceSpeaks tFinal = false := by
    dsimp only [P, aliceSpeaksFn, tFinal]; rw [decide_eq_false_iff_not]; omega
  rw [hsp_final]
  change bobBitFn tFinal b (P.partialTranscript aSub b tFinal.val tFinal.isLt.le) = _
  dsimp only [bobBitFn, tFinal]
  have ht2_not : ¬ (p * H ≤ 2 * p * H + d * p ∧ 2 * p * H + d * p < 2 * p * H) := by omega
  simp only [ht2_not, ↓reduceDIte]
  have hZ_final : (fun h : Fin H ↦
      (⟨decodeNatBits p (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨p * H + h.val * p + r'.val, by have := bit_idx_lt_pH h.isLt r'.isLt; omega⟩),
        decodeNatBits_lt p _⟩ : Fin (2 ^ p))) = total1 a b := by
    ext h; dsimp only
    have hbits : (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨p * H + h.val * p + r'.val, by have := bit_idx_lt_pH h.isLt r'.isLt; omega⟩) =
        encodeNatBits p (total1 a b h).val := by
      ext r'
      rw [partialTranscript_eq_transcript, hphase2 h r']
    rw [hbits, decodeNatBits_encodeNatBits (total1 a b h).isLt]
  rw [hZ_final]
  have hA2_final : (fun coord : Fin d ↦
      (⟨decodeNatBits p (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨2 * p * H + coord.val * p + r'.val, by
            have := bit_idx_lt_dp coord.isLt r'.isLt; omega⟩),
        decodeNatBits_lt p _⟩ : Fin (2 ^ p))) = alice2 a (total1 a b) := by
    ext coord; dsimp only
    have hbits : (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨2 * p * H + coord.val * p + r'.val, by
            have := bit_idx_lt_dp coord.isLt r'.isLt; omega⟩) =
        encodeNatBits p (alice2 a (total1 a b) coord).val := by
      ext r'
      rw [partialTranscript_eq_transcript, hphase3 coord r']
    rw [hbits, decodeNatBits_encodeNatBits (alice2 a (total1 a b) coord).isLt]
  rw [hA2_final, hPred a b aSub.2]
  have hne : (matchIndices k seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩).Nonempty :=
    matchIndices_disjointnessSeq_nonempty hk hT aSub.2 b
  have herr := hApprox seq hne 1
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  cases hdisj : CommunicationComplexity.setDisjointness m (a, b)
  · rw [condKGram_disjointnessSeq_eq_zero_of_false hk hT hdisj, sub_zero] at herr
    have hpred_le : predict seq 1 ≤ 1 / (3 * (T : ℝ)) := (abs_le.mp herr).2
    have hthresh : ¬ (1 / (2 * (T : ℝ)) < predict seq 1) := by
      have hgap : 1 / (3 * (T : ℝ)) < 1 / (2 * (T : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    exact decide_eq_false hthresh
  · have hge : 1 / (T : ℝ) ≤ condKGram k seq 1 :=
      one_div_le_condKGram_disjointnessSeq_of_true hk hT hdisj
    have hpred_ge : condKGram k seq 1 - 1 / (3 * (T : ℝ)) ≤ predict seq 1 := by
      linarith [(abs_le.mp herr).1]
    have hthresh : 1 / (2 * (T : ℝ)) < predict seq 1 := by
      have hcalc : 1 / (2 * (T : ℝ)) < 1 / (T : ℝ) - 1 / (3 * (T : ℝ)) := by
        have h1 : 1 / (T : ℝ) - 1 / (3 * (T : ℝ)) = 2 / (3 * (T : ℝ)) := by
          field_simp [hT_real_pos.ne']
          ring
        have h2 : 1 / (2 * (T : ℝ)) < 2 / (3 * (T : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      linarith
    exact decide_eq_true hthresh

/-- Deterministic interactive communication protocol simulation for general finite commutative
$p$-bit accumulators `PBitsOneLayerTransformer` (`Fintype.card (Z h) ≤ 2 ^ p`,
`Fintype.card (V a) ≤ 2 ^ p`), with no overflow restriction. -/
theorem exists_protocol_of_pBitsOneLayerTransformer {k m H d p T : ℕ}
    {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, Fintype (Z h)] [∀ h, AddCommMonoid (Z h)]
    [∀ a, Fintype (V a)] [∀ a, AddCommMonoid (V a)]
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (hZ : ∀ h : Fin H, Fintype.card (Z h) ≤ 2 ^ p)
    (hV : ∀ a : Fin d, Fintype.card (V a) ≤ 2 ^ p)
    (M : PBitsOneLayerTransformer 3 H d Z V)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hT_pos : 0 < T := by omega
  let aliceSet : Finset (Fin T) := Finset.univ.image (aliceMotifIdx k m T hT hk1)
  let bobSet : Finset (Fin T) := Finset.univ \ aliceSet
  let seqA (a : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T a (fun _ ↦ false)
  let seqB (b : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T (fun _ ↦ false) b
  let eZ (h : Fin H) : Z h ≃ Fin (Fintype.card (Z h)) := Fintype.equivFin (Z h)
  let eV (a : Fin d) : V a ≃ Fin (Fintype.card (V a)) := Fintype.equivFin (V a)
  let encZ (h : Fin H) (z : Z h) : Fin (2 ^ p) := Fin.castLE (hZ h) (eZ h z)
  let decZ (h : Fin H) (c : Fin (2 ^ p)) : Z h :=
    if hc : c.val < Fintype.card (Z h) then (eZ h).symm ⟨c.val, hc⟩ else 0
  let encV (coord : Fin d) (v : V coord) : Fin (2 ^ p) := Fin.castLE (hV coord) (eV coord v)
  let decV (coord : Fin d) (c : Fin (2 ^ p)) : V coord :=
    if hc : c.val < Fintype.card (V coord) then (eV coord).symm ⟨c.val, hc⟩ else 0
  have hdecZ : ∀ h z, decZ h (encZ h z) = z := fun h z ↦ by
    dsimp only [decZ, encZ]
    simp only [Fin.val_castLE, (eZ h z).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have hdecV : ∀ coord v, decV coord (encV coord v) = v := fun coord v ↦ by
    dsimp only [decV, encV]
    simp only [Fin.val_castLE, (eV coord v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  let alice1 (a : Fin m → Bool) (h : Fin H) : Fin (2 ^ p) :=
    encZ h (∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i)
  let bobMerge1 (b : Fin m → Bool) (h : Fin H) (cA : Fin (2 ^ p)) : Fin (2 ^ p) :=
    encZ h (decZ h cA + ∑ i ∈ bobSet, M.unnormWeight (seqB b) h i)
  let total1 (a b : Fin m → Bool) (h : Fin H) : Fin (2 ^ p) :=
    encZ h (M.partSum (disjointnessSeq k m T a b) h)
  let alice2 (a : Fin m → Bool) (cTot : Fin H → Fin (2 ^ p)) (coord : Fin d) : Fin (2 ^ p) :=
    encV coord (∑ i ∈ aliceSet, M.tokenValueQuant (seqA a) (fun h ↦ decZ h (cTot h)) i coord)
  let evalPost (accum : ∀ coord : Fin d, V coord) : ℝ :=
    let attn : Fin d → ℝ := fun coord ↦ M.dequantAttn coord (accum coord)
    let xTilde : Fin d → ℝ := M.emb 1 + attn
    let y : Fin d → ℝ :=
      M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
    let xOut : Fin d → ℝ := NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde
    M.outAct (M.outLinear.eval xOut) 1
  let bobPred (b : Fin m → Bool) (cTot : Fin H → Fin (2 ^ p)) (cA2 : Fin d → Fin (2 ^ p)) : ℝ :=
    evalPost (fun coord ↦
      decV coord (cA2 coord) +
        ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) (fun h ↦ decZ h (cTot h)) i coord)
  refine exists_protocol_of_pBit_stages hk hT alice1 bobMerge1 total1 alice2 bobPred M.predict
    ?_ ?_ hApprox
  · intro a b _ h
    let seq := disjointnessSeq k m T a b
    have hlast_A : seqA a ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT a _).trans (disjointnessSeq_last hk1 hT a b).symm
    have hlast_B : seqB b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT _ b).trans (disjointnessSeq_last hk1 hT a b).symm
    have ha_eq : ∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i =
        ∑ i ∈ aliceSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
    have hb_eq : ∑ i ∈ bobSet, M.unnormWeight (seqB b) h i =
        ∑ i ∈ bobSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i
          (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
    dsimp only [bobMerge1, alice1, total1]
    rw [hdecZ, ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _),
      ← PBitsOneLayerTransformer.partSum_apply]
  · intro a b _
    let seq := disjointnessSeq k m T a b
    have hlast_A : seqA a ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT a _).trans (disjointnessSeq_last hk1 hT a b).symm
    have hlast_B : seqB b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT _ b).trans (disjointnessSeq_last hk1 hT a b).symm
    have hZ_eq : (fun h ↦ decZ h (total1 a b h)) = M.partSum seq := by
      ext h; dsimp only [total1]; rw [hdecZ]
    have haccum : (fun coord ↦
        decV coord (alice2 a (total1 a b) coord) +
          ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) (fun h ↦ decZ h (total1 a b h)) i coord) =
        M.attnAccum seq := by
      ext coord
      dsimp only [alice2]
      rw [hdecV, hZ_eq]
      have ha_eq : ∑ i ∈ aliceSet, M.tokenValueQuant (seqA a) (M.partSum seq) i coord =
          ∑ i ∈ aliceSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
        Finset.sum_congr rfl fun i hi ↦
          M.tokenValueQuant_congr (M.partSum seq) i coord
            (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
      have hb_eq : ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) (M.partSum seq) i coord =
          ∑ i ∈ bobSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
        Finset.sum_congr rfl fun i hi ↦
          M.tokenValueQuant_congr (M.partSum seq) i coord
            (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
      rw [ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _),
        ← PBitsOneLayerTransformer.attnAccum_apply]
    dsimp only [bobPred]
    rw [haccum, PBitsOneLayerTransformer.predict_of_pos hT_pos,
      PBitsOneLayerTransformer.finalHidden_def]
    have hseq_last : disjointnessSeq k m T a b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ = 1 :=
      disjointnessSeq_last hk1 hT a b
    have hxt :
        (M.emb 1 + fun coord ↦ M.dequantAttn coord (M.attnAccum seq coord)) =
          M.emb (disjointnessSeq k m T a b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩) +
            M.attnVec seq := by
      rw [hseq_last]
      congr 1
      ext coord
      exact (PBitsOneLayerTransformer.attnVec_apply M seq coord).symm
    dsimp only [evalPost]
    rw [hxt]

/-- Deterministic interactive communication protocol simulation for signed two's-complement
$p$-bit modular $1$-layer transformers `SignedOneLayerTransformer 3 H d p` (no overflow
assumption). -/
theorem exists_protocol_of_signedOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : SignedOneLayerTransformer 3 H d p)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  have : NeZero (2 ^ p) := ⟨pow_ne_zero p (by decide)⟩
  have hZ : ∀ _ : Fin H, Fintype.card (ZMod (2 ^ p)) ≤ 2 ^ p := fun _ ↦ (ZMod.card (2 ^ p)).le
  have hV : ∀ _ : Fin d, Fintype.card (ZMod (2 ^ p)) ≤ 2 ^ p := fun _ ↦ (ZMod.card (2 ^ p)).le
  have hApprox' : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.toPBits.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ)) := by
    simpa only [SignedOneLayerTransformer.predict_eq_toPBits] using hApprox
  exact exists_protocol_of_pBitsOneLayerTransformer hk hT hZ hV M.toPBits hApprox'

/-- Deterministic interactive communication protocol simulation for real-valued $p$-bit codebook
$1$-layer transformers `CodebookOneLayerTransformer 3 H d p` satisfying `M.FitsInCodebook T`. -/
theorem exists_protocol_of_codebookOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : CodebookOneLayerTransformer 3 H d p)
    (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hT_pos : 0 < T := by omega
  let aliceSet : Finset (Fin T) := Finset.univ.image (aliceMotifIdx k m T hT hk1)
  let bobSet : Finset (Fin T) := Finset.univ \ aliceSet
  let seqA (a : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T a (fun _ ↦ false)
  let seqB (b : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T (fun _ ↦ false) b
  let pickScore (h : Fin H) (x : ℝ) : Fin (2 ^ p) :=
    if hx : x ∈ Set.range (M.scoreCode h) then Classical.choose hx else 0
  let pickVal (coord : Fin d) (x : ℝ) : Fin (2 ^ p) :=
    if hx : x ∈ Set.range (M.valueCode coord) then Classical.choose hx else 0
  have hpickScore : ∀ h x, x ∈ Set.range (M.scoreCode h) → M.scoreCode h (pickScore h x) = x := by
    intro h x hx
    dsimp only [pickScore]
    simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec hx
  have hpickVal : ∀ coord x, x ∈ Set.range (M.valueCode coord) →
      M.valueCode coord (pickVal coord x) = x := by
    intro coord x hx
    dsimp only [pickVal]
    simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec hx
  let alice1 (a : Fin m → Bool) (h : Fin H) : Fin (2 ^ p) :=
    pickScore h (∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i)
  let bobMerge1 (b : Fin m → Bool) (h : Fin H) (cA : Fin (2 ^ p)) : Fin (2 ^ p) :=
    pickScore h (M.scoreCode h cA + ∑ i ∈ bobSet, M.unnormWeight (seqB b) h i)
  let total1 (a b : Fin m → Bool) (h : Fin H) : Fin (2 ^ p) :=
    pickScore h (M.partSum (disjointnessSeq k m T a b) h)
  let alice2 (a : Fin m → Bool) (cTot : Fin H → Fin (2 ^ p)) (coord : Fin d) : Fin (2 ^ p) :=
    pickVal coord (∑ i ∈ aliceSet,
      M.tokenValueQuant (seqA a) (fun h ↦ M.scoreCode h (cTot h)) i coord)
  let evalPost (accum : Fin d → ℝ) : ℝ :=
    let attn : Fin d → ℝ := fun coord ↦ M.valueZeroPt coord + M.valueScale * accum coord
    let xTilde : Fin d → ℝ := M.emb 1 + attn
    let y : Fin d → ℝ :=
      M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
    let xOut : Fin d → ℝ := NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde
    M.outAct (M.outLinear.eval xOut) 1
  let bobPred (b : Fin m → Bool) (cTot : Fin H → Fin (2 ^ p)) (cA2 : Fin d → Fin (2 ^ p)) : ℝ :=
    evalPost (fun coord ↦
      M.valueCode coord (cA2 coord) +
        ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) (fun h ↦ M.scoreCode h (cTot h)) i coord)
  refine exists_protocol_of_pBit_stages hk hT alice1 bobMerge1 total1 alice2 bobPred M.predict
    ?_ ?_ hApprox
  · intro a b _ h
    let seq := disjointnessSeq k m T a b
    have hlast_A : seqA a ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT a _).trans (disjointnessSeq_last hk1 hT a b).symm
    have hlast_B : seqB b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT _ b).trans (disjointnessSeq_last hk1 hT a b).symm
    have ha_eq : ∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i =
        ∑ i ∈ aliceSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
    have hb_eq : ∑ i ∈ bobSet, M.unnormWeight (seqB b) h i =
        ∑ i ∈ bobSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i
          (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
    have ha_mem : ∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i ∈ Set.range (M.scoreCode h) := by
      rw [ha_eq]
      exact ((CodebookOneLayerTransformer.fitsInCodebook_iff.mp hFit) seq aliceSet).1 h
    dsimp only [bobMerge1, alice1, total1]
    rw [hpickScore h _ ha_mem, ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _),
      ← CodebookOneLayerTransformer.partSum_apply]
  · intro a b _
    let seq := disjointnessSeq k m T a b
    have hlast_A : seqA a ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT a _).trans (disjointnessSeq_last hk1 hT a b).symm
    have hlast_B : seqB b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
        seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
      (disjointnessSeq_last hk1 hT _ b).trans (disjointnessSeq_last hk1 hT a b).symm
    have hZ_eq : (fun h ↦ M.scoreCode h (total1 a b h)) = M.partSum seq := by
      ext h; dsimp only [total1]
      exact hpickScore h _ (by
        rw [CodebookOneLayerTransformer.partSum_apply]
        exact ((CodebookOneLayerTransformer.fitsInCodebook_iff.mp hFit) seq Finset.univ).1 h)
    have haccum : (fun coord ↦
        M.valueCode coord (alice2 a (total1 a b) coord) +
          ∑ i ∈ bobSet,
            M.tokenValueQuant (seqB b) (fun h ↦ M.scoreCode h (total1 a b h)) i coord) =
        M.attnAccum seq := by
      ext coord
      dsimp only [alice2]
      rw [hZ_eq]
      have ha_eq : ∑ i ∈ aliceSet, M.tokenValueQuant (seqA a) (M.partSum seq) i coord =
          ∑ i ∈ aliceSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
        Finset.sum_congr rfl fun i hi ↦
          M.tokenValueQuant_congr (M.partSum seq) i coord
            (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
      have hb_eq : ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) (M.partSum seq) i coord =
          ∑ i ∈ bobSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
        Finset.sum_congr rfl fun i hi ↦
          M.tokenValueQuant_congr (M.partSum seq) i coord
            (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
      have ha_mem : ∑ i ∈ aliceSet, M.tokenValueQuant (seqA a) (M.partSum seq) i coord ∈
          Set.range (M.valueCode coord) := by
        rw [ha_eq]
        exact ((CodebookOneLayerTransformer.fitsInCodebook_iff.mp hFit) seq aliceSet).2 coord
      rw [hpickVal coord _ ha_mem, ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _),
        ← CodebookOneLayerTransformer.attnAccum_apply]
    dsimp only [bobPred]
    rw [haccum, CodebookOneLayerTransformer.predict_of_pos hT_pos,
      CodebookOneLayerTransformer.finalHidden_def]
    have hseq_last : disjointnessSeq k m T a b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ = 1 :=
      disjointnessSeq_last hk1 hT a b
    have hxt :
        (M.emb 1 + fun coord ↦ M.valueZeroPt coord + M.valueScale * M.attnAccum seq coord) =
          M.emb (disjointnessSeq k m T a b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩) +
            M.attnVec seq := by
      rw [hseq_last]
      congr 1
      ext coord
      exact (CodebookOneLayerTransformer.attnVec_apply M seq coord).symm
    dsimp only [evalPost]
    rw [hxt]

/-- Deterministic interactive communication protocol simulation for binary floating-point
$1$-layer transformers `FloatOneLayerTransformer 3 H d e m` with `1 + e + m ≤ p` satisfying
`M.FitsInFloat T`. -/
theorem exists_protocol_of_floatOneLayerTransformer {k mCtx H d e m p T : ℕ}
    (hk : 2 ≤ k) (hT : mCtx * (k + 1) + k ≤ T) (hp : 1 + e + m ≤ p)
    (M : FloatOneLayerTransformer 3 H d e m)
    (hFit : M.FitsInFloat T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin mCtx → Bool // ∃ i, a i = true} (Fin mCtx → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness mCtx (q.1.1, q.2)) := by
  have hApprox' : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |(M.toCodebook hp).predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ)) := by
    simpa only [FloatOneLayerTransformer.toCodebook_predict] using hApprox
  exact exists_protocol_of_codebookOneLayerTransformer hk hT (M.toCodebook hp)
    (M.toCodebook_fitsInCodebook hp hFit) hApprox'

/-- Deterministic interactive communication protocol simulation: any unsigned $p$-bit $1$-layer
transformer `M : QuantizedOneLayerTransformer 3 H d p` satisfying `M.FitsInPBits T` and
approximating `condKGram k` (`k ≥ 2`) on nonempty-denominator ternary sequences of length `T`
(`m * (k + 1) + k ≤ T`) within additive error `1 / (3 * T)` induces an explicit
`(2 * p * H + d * p + 1)`-bit deterministic interactive protocol computing
`CommunicationComplexity.setDisjointness m` on nonempty Alice subsets. -/
theorem exists_protocol_of_quantizedOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  have hApprox' : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.toCodebook.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ)) := by
    simpa only [QuantizedOneLayerTransformer.toCodebook_predict] using hApprox
  exact exists_protocol_of_codebookOneLayerTransformer hk hT M.toCodebook
    (M.toCodebook_fitsInCodebook hFit) hApprox'

end Papers.arxiv_2407_17686
