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
public import Papers.arxiv_2407_17686.Defs
public import Papers.arxiv_2407_17686.OneLayerProtocol

/-!
# Representation Lower Bounds for $p$-Bit $1$-Layer Transformers

This module establishes the unconditional size lower bounds against $p$-bit $1$-layer transformers
with layer normalization and ReLU feed-forward networks in `arXiv:2407.17686v1` under standard Lean
axioms, across arbitrary $p$-bit arithmetic formats, together with intended-domain non-vacuity
witnesses:

1. **General finite commutative $p$-bit accumulators (`theorem_lb_1layer_condKGram_nat`,
   `theorem_lb_1layer_condKGram`, `theorem_lb_1layer_nat`, `theorem_lb_1layer`)**: for any finite
   commutative $p$-bit accumulator types `Z h`, `V a` of cardinality `≤ 2 ^ p` (with no overflow
   restriction), combining Yao's deterministic set-disjointness lower bound
   (`theorem_yao_lb_nonempty`) with `exists_protocol_of_pBitsOneLayerTransformer` forces
   `(T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2` for every Markov order `k ≥ 2` on ternary
   sequences of length `T > 0`, specializing to `(T : ℝ) / 3 ≤ 2 * p * H + d * p + 2` at `k = 2`
   when `3 ∣ T`.
2. **Signed two's-complement modular arithmetic (`theorem_lb_1layer_signed*`)**: specialization to
   `SignedOneLayerTransformer 3 H d p` over `ZMod (2 ^ p)` with no overflow restriction.
3. **Real-valued $p$-bit codebooks (`theorem_lb_1layer_codebook*`)**: lower bounds for any
   `CodebookOneLayerTransformer 3 H d p` whose partial sums remain inside its $2^p$-element real
   codebooks (`FitsInCodebook T`).
4. **IEEE-style binary floating-point (`theorem_lb_1layer_float*`)**: specialization to
   `FloatOneLayerTransformer 3 H d e m` (`1 + e + m ≤ p`, `FitsInFloat T`).
5. **Unsigned fixed-point (`theorem_lb_1layer_unsigned*`)**: specialization to
   `QuantizedOneLayerTransformer 3 H d p` (`FitsInPBits T`).
6. **Intended-domain non-vacuity witnesses (`exists_quantizedOneLayerTransformer_fitsInPBits`,
   `exists_nonvacuous_theorem_lb_1layer`, `exists_nonvacuous_theorem_lb_1layer_signed`,
   `exists_nonvacuous_theorem_lb_1layer_pBits`, `exists_nonvacuous_theorem_lb_1layer_float`)**:
   explicit $4$-bit $1$-layer transformers over `Fin 3` at `T = 6` across unsigned fixed-point,
   signed modular `ZMod (2 ^ 4)`, general `PBitsOneLayerTransformer`, and IEEE-style `BitFloat 1 2`
   arithmetic with exact unregularized layer normalization (`lnEps = 0`, `lnGain = 1`,
   `lnBias = 0`), two-matrix ReLU feed-forward network, ReLU readout, and interior probability
   `condKGram 2 seq₀ 1 = 1 / 2`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `constant-depth.tex:193-199` and `appendix.tex:679-722`:
  `theorem_lb_1layer*`.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Size Lower Bounds Across $p$-Bit Arithmetic Formats -/

private lemma nat_lb_of_motif_le {k H d p T : ℕ} (hk : 2 ≤ k)
    (hMotif : ∀ m : ℕ, m * (k + 1) + k ≤ T → m ≤ 2 * p * H + d * p + 1) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 := by
  by_cases hsmall : T < k
  · have hdiv_le : (T + 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · push Not at hsmall
    let m := (T - k) / (k + 1)
    have hm_bound : m * (k + 1) + k ≤ T := by
      have hle : m * (k + 1) ≤ T - k := Nat.div_mul_le_self (T - k) (k + 1)
      omega
    have hm_le : m ≤ 2 * p * H + d * p + 1 := hMotif m hm_bound
    have hdiv_eq : (T + 1) / (k + 1) = m + 1 := by
      have hrew : T + 1 = (T - k) + (k + 1) := by omega
      rw [hrew, Nat.add_div_right _ (by omega : 0 < k + 1)]
    omega

private lemma real_lb_of_nat_lb {k H d p T : ℕ} (hk : 2 ≤ k) (hdvd : (k + 1) ∣ T)
    (hnat : (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : ((k + 1) * q + 1) / (k + 1) = q := by
    rw [Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega : 1 < k + 1), add_zero]
  rw [hdiv] at hnat
  have hq : (q : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) := by exact_mod_cast hnat
  have hT_div : (((k + 1) * q : ℕ) : ℝ) / (k + 1 : ℝ) = (q : ℝ) := by
    push_cast
    exact mul_div_cancel_left₀ (q : ℝ) (by positivity)
  linarith

private lemma motif_count_le_of_pBitsOneLayerTransformer {k m H d p T : ℕ}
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
    m ≤ 2 * p * H + d * p + 1 := by
  rcases exists_protocol_of_pBitsOneLayerTransformer hk hT hZ hV M hApprox with ⟨P, hP⟩
  exact theorem_yao_lb_nonempty hP

/-- Divisibility-free natural-number size lower bound for general finite commutative $p$-bit
$1$-layer transformers `PBitsOneLayerTransformer` representing `condKGram k` (`k ≥ 2`) with no
overflow restriction: approximating `condKGram k` on ternary sequences of length `T > 0` within
additive error `1 / (3 * T)` forces `(T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer_condKGram_nat {k H d p T : ℕ}
    {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, Fintype (Z h)] [∀ h, AddCommMonoid (Z h)]
    [∀ a, Fintype (V a)] [∀ a, AddCommMonoid (V a)]
    (hk : 2 ≤ k) (hT : 0 < T)
    (hZ : ∀ h : Fin H, Fintype.card (Z h) ≤ 2 ^ p)
    (hV : ∀ a : Fin d, Fintype.card (V a) ≤ 2 ^ p)
    (M : PBitsOneLayerTransformer 3 H d Z V)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 :=
  nat_lb_of_motif_le hk fun _ hm ↦
    motif_count_le_of_pBitsOneLayerTransformer hk hm hZ hV M hApprox

/-- Real-valued size lower bound for general finite commutative $p$-bit $1$-layer transformers
`PBitsOneLayerTransformer` representing `condKGram k` (`k ≥ 2`) when `(k + 1) ∣ T` with no
overflow restriction. -/
theorem theorem_lb_1layer_condKGram {k H d p T : ℕ}
    {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, Fintype (Z h)] [∀ h, AddCommMonoid (Z h)]
    [∀ a, Fintype (V a)] [∀ a, AddCommMonoid (V a)]
    (hk : 2 ≤ k) (hT : 0 < T) (hdvd : (k + 1) ∣ T)
    (hZ : ∀ h : Fin H, Fintype.card (Z h) ≤ 2 ^ p)
    (hV : ∀ a : Fin d, Fintype.card (V a) ≤ 2 ^ p)
    (M : PBitsOneLayerTransformer 3 H d Z V)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) :=
  real_lb_of_nat_lb hk hdvd (theorem_lb_1layer_condKGram_nat hk hT hZ hV M hApprox)

/-- Divisibility-free natural-number size lower bound for general finite commutative $p$-bit
$1$-layer transformers representing conditional trigrams (`condKGram 2`) on ternary sequences of
length `T > 0` with no overflow restriction. -/
theorem theorem_lb_1layer_nat {H d p T : ℕ}
    {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, Fintype (Z h)] [∀ h, AddCommMonoid (Z h)]
    [∀ a, Fintype (V a)] [∀ a, AddCommMonoid (V a)]
    (hT : 0 < T)
    (hZ : ∀ h : Fin H, Fintype.card (Z h) ≤ 2 ^ p)
    (hV : ∀ a : Fin d, Fintype.card (V a) ≤ 2 ^ p)
    (M : PBitsOneLayerTransformer 3 H d Z V)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_condKGram_nat (by norm_num : 2 ≤ 2) hT hZ hV M hApprox

/-- Unconditional size lower bound against general finite commutative $p$-bit $1$-layer
transformers with layer normalization and ReLU feed-forward networks (no overflow restriction):
if `3 ∣ T` (`T > 0`) and `M : PBitsOneLayerTransformer 3 H d Z V` has accumulator cardinalities
`≤ 2 ^ p` and approximates `condKGram 2` on ternary sequences within additive error `1 / (3 * T)`,
then `(T : ℝ) / 3 ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer {H d p T : ℕ}
    {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, Fintype (Z h)] [∀ h, AddCommMonoid (Z h)]
    [∀ a, Fintype (V a)] [∀ a, AddCommMonoid (V a)]
    (hT : 0 < T) (hdvd : 3 ∣ T)
    (hZ : ∀ h : Fin H, Fintype.card (Z h) ≤ 2 ^ p)
    (hV : ∀ a : Fin d, Fintype.card (V a) ≤ 2 ^ p)
    (M : PBitsOneLayerTransformer 3 H d Z V)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_condKGram (by norm_num : 2 ≤ 2) hT hdvd hZ hV M hApprox
  norm_num at h
  exact h

/-- Divisibility-free natural-number size lower bound for signed two's-complement $p$-bit
modular $1$-layer transformers `SignedOneLayerTransformer 3 H d p` (no overflow restriction). -/
theorem theorem_lb_1layer_signed_condKGram_nat {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (M : SignedOneLayerTransformer 3 H d p)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 := by
  have : NeZero (2 ^ p) := ⟨pow_ne_zero p (by decide)⟩
  refine theorem_lb_1layer_condKGram_nat hk hT (fun _ ↦ by rw [ZMod.card])
    (fun _ ↦ by rw [ZMod.card]) M.toPBits fun seq hne x ↦ ?_
  rw [← M.predict_eq_toPBits]
  exact hApprox seq hne x

/-- Real-valued size lower bound for signed two's-complement $p$-bit modular $1$-layer
transformers representing `condKGram k` (`k ≥ 2`) when `(k + 1) ∣ T`. -/
theorem theorem_lb_1layer_signed_condKGram {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hdvd : (k + 1) ∣ T) (M : SignedOneLayerTransformer 3 H d p)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) :=
  real_lb_of_nat_lb hk hdvd (theorem_lb_1layer_signed_condKGram_nat hk hT M hApprox)

/-- Divisibility-free natural-number size lower bound for signed two's-complement $p$-bit
modular $1$-layer transformers representing `condKGram 2`. -/
theorem theorem_lb_1layer_signed_nat {H d p T : ℕ} (hT : 0 < T)
    (M : SignedOneLayerTransformer 3 H d p)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_signed_condKGram_nat (by norm_num : 2 ≤ 2) hT M hApprox

/-- Unconditional size lower bound against signed two's-complement $p$-bit modular $1$-layer
transformers representing `condKGram 2` when `3 ∣ T` (`T > 0`). -/
theorem theorem_lb_1layer_signed {H d p T : ℕ} (hT : 0 < T) (hdvd : 3 ∣ T)
    (M : SignedOneLayerTransformer 3 H d p)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_signed_condKGram (by norm_num : 2 ≤ 2) hT hdvd M hApprox
  norm_num at h
  exact h

private lemma motif_count_le_of_codebookOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : CodebookOneLayerTransformer 3 H d p)
    (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    m ≤ 2 * p * H + d * p + 1 := by
  rcases exists_protocol_of_codebookOneLayerTransformer hk hT M hFit hApprox with ⟨P, hP⟩
  exact theorem_yao_lb_nonempty hP

/-- Divisibility-free natural-number size lower bound for real-valued $p$-bit codebook
$1$-layer transformers `CodebookOneLayerTransformer 3 H d p` satisfying `M.FitsInCodebook T`. -/
theorem theorem_lb_1layer_codebook_condKGram_nat {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (M : CodebookOneLayerTransformer 3 H d p) (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 :=
  nat_lb_of_motif_le hk fun _ hm ↦
    motif_count_le_of_codebookOneLayerTransformer hk hm M hFit hApprox

/-- Real-valued size lower bound for real-valued $p$-bit codebook $1$-layer transformers
representing `condKGram k` (`k ≥ 2`) when `(k + 1) ∣ T`. -/
theorem theorem_lb_1layer_codebook_condKGram {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hdvd : (k + 1) ∣ T) (M : CodebookOneLayerTransformer 3 H d p) (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) :=
  real_lb_of_nat_lb hk hdvd (theorem_lb_1layer_codebook_condKGram_nat hk hT M hFit hApprox)

/-- Divisibility-free natural-number size lower bound for real-valued $p$-bit codebook
$1$-layer transformers representing `condKGram 2`. -/
theorem theorem_lb_1layer_codebook_nat {H d p T : ℕ} (hT : 0 < T)
    (M : CodebookOneLayerTransformer 3 H d p) (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_codebook_condKGram_nat (by norm_num : 2 ≤ 2) hT M hFit hApprox

/-- Unconditional size lower bound against real-valued $p$-bit codebook $1$-layer transformers
representing `condKGram 2` when `3 ∣ T` (`T > 0`). -/
theorem theorem_lb_1layer_codebook {H d p T : ℕ} (hT : 0 < T) (hdvd : 3 ∣ T)
    (M : CodebookOneLayerTransformer 3 H d p) (hFit : M.FitsInCodebook T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_codebook_condKGram (by norm_num : 2 ≤ 2) hT hdvd M hFit hApprox
  norm_num at h
  exact h

/-- Divisibility-free natural-number size lower bound for IEEE-style binary floating-point
$1$-layer transformers `FloatOneLayerTransformer 3 H d e m` with `1 + e + m ≤ p` satisfying
`M.FitsInFloat T`. -/
theorem theorem_lb_1layer_float_condKGram_nat {k H d e m p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hp : 1 + e + m ≤ p) (M : FloatOneLayerTransformer 3 H d e m) (hFit : M.FitsInFloat T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 := by
  refine theorem_lb_1layer_codebook_condKGram_nat hk hT (M.toCodebook hp)
    (M.toCodebook_fitsInCodebook hp hFit) fun seq hne x ↦ ?_
  rw [M.toCodebook_predict hp]
  exact hApprox seq hne x

/-- Real-valued size lower bound for IEEE-style binary floating-point $1$-layer transformers
representing `condKGram k` (`k ≥ 2`) when `(k + 1) ∣ T`. -/
theorem theorem_lb_1layer_float_condKGram {k H d e m p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hdvd : (k + 1) ∣ T) (hp : 1 + e + m ≤ p)
    (M : FloatOneLayerTransformer 3 H d e m) (hFit : M.FitsInFloat T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) :=
  real_lb_of_nat_lb hk hdvd (theorem_lb_1layer_float_condKGram_nat hk hT hp M hFit hApprox)

/-- Divisibility-free natural-number size lower bound for IEEE-style binary floating-point
$1$-layer transformers representing `condKGram 2`. -/
theorem theorem_lb_1layer_float_nat {H d e m p T : ℕ} (hT : 0 < T) (hp : 1 + e + m ≤ p)
    (M : FloatOneLayerTransformer 3 H d e m) (hFit : M.FitsInFloat T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_float_condKGram_nat (by norm_num : 2 ≤ 2) hT hp M hFit hApprox

/-- Unconditional size lower bound against IEEE-style binary floating-point $1$-layer
transformers representing `condKGram 2` when `3 ∣ T` (`T > 0`). -/
theorem theorem_lb_1layer_float {H d e m p T : ℕ} (hT : 0 < T) (hdvd : 3 ∣ T)
    (hp : 1 + e + m ≤ p) (M : FloatOneLayerTransformer 3 H d e m) (hFit : M.FitsInFloat T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_float_condKGram (by norm_num : 2 ≤ 2) hT hdvd hp M hFit hApprox
  norm_num at h
  exact h

/-- Divisibility-free natural-number size lower bound for unsigned $p$-bit fixed-point
$1$-layer transformers `QuantizedOneLayerTransformer 3 H d p` satisfying `M.FitsInPBits T`. -/
theorem theorem_lb_1layer_unsigned_condKGram_nat {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (M : QuantizedOneLayerTransformer 3 H d p) (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 := by
  refine theorem_lb_1layer_codebook_condKGram_nat hk hT M.toCodebook
    (M.toCodebook_fitsInCodebook hFit) fun seq hne x ↦ ?_
  rw [M.toCodebook_predict]
  exact hApprox seq hne x

/-- Real-valued size lower bound for unsigned $p$-bit fixed-point $1$-layer transformers
representing `condKGram k` (`k ≥ 2`) when `(k + 1) ∣ T`. -/
theorem theorem_lb_1layer_unsigned_condKGram {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hdvd : (k + 1) ∣ T) (M : QuantizedOneLayerTransformer 3 H d p) (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) :=
  real_lb_of_nat_lb hk hdvd (theorem_lb_1layer_unsigned_condKGram_nat hk hT M hFit hApprox)

/-- Divisibility-free natural-number size lower bound for unsigned $p$-bit fixed-point
$1$-layer transformers representing `condKGram 2`. -/
theorem theorem_lb_1layer_unsigned_nat {H d p T : ℕ} (hT : 0 < T)
    (M : QuantizedOneLayerTransformer 3 H d p) (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_unsigned_condKGram_nat (by norm_num : 2 ≤ 2) hT M hFit hApprox

/-- Unconditional size lower bound against unsigned $p$-bit fixed-point $1$-layer transformers
with layer normalization and ReLU feed-forward networks representing `condKGram 2` when `3 ∣ T`
(`T > 0`). -/
theorem theorem_lb_1layer_unsigned {H d p T : ℕ} (hT : 0 < T) (hdvd : 3 ∣ T)
    (M : QuantizedOneLayerTransformer 3 H d p) (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_unsigned_condKGram (by norm_num : 2 ≤ 2) hT hdvd M hFit hApprox
  norm_num at h
  exact h

/-! ### Part 2: Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain non-vacuity witness on ternary sequences of length `T = 6`: an explicit $4$-bit
$1$-layer transformer `M : QuantizedOneLayerTransformer 3 1 3 4` (`H = 1`, `d = 3`, `p = 4`)
satisfies `M.FitsInPBits 6` and computes the exact empirical unigram distribution `condKGram 0` on
every `seq : Fin 6 → Fin 3`. -/
theorem exists_quantizedOneLayerTransformer_fitsInPBits :
    ∃ M : QuantizedOneLayerTransformer 3 1 3 4,
      M.FitsInPBits 6 ∧
        ∀ (seq : Fin 6 → Fin 3) (x : Fin 3),
          |M.predict seq x - condKGram 0 seq x| = 0 := by
  classical
  let hd : RelPosHead 3 :=
    { wQ := 0
      wK := 0
      wV := Matrix.of fun _ b ↦ if b = 0 then 1 else 0
      posK := 0
      posV := 0 }
  let M : QuantizedOneLayerTransformer 3 1 3 4 :=
    { emb := fun s a ↦ if a = 0 then (s.val : ℝ) else 0
      heads := fun _ ↦ hd
      wO := (AttnOnlyLayer.singleHead hd).wO
      quantScoreExp := fun _ _ ↦ ⟨1, by decide⟩
      quantValueCoord := fun a v ↦
        if a = 1 then (if |v - 1 / 6| < 1 / 12 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        else if a = 2 then (if |v - 2 / 6| < 1 / 12 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        else ⟨0, by decide⟩
      valueZeroPt := 0
      valueScale := 1 / 6
      lnGain := 0
      lnBias := 0
      lnEps := 1
      ffnW1 := 0
      ffnW2 := 0
      outLinear :=
        { weight := Matrix.of fun x b ↦
            if x = 0 then (if b = 1 ∨ b = 2 then -1 else 0)
            else if x = 1 then (if b = 1 then 1 else 0)
            else (if b = 2 then 1 else 0)
          bias := fun x ↦ if x = 0 then 1 else 0 }
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hpart : ∀ seq : Fin 6 → Fin 3, M.partSum seq 0 = 6 := fun seq ↦ by
    simp [M, QuantizedOneLayerTransformer.partSum_apply]
  have hwO : M.attnLayer.wOBlock 0 = 1 := by
    have hL : M.attnLayer = AttnOnlyLayer.singleHead hd := by
      ext <;> simp [QuantizedOneLayerTransformer.attnLayer_def, M, AttnOnlyLayer.heads_singleHead]
    rw [hL, AttnOnlyLayer.wOBlock_singleHead]
  have hval_in : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin 3),
      (∑ h : Fin 1,
        ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((6 - 1) - i.val)))) a) =
        ((seq i).val : ℝ) / 6 := by
    intro seq i a
    rw [Fin.sum_univ_one, hpart seq, hwO, Matrix.one_mulVec]
    simp [M, hd, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]
  have htok0 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 0 = 0 := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 0]
    simp [M]
  have htok1 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 1 = (if seq i = 1 then 1 else 0) := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 1]
    dsimp only [M]
    generalize seq i = s
    fin_cases s <;> norm_num
  have htok2 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 2 = (if seq i = 2 then 1 else 0) := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 2]
    dsimp only [M]
    generalize seq i = s
    fin_cases s <;> norm_num
  refine ⟨M, ?_, ?_⟩
  · rw [QuantizedOneLayerTransformer.fitsInPBits_iff]
    intro seq
    refine ⟨fun h ↦ ?_, fun a ↦ ?_⟩
    · rw [Fin.eq_zero h, hpart seq]
      decide
    · rcases (by fin_cases a <;> decide : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok0 seq]
        decide
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok1 seq]
        have hle : (∑ i : Fin 6, if seq i = 1 then 1 else 0) ≤ 6 := by
          simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            show (if seq i = 1 then 1 else 0) ≤ 1 by split_ifs <;> omega)
        omega
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok2 seq]
        have hle : (∑ i : Fin 6, if seq i = 2 then 1 else 0) ≤ 6 := by
          simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            show (if seq i = 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
        omega
  · intro seq x
    have hmatch_all : matchIndices 0 seq ⟨5, by decide⟩ = Finset.univ := by
      ext i
      simp only [mem_matchIndices_iff, historyMatches_iff, Finset.mem_univ, iff_true]
      exact ⟨by omega, by omega, by omega, fun j ↦ Fin.elim0 j⟩
    have hkgram : ∀ s : Fin 3,
        condKGram 0 seq s = (∑ i : Fin 6, if seq i = s then (1 : ℝ) else 0) / 6 := by
      intro s
      rw [condKGram_eq_sum_oneHotVec 0 (by decide : 0 < 6) seq s]
      simp only [show (⟨6 - 1, _⟩ : Fin 6) = ⟨5, by decide⟩ from rfl, hmatch_all, Finset.card_univ,
        Fintype.card_fin, Nat.cast_ofNat, oneHotVec_apply, eq_comm]
    have hsum1 : condKGram 0 seq 0 + condKGram 0 seq 1 + condKGram 0 seq 2 = 1 := by
      have h := sum_condKGram_eq_one (k := 0) (by decide : 0 < 6) (seq := seq)
        (by
          rw [show (⟨6 - 1, _⟩ : Fin 6) = ⟨5, by decide⟩ from rfl, hmatch_all]
          exact Finset.univ_nonempty)
      rw [Fin.sum_univ_three] at h
      exact h
    have haccum1 : (M.attnAccum seq 1 : ℝ) / 6 = condKGram 0 seq 1 := by
      rw [hkgram 1, QuantizedOneLayerTransformer.attnAccum_apply]
      simp_rw [htok1 seq]
      push_cast
      rfl
    have haccum2 : (M.attnAccum seq 2 : ℝ) / 6 = condKGram 0 seq 2 := by
      rw [hkgram 2, QuantizedOneLayerTransformer.attnAccum_apply]
      simp_rw [htok2 seq]
      push_cast
      rfl
    have hln : ∀ y : Fin 3 → ℝ, NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y = 0 :=
      fun y ↦ by ext a; simp [M, NeuralNetwork.layerNorm_apply]
    have hxOut : M.finalHidden (by decide : 0 < 6) seq =
        fun a ↦
          if a = 0 then ((seq ⟨5, by decide⟩).val : ℝ)
          else if a = 1 then condKGram 0 seq 1
          else condKGram 0 seq 2 := by
      ext a
      rw [QuantizedOneLayerTransformer.finalHidden_def]
      dsimp only
      rw [hln, zero_add, Pi.add_apply, QuantizedOneLayerTransformer.attnVec_apply]
      rcases (by fin_cases a <;> decide : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok0 seq]
        simp [M]
      · rw [← haccum1]
        simp [M, div_eq_inv_mul]
      · rw [← haccum2]
        simp [M, div_eq_inv_mul]
    have hlogit : M.outLinear.eval (M.finalHidden (by decide : 0 < 6) seq) x =
        condKGram 0 seq x := by
      rw [hxOut, NeuralNetwork.AffineLayer.eval_apply]
      dsimp only [M, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]
      rcases (by fin_cases x <;> decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
        · simp only [Matrix.of_apply, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
            show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide, or_true, true_or, or_self, ↓reduceIte]
          linarith
    rw [QuantizedOneLayerTransformer.predict_of_pos (by decide : 0 < 6),
      show M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu from rfl,
      NeuralNetwork.multidimAct_apply, hlogit,
      NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 0 seq x), sub_self, abs_zero]

/-! #### Shared `T = 6` Trigram Witness Core -/

private def trigramNPat : ℕ := Fintype.card (Fin 6 → Fin 3)

private noncomputable def trigramEPat : (Fin 6 → Fin 3) ≃ Fin trigramNPat :=
  Fintype.equivFin (Fin 6 → Fin 3)

private def trigramDim : ℕ := 31 + trigramNPat

private def slotIdx (t : Fin 6) (s : Fin 3) : Fin trigramDim :=
  ⟨5 + 3 * t.val + s.val, by dsimp [trigramDim]; omega⟩

private noncomputable def patIdx (pat : Fin 6 → Fin 3) : Fin trigramDim :=
  ⟨23 + (trigramEPat pat).val, by dsimp [trigramDim]; omega⟩

private def outPosIdx (x : Fin 3) : Fin trigramDim :=
  ⟨23 + trigramNPat + x.val, by dsimp [trigramDim]; omega⟩

private def outNegIdx (x : Fin 3) : Fin trigramDim :=
  ⟨26 + trigramNPat + x.val, by dsimp [trigramDim]; omega⟩

private def padPosIdx : Fin trigramDim :=
  ⟨29 + trigramNPat, by dsimp [trigramDim]; omega⟩

private def padNegIdx : Fin trigramDim :=
  ⟨30 + trigramNPat, by dsimp [trigramDim]; omega⟩

private noncomputable def trigramPadNorm (pat : Fin 6 → Fin 3) : ℝ :=
  Real.sqrt ((trigramDim : ℝ) / 2 - ∑ x : Fin 3, condKGram 2 pat x ^ 2)

private def trigramEmb (s : Fin 3) (a : Fin trigramDim) : ℝ :=
  if a.val = 1 then 1 else if a.val = 2 + s.val then 1 else 0

private def trigramHd (h : Fin 6) : RelPosHead trigramDim where
  wQ := Matrix.of fun a b ↦ if a.val = 0 ∧ b.val = 1 then 1 else 0
  wK := Matrix.of fun a b ↦ if a.val = 0 ∧ b.val = 0 then 1 else 0
  wV := Matrix.of fun a b ↦ if ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val then 1 else 0
  posK := fun r a ↦ if a.val = 0 ∧ r = 5 - h.val then 1 else 0
  posV := 0

private noncomputable def trigramFfnW1 : Matrix (Fin trigramDim) (Fin trigramDim) ℝ :=
  Matrix.of fun a b ↦
    if ha : 23 ≤ a.val ∧ a.val < 23 + trigramNPat then
      let pat := trigramEPat.symm ⟨a.val - 23, by omega⟩
      if b.val = 1 then (-5 : ℝ)
      else if ∃ t : Fin 6, b = slotIdx t (pat t) then 1
      else 0
    else 0

private noncomputable def trigramFfnW2 : Matrix (Fin trigramDim) (Fin trigramDim) ℝ :=
  Matrix.of fun a b ↦
    if hb : 23 ≤ b.val ∧ b.val < 23 + trigramNPat then
      let pat := trigramEPat.symm ⟨b.val - 23, by omega⟩
      if a = outPosIdx 0 then condKGram 2 pat 0
      else if a = outPosIdx 1 then condKGram 2 pat 1
      else if a = outPosIdx 2 then condKGram 2 pat 2
      else if a = outNegIdx 0 then -condKGram 2 pat 0
      else if a = outNegIdx 1 then -condKGram 2 pat 1
      else if a = outNegIdx 2 then -condKGram 2 pat 2
      else if a = padPosIdx then trigramPadNorm pat
      else if a = padNegIdx then -trigramPadNorm pat
      else 0
    else 0

private def trigramOutLinear : NeuralNetwork.AffineLayer trigramDim 3 where
  weight := Matrix.of fun x b ↦ if b = outPosIdx x then 1 else 0
  bias := 0

private lemma trigram_slotIdx_inj {t₁ t₂ : Fin 6} {s₁ s₂ : Fin 3} :
    slotIdx t₁ s₁ = slotIdx t₂ s₂ ↔ t₁ = t₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hs⟩ ↦ by rw [ht, hs]⟩
  have hv : 5 + 3 * t₁.val + s₁.val = 5 + 3 * t₂.val + s₂.val := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma trigram_score (seq : Fin 6 → Fin 3) (h i : Fin 6) :
    (trigramHd h).score (fun t ↦ trigramEmb (seq t)) ⟨5, by decide⟩ i =
      if i = h then 1 else 0 := by
  rw [RelPosHead.score_apply]
  have hq : (trigramHd h).wQ.mulVec (trigramEmb (seq ⟨5, by decide⟩)) =
      fun a ↦ if a.val = 0 then 1 else 0 := by
    ext a
    simp only [trigramHd, trigramEmb, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases ha : a.val = 0
    · simp only [ha, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨1, by dsimp [trigramDim]; omega⟩]
      · simp
      · intro b _ hb
        have hb1 : b.val ≠ 1 := fun h1 ↦ hb (Fin.ext h1)
        simp [hb1]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hk : (trigramHd h).wK.mulVec (trigramEmb (seq i) + (trigramHd h).posK (5 - i.val)) =
      fun a ↦ if a.val = 0 ∧ i = h then 1 else 0 := by
    ext a
    simp only [trigramHd, trigramEmb, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
    by_cases ha : a.val = 0
    · simp only [ha, true_and]
      rw [Finset.sum_eq_single ⟨0, by dsimp [trigramDim]; omega⟩]
      · have hi_iff : (5 - i.val = 5 - h.val) ↔ i = h :=
          ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by rw [heq]⟩
        have h02 : (0 : ℕ) ≠ 2 + (seq i).val := by omega
        simp [hi_iff, h02]
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
        simp [hb0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hk, hq, dotProduct]
  rw [Finset.sum_eq_single ⟨0, by dsimp [trigramDim]; omega⟩]
  · by_cases hih : i = h <;> simp [hih]
  · intro a _ ha
    have ha0 : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
    simp [ha0]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma trigram_wV (seq : Fin 6 → Fin 3) (h i : Fin 6) (a : Fin trigramDim) :
    ((trigramHd h).wV.mulVec (trigramEmb (seq i) + (trigramHd h).posV (5 - i.val))) a =
      if a = slotIdx h (seq i) then 1 else 0 := by
  simp only [trigramHd, trigramEmb, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero]
  by_cases ha : a = slotIdx h (seq i)
  · subst ha
    rw [Finset.sum_eq_single ⟨2 + (seq i).val, by dsimp [trigramDim]; omega⟩]
    · have hex : ∃ s : Fin 3, slotIdx h (seq i) = slotIdx h s ∧ 2 + (seq i).val = 2 + s.val :=
        ⟨seq i, rfl, rfl⟩
      have h21 : 2 + (seq i).val ≠ 1 := by omega
      simp only [hex, h21, ↓reduceIte, mul_one]
    · intro b _ hb
      by_cases hb1 : b.val = 1
      · have hno : ¬ ∃ s : Fin 3, slotIdx h (seq i) = slotIdx h s ∧ (1 : ℕ) = 2 + s.val := by
          rintro ⟨_, _, hs⟩; omega
        simp [hb1, hno]
      · have hb2 : b.val ≠ 2 + (seq i).val := fun h2 ↦ hb (Fin.ext h2)
        simp [hb1, hb2]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · have hzero : ∀ b : Fin trigramDim,
        (if ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val then (1 : ℝ) else 0) *
          (if b.val = 1 then 1 else if b.val = 2 + (seq i).val then 1 else 0) = 0 := by
      intro b
      by_cases hex : ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val
      · rcases hex with ⟨s, rfl, hb⟩
        have hs_ne : s ≠ seq i := fun hseq ↦ ha (by rw [hseq])
        have hb1 : b.val ≠ 1 := by omega
        have hb2 : b.val ≠ 2 + (seq i).val := fun h2 ↦ hs_ne (Fin.ext (by omega))
        simp [hb1, hb2]
      · simp [hex]
    simp [hzero, ha]

private lemma trigram_postAttn_eq (attnVec : (Fin 6 → Fin 3) → Fin trigramDim → ℝ)
    (hattn : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      attnVec seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0)
    (seq : Fin 6 → Fin 3) (x : Fin 3) :
    let xTilde := trigramEmb (seq ⟨5, by decide⟩) + attnVec seq
    let y := trigramFfnW2.mulVec
      (NeuralNetwork.multidimAct NeuralNetwork.relu (trigramFfnW1.mulVec xTilde))
    let xOut := NeuralNetwork.layerNorm 0 1 0 y + xTilde
    NeuralNetwork.multidimAct NeuralNetwork.relu (trigramOutLinear.eval xOut) x =
      condKGram 2 seq x := by
  classical
  intro xTilde y xOut
  have hxTilde1 : xTilde ⟨1, by dsimp [trigramDim]; omega⟩ = 1 := by
    have hno : ¬ ∃ i : Fin 6,
        (⟨1, by dsimp [trigramDim]; omega⟩ : Fin trigramDim) = slotIdx i (seq i) := by
      rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; dsimp [slotIdx] at hv; omega
    dsimp only [xTilde, Pi.add_apply]
    rw [hattn seq, trigramEmb]
    simp [hno]
  have hxTildeSlot : ∀ (t : Fin 6) (s : Fin 3),
      xTilde (slotIdx t s) = if seq t = s then 1 else 0 := by
    intro t s
    have hv1 : (slotIdx t s).val ≠ 1 := by dsimp [slotIdx]; omega
    have hv2 : (slotIdx t s).val ≠ 2 + (seq ⟨5, by decide⟩).val := by dsimp [slotIdx]; omega
    have hex_iff : (∃ i : Fin 6, slotIdx t s = slotIdx i (seq i)) ↔ seq t = s := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hts ↦ ⟨t, by rw [hts]⟩⟩
      rcases trigram_slotIdx_inj.mp hi with ⟨rfl, hs⟩; exact hs.symm
    dsimp only [xTilde, Pi.add_apply]
    rw [hattn seq, trigramEmb]
    simp only [hv1, hv2, hex_iff, ↓reduceIte, zero_add]
  have hact1 : ∀ a : Fin trigramDim,
      NeuralNetwork.multidimAct NeuralNetwork.relu (trigramFfnW1.mulVec xTilde) a =
        if a = patIdx seq then 1 else 0 := by
    intro a
    rw [NeuralNetwork.multidimAct_apply]
    by_cases ha : 23 ≤ a.val ∧ a.val < 23 + trigramNPat
    · let pat : Fin 6 → Fin 3 := trigramEPat.symm ⟨a.val - 23, by omega⟩
      have hpatIdx : a = patIdx seq ↔ pat = seq := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hv : a.val - 23 = (trigramEPat seq).val := by
            have := congrArg Fin.val h; dsimp [patIdx] at this; omega
          have hfin : (⟨a.val - 23, by omega⟩ : Fin trigramNPat) = trigramEPat seq := Fin.ext hv
          simpa [pat] using congrArg trigramEPat.symm hfin
        · subst h
          have he : (trigramEPat pat).val = a.val - 23 := by simp [pat]
          ext; dsimp [patIdx]; omega
      have hmul : (trigramFfnW1.mulVec xTilde) a =
          (-5 : ℝ) + ∑ t : Fin 6, if seq t = pat t then 1 else 0 := by
        simp only [trigramFfnW1, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, and_self,
          ↓reduceDIte]
        let Sset : Finset (Fin trigramDim) :=
          insert ⟨1, by dsimp [trigramDim]; omega⟩
            (Finset.univ.image fun t : Fin 6 ↦ slotIdx t (pat t))
        rw [← Finset.sum_subset (Finset.subset_univ Sset)]
        · have hnotMem : (⟨1, by dsimp [trigramDim]; omega⟩ : Fin trigramDim) ∉
              Finset.univ.image (fun t : Fin 6 ↦ slotIdx t (pat t)) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
            have hv := congrArg Fin.val ht; dsimp [slotIdx] at hv; omega
          rw [Finset.sum_insert hnotMem, hxTilde1]
          have hinj : Function.Injective (fun t : Fin 6 ↦ slotIdx t (pat t)) :=
            fun t₁ t₂ h ↦ (trigram_slotIdx_inj.mp h).1
          rw [Finset.sum_image fun t₁ _ t₂ _ h ↦ hinj h]
          simp only [mul_one]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hv1 : (slotIdx t (pat t)).val ≠ 1 := by dsimp [slotIdx]; omega
          have hex : ∃ u : Fin 6, slotIdx t (pat t) =
              slotIdx u (trigramEPat.symm ⟨a.val - 23, by omega⟩ u) := ⟨t, rfl⟩
          simp only [hv1, hex, ↓reduceIte, one_mul]
          exact hxTildeSlot t (pat t)
        · intro b _ hb
          have hb1 : b.val ≠ 1 := fun h1 ↦ hb (Finset.mem_insert.mpr (Or.inl (Fin.ext h1)))
          have hb2 : ¬ ∃ t : Fin 6,
              b = slotIdx t (trigramEPat.symm ⟨a.val - 23, by omega⟩ t) := by
            rintro ⟨t, rfl⟩
            exact hb (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
          simp only [hb1, hb2, ↓reduceIte, zero_mul]
      rw [hmul]
      simp only [hpatIdx]
      by_cases hp : pat = seq
      · subst hp; simp [NeuralNetwork.relu_def]; norm_num
      · simp only [hp, ↓reduceIte]
        have hne : ∃ t₀ : Fin 6, seq t₀ ≠ pat t₀ := by
          by_contra hall; push Not at hall; exact hp (funext fun t ↦ (hall t).symm)
        rcases hne with ⟨t₀, ht₀⟩
        have hsum_le : (∑ t : Fin 6, if seq t = pat t then (1 : ℝ) else 0) ≤ 5 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
          simp only [ht₀, ↓reduceIte, zero_add]
          calc (∑ t ∈ Finset.univ.erase t₀, if seq t = pat t then (1 : ℝ) else 0)
              ≤ ∑ _t ∈ Finset.univ.erase t₀, (1 : ℝ) :=
                Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
            _ = 5 := by simp
        exact NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
    · have hne : a ≠ patIdx seq := fun h ↦ ha (by subst h; dsimp [patIdx]; omega)
      have hmul0 : (trigramFfnW1.mulVec xTilde) a = 0 := by
        simp [trigramFfnW1, Matrix.mulVec, dotProduct, ha]
      rw [hmul0, NeuralNetwork.relu_zero]
      simp only [hne, ↓reduceIte]
  have hy_eq : ∀ a : Fin trigramDim,
      y a =
        if a = outPosIdx 0 then condKGram 2 seq 0
        else if a = outPosIdx 1 then condKGram 2 seq 1
        else if a = outPosIdx 2 then condKGram 2 seq 2
        else if a = outNegIdx 0 then -condKGram 2 seq 0
        else if a = outNegIdx 1 then -condKGram 2 seq 1
        else if a = outNegIdx 2 then -condKGram 2 seq 2
        else if a = padPosIdx then trigramPadNorm seq
        else if a = padNegIdx then -trigramPadNorm seq
        else 0 := by
    intro a
    dsimp only [y]
    simp_rw [Matrix.mulVec, dotProduct, hact1]
    rw [Finset.sum_eq_single (patIdx seq)]
    · have hb : 23 ≤ (patIdx seq).val ∧ (patIdx seq).val < 23 + trigramNPat := by
        dsimp [patIdx]; omega
      have hsymm : trigramEPat.symm ⟨(patIdx seq).val - 23, by omega⟩ = seq := by
        have hfin : (⟨(patIdx seq).val - 23, by omega⟩ : Fin trigramNPat) = trigramEPat seq := by
          ext; dsimp [patIdx]; omega
        rw [hfin, trigramEPat.symm_apply_apply]
      simp [trigramFfnW2, Matrix.of_apply, hb, hsymm]
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  let idxFn : Fin 8 → Fin trigramDim :=
    ![outPosIdx 0, outPosIdx 1, outPosIdx 2,
      outNegIdx 0, outNegIdx 1, outNegIdx 2, padPosIdx, padNegIdx]
  have hidx_inj : Function.Injective idxFn := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [idxFn, outPosIdx, outNegIdx, padPosIdx, padNegIdx] at hv ⊢ <;> omega
  have hi6 : idxFn 6 = padPosIdx := by simp [idxFn]
  have hi7 : idxFn 7 = padNegIdx := by simp [idxFn]
  have hy_off : ∀ a : Fin trigramDim, a ∉ Finset.univ.image idxFn → y a = 0 := by
    intro a ha
    have hne : ∀ k : Fin 8, a ≠ idxFn k := fun k hk ↦
      ha (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
    have hy_a : y a = _ := hy_eq a
    have h0 : a ≠ outPosIdx 0 := by simpa [idxFn] using hne 0
    have h1 : a ≠ outPosIdx 1 := by simpa [idxFn] using hne 1
    have h2 : a ≠ outPosIdx 2 := by simpa [idxFn] using hne 2
    have h3 : a ≠ outNegIdx 0 := by simpa [idxFn] using hne 3
    have h4 : a ≠ outNegIdx 1 := by simpa [idxFn] using hne 4
    have h5 : a ≠ outNegIdx 2 := by simpa [idxFn] using hne 5
    have h6 : a ≠ padPosIdx := by simpa [idxFn] using hne 6
    have h7 : a ≠ padNegIdx := by simpa [idxFn] using hne 7
    simp only [hy_a, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  have hy_idx : ∀ k : Fin 8,
      y (idxFn k) =
        if k = 0 then condKGram 2 seq 0
        else if k = 1 then condKGram 2 seq 1
        else if k = 2 then condKGram 2 seq 2
        else if k = 3 then -condKGram 2 seq 0
        else if k = 4 then -condKGram 2 seq 1
        else if k = 5 then -condKGram 2 seq 2
        else if k = 6 then trigramPadNorm seq
        else if k = 7 then -trigramPadNorm seq
        else 0 := fun k ↦ by
    have h : y (idxFn k) = _ := hy_eq (idxFn k)
    have hi0 : outPosIdx 0 = idxFn 0 := by simp [idxFn]
    have hi1 : outPosIdx 1 = idxFn 1 := by simp [idxFn]
    have hi2 : outPosIdx 2 = idxFn 2 := by simp [idxFn]
    have hi3 : outNegIdx 0 = idxFn 3 := by simp [idxFn]
    have hi4 : outNegIdx 1 = idxFn 4 := by simp [idxFn]
    have hi5 : outNegIdx 2 = idxFn 5 := by simp [idxFn]
    rw [hi0, hi1, hi2, hi3, hi4, hi5, ← hi6, ← hi7] at h
    simpa only [hidx_inj.eq_iff] using h
  have hmean : NeuralNetwork.coordMean y = 0 := by
    rw [NeuralNetwork.coordMean_def,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxFn))
        (fun a _ ha ↦ hy_off a ha),
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ hidx_inj h), Fin.sum_univ_eight]
    simp only [hy_idx, Fin.isValue, show (1 : Fin 8) ≠ 0 by decide,
      show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 2 by decide, show (4 : Fin 8) ≠ 0 by decide,
      show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 2 by decide,
      show (4 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 0 by decide,
      show (5 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 2 by decide,
      show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 4 by decide,
      show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide,
      show (6 : Fin 8) ≠ 2 by decide, show (6 : Fin 8) ≠ 3 by decide,
      show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
      show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 1 by decide,
      show (7 : Fin 8) ≠ 2 by decide, show (7 : Fin 8) ≠ 3 by decide,
      show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) ≠ 5 by decide,
      show (7 : Fin 8) ≠ 6 by decide, ↓reduceIte]
    ring
  have hd_pos : 0 < trigramDim := by dsimp [trigramDim]; omega
  have hpad_nonneg : 0 ≤ (trigramDim : ℝ) / 2 - ∑ z : Fin 3, condKGram 2 seq z ^ 2 := by
    have hle3 : ∑ z : Fin 3, condKGram 2 seq z ^ 2 ≤ 3 := by
      calc ∑ z : Fin 3, condKGram 2 seq z ^ 2
          ≤ ∑ _z : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ by
            have h0 := condKGram_nonneg 2 seq z
            have h1 := condKGram_le_one 2 seq z
            simpa [sq] using mul_le_mul h1 h1 h0 zero_le_one
        _ = 3 := by norm_num
    have hd6 : (6 : ℝ) ≤ (trigramDim : ℝ) := by
      exact_mod_cast (show 6 ≤ trigramDim by dsimp [trigramDim]; omega)
    linarith
  have hvar : NeuralNetwork.coordVar y = 1 := by
    rw [NeuralNetwork.coordVar_def, hmean]
    simp_rw [sub_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxFn))
      (fun a _ ha ↦ by rw [hy_off a ha]; norm_num),
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ hidx_inj h), Fin.sum_univ_eight]
    simp only [hy_idx, Fin.isValue, show (1 : Fin 8) ≠ 0 by decide,
      show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 2 by decide, show (4 : Fin 8) ≠ 0 by decide,
      show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 2 by decide,
      show (4 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 0 by decide,
      show (5 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 2 by decide,
      show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 4 by decide,
      show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide,
      show (6 : Fin 8) ≠ 2 by decide, show (6 : Fin 8) ≠ 3 by decide,
      show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
      show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 1 by decide,
      show (7 : Fin 8) ≠ 2 by decide, show (7 : Fin 8) ≠ 3 by decide,
      show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) ≠ 5 by decide,
      show (7 : Fin 8) ≠ 6 by decide, ↓reduceIte]
    have hsq : trigramPadNorm seq ^ 2 =
        (trigramDim : ℝ) / 2 - ∑ z : Fin 3, condKGram 2 seq z ^ 2 := Real.sq_sqrt hpad_nonneg
    rw [Fin.sum_univ_three] at hsq
    have hd_ne : (trigramDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hsum_d : condKGram 2 seq 0 ^ 2 + condKGram 2 seq 1 ^ 2 + condKGram 2 seq 2 ^ 2 +
        (-condKGram 2 seq 0) ^ 2 + (-condKGram 2 seq 1) ^ 2 + (-condKGram 2 seq 2) ^ 2 +
        trigramPadNorm seq ^ 2 + (-trigramPadNorm seq) ^ 2 = (trigramDim : ℝ) := by linarith
    rw [hsum_d, div_self hd_ne]
  have hln_pos : NeuralNetwork.layerNorm 0 1 0 y (outPosIdx x) = condKGram 2 seq x := by
    rw [NeuralNetwork.layerNorm_apply, hmean, hvar]
    have hy_out : y (outPosIdx x) = condKGram 2 seq x := by
      fin_cases x
      · simpa [idxFn] using hy_idx 0
      · simpa [idxFn] using hy_idx 1
      · simpa [idxFn] using hy_idx 2
    simp [hy_out]
  have hxTilde_out : xTilde (outPosIdx x) = 0 := by
    have hv1 : (outPosIdx x).val ≠ 1 := by dsimp [outPosIdx]; omega
    have hv2 : (outPosIdx x).val ≠ 2 + (seq ⟨5, by decide⟩).val := by dsimp [outPosIdx]; omega
    have hno : ¬ ∃ i : Fin 6, outPosIdx x = slotIdx i (seq i) := by
      rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; dsimp [outPosIdx, slotIdx] at hv; omega
    dsimp only [xTilde, Pi.add_apply]
    rw [hattn seq, trigramEmb]
    simp only [hv1, hv2, hno, ↓reduceIte, add_zero]
  have hxOut_pos : xOut (outPosIdx x) = condKGram 2 seq x := by
    change NeuralNetwork.layerNorm 0 1 0 y (outPosIdx x) + xTilde (outPosIdx x) = _
    rw [hln_pos, hxTilde_out, add_zero]
  have hlogit : trigramOutLinear.eval xOut x = condKGram 2 seq x := by
    change (Matrix.of fun x' b ↦ if b = outPosIdx x' then (1 : ℝ) else 0).mulVec xOut x +
        (0 : Fin 3 → ℝ) x = _
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single (outPosIdx x)]
    · simp [hxOut_pos]
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  rw [NeuralNetwork.multidimAct_apply, hlogit,
    NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 2 seq x)]

private lemma trigram_seq0 :
    ∃ seq₀ : Fin 6 → Fin 3,
      (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧ condKGram 2 seq₀ 1 = 1 / 2 := by
  let seq₀ : Fin 6 → Fin 3 := ![1, 1, 2, 1, 1, 1]
  have hM_eq : matchIndices 2 seq₀ ⟨5, by decide⟩ = ({2, 5} : Finset (Fin 6)) := by
    ext i; fin_cases i <;>
      simp [seq₀, mem_matchIndices_iff, historyMatches_iff, Fin.forall_fin_two]
  refine ⟨seq₀, ⟨2, by rw [hM_eq]; simp⟩, ?_⟩
  rw [condKGram_of_pos 2 (by decide) seq₀ 1]
  change (((matchIndices 2 seq₀ ⟨5, by decide⟩).filter (fun i ↦ seq₀ i = 1)).card : ℝ) /
    ((matchIndices 2 seq₀ ⟨5, by decide⟩).card : ℝ) = 1 / 2
  rw [hM_eq]
  have hf : (({2, 5} : Finset (Fin 6)).filter (fun i ↦ seq₀ i = 1)) = ({5} : Finset (Fin 6)) := by
    ext i; fin_cases i <;> simp [seq₀]
  rw [hf]
  norm_num

private lemma trigram_sum_slotIdx {M : Type*} [AddCommMonoid M] (c : M)
    (seq : Fin 6 → Fin 3) (a : Fin trigramDim) :
    (∑ i : Fin 6, if a = slotIdx i (seq i) then c else 0) =
      if ∃ i : Fin 6, a = slotIdx i (seq i) then c else 0 := by
  by_cases hex : ∃ i : Fin 6, a = slotIdx i (seq i)
  · rcases hex with ⟨i₀, rfl⟩
    have hex' : ∃ i : Fin 6, slotIdx i₀ (seq i₀) = slotIdx i (seq i) := ⟨i₀, rfl⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii
      have hne : slotIdx i₀ (seq i₀) ≠ slotIdx i (seq i) :=
        fun h ↦ hii (trigram_slotIdx_inj.mp h).1.symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_ne : a ≠ slotIdx i (seq i) := fun ha ↦ hex ⟨i, ha⟩
    simp only [hi_ne, ↓reduceIte]

/-- Joint satisfiability of all hypotheses of `theorem_lb_1layer_unsigned` at `T = 6` (`3 ∣ 6`,
`0 < 6`) with exact unregularized layer normalization (`lnEps = 0`, `lnGain = 1`, `lnBias = 0`),
two-matrix ReLU feed-forward network, and ReLU output readout. -/
theorem exists_nonvacuous_theorem_lb_1layer :
    ∃ (d : ℕ) (M : QuantizedOneLayerTransformer 3 6 d 4),
      M.lnEps = 0 ∧ M.lnGain = 1 ∧ M.lnBias = 0 ∧
        M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu ∧
        M.FitsInPBits 6 ∧
        (∃ seq₀ : Fin 6 → Fin 3,
          (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧
            condKGram 2 seq₀ 1 = 1 / 2) ∧
        ∀ seq : Fin 6 → Fin 3,
          (matchIndices 2 seq ⟨5, by decide⟩).Nonempty →
          ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (6 : ℝ)) := by
  let L0 : AttnOnlyLayer trigramDim 6 := AttnOnlyLayer.ofBlocks trigramHd (fun _ ↦ 1)
  let M : QuantizedOneLayerTransformer 3 6 trigramDim 4 :=
    { emb := trigramEmb
      heads := trigramHd
      wO := L0.wO
      quantScoreExp := fun _ sc ↦ if (1 / 2 : ℝ) < sc then ⟨1, by decide⟩ else ⟨0, by decide⟩
      quantValueCoord := fun _ v ↦ if (1 / 2 : ℝ) < v then ⟨1, by decide⟩ else ⟨0, by decide⟩
      valueZeroPt := 0
      valueScale := 1
      lnGain := 1
      lnBias := 0
      lnEps := 0
      ffnW1 := trigramFfnW1
      ffnW2 := trigramFfnW2
      outLinear := trigramOutLinear
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hwO : ∀ h : Fin 6, M.attnLayer.wOBlock h = 1 := fun h ↦ by
    have hL : M.attnLayer = L0 := by
      ext <;> simp [QuantizedOneLayerTransformer.attnLayer_def, M, L0]
    rw [hL, AttnOnlyLayer.wOBlock_ofBlocks]
  have hunnorm : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6),
      M.unnormWeight seq h i = if i = h then 1 else 0 := fun seq h i ↦ by
    rw [QuantizedOneLayerTransformer.unnormWeight_apply]
    change (M.quantScoreExp h
      ((trigramHd h).score (fun t ↦ trigramEmb (seq t)) ⟨5, by decide⟩ i)).val = _
    rw [trigram_score seq h i]
    by_cases hih : i = h
    · simp [M, hih]; norm_num
    · simp [M, hih]
  have hpart : ∀ (seq : Fin 6 → Fin 3) (h : Fin 6), M.partSum seq h = 1 := fun seq h ↦ by
    rw [QuantizedOneLayerTransformer.partSum_apply]; simp_rw [hunnorm seq h]; simp
  have htok : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin trigramDim),
      M.tokenValueQuant seq (M.partSum seq) i a = if a = slotIdx i (seq i) then 1 else 0 := by
    intro seq i a
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply]
    have hsum : (∑ h : Fin 6,
        ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec (M.emb (seq i) + (M.heads h).posV (5 - i.val)))) a) =
        if a = slotIdx i (seq i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [hunnorm seq i i, hpart seq i, hwO i, Matrix.one_mulVec]
        simpa [M] using trigram_wV seq i i a
      · intro h _ hhi; rw [hunnorm seq h i]; simp [hhi.symm]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsum]
    by_cases ha : a = slotIdx i (seq i)
    · simp [M, ha]; norm_num
    · simp [M, ha]
  have haccum : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.attnAccum seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0 := fun seq a ↦ by
    rw [QuantizedOneLayerTransformer.attnAccum_apply]
    simp_rw [htok seq]
    exact trigram_sum_slotIdx (1 : ℕ) seq a
  have hattn : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.attnVec seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0 := by
    intro seq a
    rw [QuantizedOneLayerTransformer.attnVec_apply, haccum seq a]
    dsimp [M]; split_ifs <;> norm_num
  refine ⟨trigramDim, M, rfl, rfl, rfl, rfl, ?_, trigram_seq0, ?_⟩
  · rw [QuantizedOneLayerTransformer.fitsInPBits_iff]
    intro seq
    refine ⟨fun h ↦ by rw [hpart seq h]; decide, fun a ↦ ?_⟩
    rw [haccum seq a]; split_ifs <;> decide
  · intro seq _ x
    have hpred : M.outAct (M.outLinear.eval (M.finalHidden (by decide : 0 < 6) seq)) x =
        condKGram 2 seq x := by
      rw [QuantizedOneLayerTransformer.finalHidden_def]
      simpa [M] using trigram_postAttn_eq M.attnVec hattn seq x
    rw [QuantizedOneLayerTransformer.predict_of_pos (by decide : 0 < 6), hpred, sub_self, abs_zero]
    positivity

/-- Joint satisfiability of all hypotheses of `theorem_lb_1layer_signed` at `T = 6` using negative
two's-complement modular codes `(-1 : ZMod (2 ^ 4))` and negative dequantization scale `-1` (with
no overflow restriction). -/
theorem exists_nonvacuous_theorem_lb_1layer_signed :
    ∃ (d : ℕ) (M : SignedOneLayerTransformer 3 6 d 4),
      M.lnEps = 0 ∧ M.lnGain = 1 ∧ M.lnBias = 0 ∧
        M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu ∧
        (∃ seq₀ : Fin 6 → Fin 3,
          (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧
            condKGram 2 seq₀ 1 = 1 / 2) ∧
        ∀ seq : Fin 6 → Fin 3,
          (matchIndices 2 seq ⟨5, by decide⟩).Nonempty →
          ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (6 : ℝ)) := by
  let L0 : AttnOnlyLayer trigramDim 6 := AttnOnlyLayer.ofBlocks trigramHd (fun _ ↦ 1)
  let M : SignedOneLayerTransformer 3 6 trigramDim 4 :=
    { emb := trigramEmb
      heads := trigramHd
      wO := L0.wO
      quantScoreExp := fun _ sc ↦ if (1 / 2 : ℝ) < sc then (-1 : ZMod (2 ^ 4)) else 0
      scoreZeroPt := 0
      scoreScale := -1
      quantValueCoord := fun _ v ↦ if (1 / 2 : ℝ) < v then (-1 : ZMod (2 ^ 4)) else 0
      valueZeroPt := 0
      valueScale := -1
      lnGain := 1
      lnBias := 0
      lnEps := 0
      ffnW1 := trigramFfnW1
      ffnW2 := trigramFfnW2
      outLinear := trigramOutLinear
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hdecNeg1 : signedDecode 4 (-1 : ZMod (2 ^ 4)) = -1 := by rw [signedDecode_def]; decide
  have hdecZero : signedDecode 4 (0 : ZMod (2 ^ 4)) = 0 := by rw [signedDecode_def]; decide
  have hwO : ∀ h : Fin 6, M.toPBits.attnLayer.wOBlock h = 1 := fun h ↦ by
    have hL : M.toPBits.attnLayer = L0 := by
      ext <;> simp [PBitsOneLayerTransformer.attnLayer_def, M, L0]
    rw [hL, AttnOnlyLayer.wOBlock_ofBlocks]
  have hunnorm : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6),
      M.toPBits.unnormWeight seq h i = if i = h then (-1 : ZMod (2 ^ 4)) else 0 := fun seq h i ↦ by
    rw [PBitsOneLayerTransformer.unnormWeight_apply]
    simp only [SignedOneLayerTransformer.toPBits_quantScoreExp,
      SignedOneLayerTransformer.toPBits_heads, SignedOneLayerTransformer.toPBits_emb]
    change M.quantScoreExp h
      ((trigramHd h).score (fun t ↦ trigramEmb (seq t)) ⟨5, by decide⟩ i) = _
    rw [trigram_score seq h i]
    by_cases hih : i = h
    · dsimp [M]; simp only [hih, ↓reduceIte]; split_ifs <;> first | rfl | linarith
    · dsimp [M]; simp only [hih, ↓reduceIte]; split_ifs <;> first | rfl | linarith
  have hpart : ∀ (seq : Fin 6 → Fin 3) (h : Fin 6),
      M.toPBits.partSum seq h = (-1 : ZMod (2 ^ 4)) := fun seq h ↦ by
    rw [PBitsOneLayerTransformer.partSum_apply]
    simp_rw [hunnorm seq h]
    rw [Finset.sum_eq_single h]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have htok : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin trigramDim),
      M.toPBits.tokenValueQuant seq (M.toPBits.partSum seq) i a =
        if a = slotIdx i (seq i) then (-1 : ZMod (2 ^ 4)) else 0 := by
    intro seq i a
    rw [PBitsOneLayerTransformer.tokenValueQuant_apply]
    have hsum : (∑ h : Fin 6,
        (M.toPBits.decodeScore h (M.toPBits.unnormWeight seq h i) /
            M.toPBits.decodeScore h (M.toPBits.partSum seq h)) *
          ((M.toPBits.attnLayer.wOBlock h).mulVec
            ((M.toPBits.heads h).wV.mulVec
              (M.toPBits.emb (seq i) + (M.toPBits.heads h).posV (5 - i.val)))) a) =
        if a = slotIdx i (seq i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [hunnorm seq i i, hpart seq i, hwO i, Matrix.one_mulVec]
        have hratio : M.toPBits.decodeScore i (-1 : ZMod (2 ^ 4)) /
            M.toPBits.decodeScore i (-1 : ZMod (2 ^ 4)) = 1 := by
          simp [M, hdecNeg1]
        simp only [↓reduceIte] at hratio ⊢
        rw [hratio, one_mul]
        simpa [M] using trigram_wV seq i i a
      · intro h _ hhi
        rw [hunnorm seq h i]
        simp [hhi.symm, M, hdecZero]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsum]
    simp only [SignedOneLayerTransformer.toPBits_quantValueCoord]
    by_cases ha : a = slotIdx i (seq i)
    · dsimp [M]; simp only [ha, ↓reduceIte]; split_ifs <;> first | rfl | linarith
    · dsimp [M]; simp only [ha, ↓reduceIte]; split_ifs <;> first | rfl | linarith
  have haccum : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.toPBits.attnAccum seq a =
        if ∃ i : Fin 6, a = slotIdx i (seq i) then (-1 : ZMod (2 ^ 4)) else 0 := fun seq a ↦ by
    rw [PBitsOneLayerTransformer.attnAccum_apply]
    simp_rw [htok seq]
    exact trigram_sum_slotIdx (-1 : ZMod (2 ^ 4)) seq a
  have hattn : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.toPBits.attnVec seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0 := by
    intro seq a
    rw [PBitsOneLayerTransformer.attnVec_apply, haccum seq a]
    by_cases hex : ∃ i : Fin 6, a = slotIdx i (seq i)
    · simp [M, hex, hdecNeg1]
    · simp [M, hex, hdecZero]
  refine ⟨trigramDim, M, rfl, rfl, rfl, rfl, trigram_seq0, ?_⟩
  intro seq _ x
  have hpred : M.toPBits.outAct
      (M.toPBits.outLinear.eval (M.toPBits.finalHidden (by decide : 0 < 6) seq)) x =
      condKGram 2 seq x := by
    rw [PBitsOneLayerTransformer.finalHidden_def]
    simpa [M] using trigram_postAttn_eq M.toPBits.attnVec hattn seq x
  rw [SignedOneLayerTransformer.predict_eq_toPBits,
    PBitsOneLayerTransformer.predict_of_pos (by decide : 0 < 6), hpred, sub_self, abs_zero]
  positivity

/-- Joint satisfiability of all hypotheses of `theorem_lb_1layer` at `T = 6` (`p = 4`) via the
non-overflow-restricted signed modular accumulator `ZMod (2 ^ 4)`. -/
theorem exists_nonvacuous_theorem_lb_1layer_pBits :
    ∃ (d : ℕ) (M : PBitsOneLayerTransformer 3 6 d (fun _ ↦ ZMod (2 ^ 4)) (fun _ ↦ ZMod (2 ^ 4))),
      (∀ h : Fin 6, Fintype.card (ZMod (2 ^ 4)) ≤ 2 ^ 4) ∧
        (∀ a : Fin d, Fintype.card (ZMod (2 ^ 4)) ≤ 2 ^ 4) ∧
        M.lnEps = 0 ∧ M.lnGain = 1 ∧ M.lnBias = 0 ∧
        M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu ∧
        (∃ seq₀ : Fin 6 → Fin 3,
          (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧
            condKGram 2 seq₀ 1 = 1 / 2) ∧
        ∀ seq : Fin 6 → Fin 3,
          (matchIndices 2 seq ⟨5, by decide⟩).Nonempty →
          ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (6 : ℝ)) := by
  rcases exists_nonvacuous_theorem_lb_1layer_signed with
    ⟨d, M, hEps, hGain, hBias, hAct, hseq₀, hApprox⟩
  have hcard : Fintype.card (ZMod (2 ^ 4)) ≤ 2 ^ 4 := by rw [ZMod.card]
  exact ⟨d, M.toPBits, fun _ ↦ hcard, fun _ ↦ hcard, by simpa using hEps, by simpa using hGain,
    by simpa using hBias, by simpa using hAct, hseq₀, fun seq hne x ↦ by
      simpa [SignedOneLayerTransformer.predict_eq_toPBits] using hApprox seq hne x⟩

/-- Joint satisfiability of all hypotheses of `theorem_lb_1layer_float` at `T = 6` (`e = 1`,
`m = 2`, `p = 4 = 1 + 1 + 2`) using IEEE-style binary floating-point arithmetic (`BitFloat 1 2`)
with negative representation `bfNegOne = -1` and negative scale `-1`. -/
theorem exists_nonvacuous_theorem_lb_1layer_float :
    ∃ (d : ℕ) (M : FloatOneLayerTransformer 3 6 d 1 2),
      M.lnEps = 0 ∧ M.lnGain = 1 ∧ M.lnBias = 0 ∧
        M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu ∧
        M.FitsInFloat 6 ∧
        (∃ seq₀ : Fin 6 → Fin 3,
          (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧
            condKGram 2 seq₀ 1 = 1 / 2) ∧
        ∀ seq : Fin 6 → Fin 3,
          (matchIndices 2 seq ⟨5, by decide⟩).Nonempty →
          ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (6 : ℝ)) := by
  let bfZero : BitFloat 1 2 := ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let bfNegOne : BitFloat 1 2 := ⟨true, ⟨0, by decide⟩, ⟨2, by decide⟩⟩
  have hbfZero : bfZero.toReal = 0 := by rw [BitFloat.toReal_def]; simp [bfZero]
  have hbfNegOne : bfNegOne.toReal = -1 := by rw [BitFloat.toReal_def]; simp [bfNegOne]; norm_num
  let L0 : AttnOnlyLayer trigramDim 6 := AttnOnlyLayer.ofBlocks trigramHd (fun _ ↦ 1)
  let M : FloatOneLayerTransformer 3 6 trigramDim 1 2 :=
    { emb := trigramEmb
      heads := trigramHd
      wO := L0.wO
      quantScoreExp := fun _ sc ↦ if (1 / 2 : ℝ) < sc then bfNegOne else bfZero
      quantValueCoord := fun _ v ↦ if (1 / 2 : ℝ) < v then bfNegOne else bfZero
      valueZeroPt := 0
      valueScale := -1
      lnGain := 1
      lnBias := 0
      lnEps := 0
      ffnW1 := trigramFfnW1
      ffnW2 := trigramFfnW2
      outLinear := trigramOutLinear
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hwO : ∀ h : Fin 6, M.attnLayer.wOBlock h = 1 := fun h ↦ by
    have hL : M.attnLayer = L0 := by ext <;> simp [FloatOneLayerTransformer.attnLayer_def, M, L0]
    rw [hL, AttnOnlyLayer.wOBlock_ofBlocks]
  have hunnorm : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6),
      M.unnormWeight seq h i = if i = h then -1 else 0 := fun seq h i ↦ by
    rw [FloatOneLayerTransformer.unnormWeight_apply]
    change (M.quantScoreExp h
      ((trigramHd h).score (fun t ↦ trigramEmb (seq t)) ⟨5, by decide⟩ i)).toReal = _
    rw [trigram_score seq h i]
    by_cases hih : i = h
    · dsimp [M]; simp only [hih, ↓reduceIte]; split_ifs
      · exact hbfNegOne
      · linarith
    · dsimp [M]; simp only [hih, ↓reduceIte]; split_ifs
      · linarith
      · exact hbfZero
  have hpart : ∀ (seq : Fin 6 → Fin 3) (h : Fin 6), M.partSum seq h = -1 := fun seq h ↦ by
    rw [FloatOneLayerTransformer.partSum_apply]
    simp_rw [hunnorm seq h]
    rw [Finset.sum_eq_single h]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have htok : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin trigramDim),
      M.tokenValueQuant seq (M.partSum seq) i a =
        if a = slotIdx i (seq i) then -1 else 0 := by
    intro seq i a
    rw [FloatOneLayerTransformer.tokenValueQuant_apply]
    have hsum : (∑ h : Fin 6,
        (M.unnormWeight seq h i / M.partSum seq h) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec (M.emb (seq i) + (M.heads h).posV (5 - i.val)))) a) =
        if a = slotIdx i (seq i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [hunnorm seq i i, hpart seq i, hwO i, Matrix.one_mulVec]
        simp only [↓reduceIte, div_self (by norm_num : (-1 : ℝ) ≠ 0), one_mul]
        simpa [M] using trigram_wV seq i i a
      · intro h _ hhi; rw [hunnorm seq h i]; simp [hhi.symm]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsum]
    by_cases ha : a = slotIdx i (seq i)
    · dsimp [M]; simp only [ha, ↓reduceIte]; split_ifs
      · exact hbfNegOne
      · linarith
    · dsimp [M]; simp only [ha, ↓reduceIte]; split_ifs
      · linarith
      · exact hbfZero
  have haccum : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.attnAccum seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then -1 else 0 := fun seq a ↦ by
    rw [FloatOneLayerTransformer.attnAccum_apply]
    simp_rw [htok seq]
    exact trigram_sum_slotIdx (-1 : ℝ) seq a
  have hattn : ∀ (seq : Fin 6 → Fin 3) (a : Fin trigramDim),
      M.attnVec seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0 := by
    intro seq a
    rw [FloatOneLayerTransformer.attnVec_apply, haccum seq a]
    dsimp [M]; split_ifs <;> norm_num
  refine ⟨trigramDim, M, rfl, rfl, rfl, rfl, ?_, trigram_seq0, ?_⟩
  · rw [FloatOneLayerTransformer.fitsInFloat_iff]
    intro seq s
    refine ⟨fun h ↦ ?_, fun a ↦ ?_⟩
    · simp_rw [hunnorm seq h]
      by_cases hs : h ∈ s
      · refine ⟨bfNegOne, ?_⟩
        rw [hbfNegOne, Finset.sum_eq_single h]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact absurd hs hnot
      · refine ⟨bfZero, ?_⟩
        rw [hbfZero]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i ≠ h := fun heq ↦ hs (heq ▸ hi)
        simp [hne]
    · simp_rw [htok seq]
      by_cases hex : ∃ i ∈ s, a = slotIdx i (seq i)
      · rcases hex with ⟨i₀, hi₀, rfl⟩
        refine ⟨bfNegOne, ?_⟩
        rw [hbfNegOne, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hii
          have hne : slotIdx i₀ (seq i₀) ≠ slotIdx i (seq i) :=
            fun h ↦ hii (trigram_slotIdx_inj.mp h).1.symm
          simp [hne]
        · intro hnot; exact absurd hi₀ hnot
      · refine ⟨bfZero, ?_⟩
        rw [hbfZero]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a ≠ slotIdx i (seq i) := fun ha ↦ hex ⟨i, hi, ha⟩
        simp [hne]
  · intro seq _ x
    have hpred : M.outAct (M.outLinear.eval (M.finalHidden (by decide : 0 < 6) seq)) x =
        condKGram 2 seq x := by
      rw [FloatOneLayerTransformer.finalHidden_def]
      simpa [M] using trigram_postAttn_eq M.attnVec hattn seq x
    rw [FloatOneLayerTransformer.predict_of_pos (by decide : 0 < 6), hpred, sub_self, abs_zero]
    positivity

end Papers.arxiv_2407_17686
