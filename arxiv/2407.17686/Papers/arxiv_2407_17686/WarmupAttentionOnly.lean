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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2407_17686.Defs
public import Papers.arxiv_2407_17686.SoftmaxApprox

/-!
# Warm-Up: Two-Layer Attention-Only Transformers Representing Conditional $k$-Grams

This module formalizes Section 4 and Appendix A of `arXiv:2407.17686v1` under standard Lean
axioms, proving that a 2-layer causal attention-only transformer with relative position encodings,
$k$ first-sublayer heads, $1$ active second-sublayer induction head, and embedding dimension
$d = (k + 2) S + k + 1$ uniformly represents the conditional $k$-gram model, together with an
explicit non-asymptotic $O(\log T)$-weight construction achieving additive error at most $2 / T$:

1. **Explicit two-layer construction (`warmupTransformer`)**:
   - Coordinates `0 .. k - 1` record relative-position lag indicators, with coordinate `k - 1`
     also serving as an exact boundary-safe $i \ge k$ validity indicator via `posV`.
   - Coordinate `k` stores the constant `1`.
   - Coordinates `k + 1 .. k + S` store the current token one-hot vector $e_{x_n}$.
   - Coordinates `k + 1 + S .. k + 1 + (k + 1) S - 1` store the $k$ lag-history blocks
     $e_{x_{n - 1}}, \dots, e_{x_{n - k}}$ written in parallel by the $k$ first-sublayer heads.
   - Coordinates `k + 1 + (k + 1) S .. (k + 2) S + k` accumulate the second-sublayer empirical
     conditional $k$-gram distribution.
2. **Position-only first-sublayer attention (`satisfiesPosOnlyAttn_warmupTransformer`)**:
   every head in the first attention sublayer depends only on relative positions.
3. **Quantitative $O(\log T)$-precision bound (`theorem_simple_k_quant`)**:
   setting $\kappa_2 = 4 \log(T + 2)$ and $\kappa_1 = 3 \log(T + 2) + \log(k + 2) + 4$ keeps all
   weight and position-encoding entries $O(\log T)$ while bounding additive prediction error by
   $2 / T$.
4. **Uniform representation (`theorem_simple_k`, `theorem_simple`)** and intended-domain
   verification on $k = 1, S = 2, T = 4$.

## Main declarations

- `Papers.arxiv_2407_17686.warmupTransformer`: explicit 2-layer attention-only transformer in
  dimension `(k + 2) * S + k + 1`.
- `Papers.arxiv_2407_17686.satisfiesPosOnlyAttn_warmupTransformer`: position-only attention
  property of the first sublayer.
- `Papers.arxiv_2407_17686.abs_predict_warmupTransformer_sub_condKGram_le`: general `2 / N`
  finite-temperature accuracy bound for `N ≥ T`.
- `Papers.arxiv_2407_17686.theorem_simple_k_quant`: explicit $O(\log T)$-temperature bound with
  additive error at most `2 / (T : ℝ)`.
- `Papers.arxiv_2407_17686.theorem_simple_k`: uniform representation of `condKGram k` under both
  `![k, 1]` and `fun _ ↦ k`.
- `Papers.arxiv_2407_17686.theorem_simple`: `k = 1` specialization in dimension `3 * S + 2`.
- `Papers.arxiv_2407_17686.condKGram_example_seq` and
  `Papers.arxiv_2407_17686.warmupTransformer_example_approx`: concrete non-vacuity checks on
  `k = 1, S = 2, T = 4`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `main.tex:596-598` and `appendix.tex:14-67`:
  `theorem_simple`.
- `main.tex:602-604` (Remark 4.2): `warmupKappa1`, `warmupKappa2`,
  `abs_predict_warmupTransformer_sub_condKGram_le`, `theorem_simple_k_quant`.
- `main.tex:666-668` and `appendix.tex:68-149`: `warmupTransformer`, `theorem_simple_k`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Coordinate Layout in Dimension `(k + 2) * S + k + 1` -/

private def lagIdx (k S : ℕ) (h : Fin k) : Fin ((k + 2) * S + k + 1) := ⟨h.val, by omega⟩
private def validIdx (k S : ℕ) (hk : 1 ≤ k) : Fin ((k + 2) * S + k + 1) := ⟨k - 1, by omega⟩
private def constIdx (k S : ℕ) : Fin ((k + 2) * S + k + 1) := ⟨k, by omega⟩

private def curIdx (k S : ℕ) (s : Fin S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + 1 + s.val, by
    have hle : S ≤ (k + 2) * S := Nat.le_mul_of_pos_left S (by omega)
    omega⟩

private def histIdx (k S : ℕ) (h : Fin k) (s : Fin S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + 1 + (h.val + 1) * S + s.val, by
    have hm : (h.val + 2) * S ≤ (k + 2) * S := Nat.mul_le_mul_right S (by omega)
    have hsp : (h.val + 2) * S = (h.val + 1) * S + S := Nat.succ_mul (h.val + 1) S
    omega⟩

private def outIdx (k S : ℕ) (s : Fin S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + 1 + (k + 1) * S + s.val, by
    have hsp : (k + 2) * S = (k + 1) * S + S := Nat.succ_mul (k + 1) S
    omega⟩

private def queryBlockIdx (k S : ℕ) (j : Fin k) (s : Fin S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + 1 + j.val * S + s.val, by
    have hm : (j.val + 1) * S ≤ (k + 2) * S := Nat.mul_le_mul_right S (by omega)
    have hsp : (j.val + 1) * S = j.val * S + S := Nat.succ_mul j.val S
    omega⟩

@[simp] private lemma val_lagIdx (k S : ℕ) (h : Fin k) : (lagIdx k S h).val = h.val := rfl
@[simp] private lemma val_validIdx (k S : ℕ) (hk : 1 ≤ k) : (validIdx k S hk).val = k - 1 := rfl
@[simp] private lemma val_constIdx (k S : ℕ) : (constIdx k S).val = k := rfl
@[simp] private lemma val_curIdx (k S : ℕ) (s : Fin S) : (curIdx k S s).val = k + 1 + s.val := rfl
@[simp] private lemma val_histIdx (k S : ℕ) (h : Fin k) (s : Fin S) :
    (histIdx k S h s).val = k + 1 + (h.val + 1) * S + s.val := rfl
@[simp] private lemma val_outIdx (k S : ℕ) (s : Fin S) :
    (outIdx k S s).val = k + 1 + (k + 1) * S + s.val := rfl
@[simp] private lemma val_queryBlockIdx (k S : ℕ) (j : Fin k) (s : Fin S) :
    (queryBlockIdx k S j s).val = k + 1 + j.val * S + s.val := rfl

private lemma validIdx_eq_lagIdx (k S : ℕ) (hk : 1 ≤ k) :
    validIdx k S hk = lagIdx k S ⟨k - 1, by omega⟩ := rfl

private lemma queryBlockIdx_zero (k S : ℕ) (hk : 1 ≤ k) (s : Fin S) :
    queryBlockIdx k S ⟨0, hk⟩ s = curIdx k S s := by ext; simp

private lemma queryBlockIdx_pos (k S : ℕ) (j : Fin k) (hj : 0 < j.val) (s : Fin S) :
    queryBlockIdx k S j s = histIdx k S ⟨j.val - 1, by omega⟩ s := by
  ext; simp [Nat.sub_add_cancel hj]

private def queryLayer2Idx (k S r : ℕ) (hr : r ≤ k * S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + r, by
    have hm : k * S ≤ (k + 2) * S := Nat.mul_le_mul_right S (by omega)
    omega⟩

private def keyLayer2Idx (k S r : ℕ) (hr : r ≤ k * S) : Fin ((k + 2) * S + k + 1) :=
  ⟨k + S + r, by
    have hsp : (k + 2) * S = k * S + 2 * S := by ring
    omega⟩

@[simp] private lemma val_queryLayer2Idx (k S r : ℕ) (hr : r ≤ k * S) :
    (queryLayer2Idx k S r hr).val = k + r := rfl

@[simp] private lemma val_keyLayer2Idx (k S r : ℕ) (hr : r ≤ k * S) :
    (keyLayer2Idx k S r hr).val = k + S + r := rfl

/-! ### Explicit Two-Layer Attention-Only Transformer Construction -/

/-- Input token embedding in dimension `(k + 2) * S + k + 1`, placing `1` at coordinate `k` and
the one-hot encoding of `s` in coordinates `k + 1 .. k + S`. -/
def warmupEmb (k S : ℕ) (s : Fin S) (a : Fin ((k + 2) * S + k + 1)) : ℝ :=
  if a.val = k then 1 else if a.val = k + 1 + s.val then 1 else 0

lemma warmupEmb_def (k S : ℕ) (s : Fin S) :
    warmupEmb k S s = fun a ↦
      if a.val = k then 1 else if a.val = k + 1 + s.val then 1 else 0 := by rfl

@[simp] lemma warmupEmb_apply (k S : ℕ) (s : Fin S) (a : Fin ((k + 2) * S + k + 1)) :
    warmupEmb k S s a =
      if a.val = k then 1 else if a.val = k + 1 + s.val then 1 else 0 := by rfl

private lemma warmupEmb_lagIdx (k S : ℕ) (s : Fin S) (h : Fin k) :
    warmupEmb k S s (lagIdx k S h) = 0 := by
  have h1 : h.val ≠ k := by omega
  have h2 : h.val ≠ k + 1 + s.val := by omega
  simp [warmupEmb_apply, h1, h2]

private lemma warmupEmb_constIdx (k S : ℕ) (s : Fin S) :
    warmupEmb k S s (constIdx k S) = 1 := by simp

private lemma warmupEmb_curIdx (k S : ℕ) (s t : Fin S) :
    warmupEmb k S s (curIdx k S t) = oneHotVec s t := by
  have h1 : k + 1 + t.val ≠ k := by omega
  simp [warmupEmb_apply, oneHotVec_apply, Fin.ext_iff, h1]

private lemma warmupEmb_histIdx (k S : ℕ) (s : Fin S) (h : Fin k) (t : Fin S) :
    warmupEmb k S s (histIdx k S h t) = 0 := by
  have hp : S ≤ (h.val + 1) * S := Nat.le_mul_of_pos_left S (by omega)
  have h1 : k + 1 + (h.val + 1) * S + t.val ≠ k := by omega
  have h2 : k + 1 + (h.val + 1) * S + t.val ≠ k + 1 + s.val := by omega
  simp [warmupEmb_apply, h1, h2]

private lemma warmupEmb_outIdx (k S : ℕ) (s t : Fin S) :
    warmupEmb k S s (outIdx k S t) = 0 := by
  have hp : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (by omega)
  have h1 : k + 1 + (k + 1) * S + t.val ≠ k := by omega
  have h2 : k + 1 + (k + 1) * S + t.val ≠ k + 1 + s.val := by omega
  simp [warmupEmb_apply, h1, h2]

private def zeroRelPosHead (d : ℕ) : RelPosHead d := ⟨0, 0, 0, 0, 0⟩

/-- First-sublayer head `h : Fin k` at inverse temperature `κ₁`, attending to relative lag
`h.val + 1` and copying both the lag indicator into coordinate `h.val` and the current-token block
into history block `h`. -/
def warmupLayer1Head (k S : ℕ) (κ₁ : ℝ) (h : Fin k) : RelPosHead ((k + 2) * S + k + 1) where
  wQ := Matrix.of fun a b ↦ if a = 0 ∧ b = constIdx k S then κ₁ else 0
  wK := Matrix.of fun a b ↦ if a = 0 ∧ b = lagIdx k S h then 1 else 0
  wV := Matrix.of fun a b ↦
    if a = lagIdx k S h then
      if b = lagIdx k S h then 1 else 0
    else if _ : k + 1 + (h.val + 1) * S ≤ a.val ∧ a.val < k + 1 + (h.val + 2) * S then
      if b = ⟨k + 1 + (a.val - (k + 1 + (h.val + 1) * S)), by
          have hsp : (h.val + 2) * S = (h.val + 1) * S + S := Nat.succ_mul (h.val + 1) S
          have hle : S ≤ (k + 2) * S := Nat.le_mul_of_pos_left S (by omega)
          omega⟩ then 1 else 0
    else 0
  posK := fun r a ↦ if r = h.val + 1 ∧ a = lagIdx k S h then 1 else 0
  posV := fun r a ↦ if r = h.val + 1 ∧ a = lagIdx k S h then 1 else 0

/-- First attention-only sublayer with `H₀` parallel heads, activating the first `k` heads as
`warmupLayer1Head k S κ₁` with identity output blocks and zeroing any padding heads. -/
def warmupLayer1 (k S H₀ : ℕ) (κ₁ : ℝ) : AttnOnlyLayer ((k + 2) * S + k + 1) H₀ :=
  AttnOnlyLayer.ofBlocks
    (fun r ↦ if hr : r.val < k then warmupLayer1Head k S κ₁ ⟨r.val, hr⟩ else zeroRelPosHead _)
    (fun r ↦ if r.val < k then 1 else 0)

/-- Second-sublayer induction head at inverse temperature `κ₂`, matching the $k$-symbol history at
position `i` (guarded by validity coordinate `k - 1`) against the length-$k$ suffix at position `n`
and copying `oneHotVec (seq i)` into the output block. -/
def warmupLayer2Head (k S : ℕ) (_hk : 1 ≤ k) (κ₂ : ℝ) :
    RelPosHead ((k + 2) * S + k + 1) where
  wQ := Matrix.of fun a b ↦
    if ha : a.val ≤ k * S then
      if b = queryLayer2Idx k S a.val ha then κ₂ else 0
    else 0
  wK := Matrix.of fun a b ↦
    if a = 0 then
      if b = validIdx k S _hk then 1 else 0
    else if ha : a.val ≤ k * S then
      if b = keyLayer2Idx k S a.val ha then 1 else 0
    else 0
  wV := Matrix.of fun a b ↦
    if _ : k + 1 + (k + 1) * S ≤ a.val then
      if b = ⟨k + 1 + (a.val - (k + 1 + (k + 1) * S)), by
          have hsp : (k + 2) * S = (k + 1) * S + S := Nat.succ_mul (k + 1) S
          have hle : S ≤ (k + 2) * S := Nat.le_mul_of_pos_left S (by omega)
          omega⟩ then 1 else 0
    else 0
  posK := 0
  posV := 0

/-- Second attention-only sublayer with `H₁` heads, routing head `0` through the identity matrix
and zeroing any remaining heads `1 .. H₁ - 1`. -/
def warmupLayer2 (k S H₁ : ℕ) (hk : 1 ≤ k) (κ₂ : ℝ) :
    AttnOnlyLayer ((k + 2) * S + k + 1) H₁ :=
  AttnOnlyLayer.ofBlocks
    (fun _ ↦ warmupLayer2Head k S hk κ₂)
    (fun r ↦ if r.val = 0 then 1 else 0)

/-- Final linear readout extracting the output block of `ℝ^((k + 2) * S + k + 1)`. -/
def warmupOutLinear (k S : ℕ) : NeuralNetwork.AffineLayer ((k + 2) * S + k + 1) S where
  weight := Matrix.of fun x b ↦ if b = outIdx k S x then 1 else 0
  bias := 0

/-- Explicit 2-layer causal attention-only transformer in dimension `(k + 2) * S + k + 1` with
head schedule `H : Fin 2 → ℕ` and inverse temperatures `(κ₁, κ₂)`. -/
def warmupTransformer (k S : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ) (κ₁ κ₂ : ℝ) :
    AttentionOnlyTransformer S 2 ((k + 2) * S + k + 1) H where
  emb := warmupEmb k S
  layers := fun ℓ ↦
    if ℓ.val = 0 then warmupLayer1 k S (H ℓ) κ₁ else warmupLayer2 k S (H ℓ) hk κ₂
  outLinear := warmupOutLinear k S

@[simp] private lemma warmupTransformer_emb (k S : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ) (κ₁ κ₂ : ℝ) :
    (warmupTransformer k S hk H κ₁ κ₂).emb = warmupEmb k S := rfl

@[simp] private lemma warmupTransformer_layers_zero (k S : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ)
    (κ₁ κ₂ : ℝ) :
    (warmupTransformer k S hk H κ₁ κ₂).layers 0 = warmupLayer1 k S (H 0) κ₁ := rfl

@[simp] private lemma warmupTransformer_layers_one (k S : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ)
    (κ₁ κ₂ : ℝ) :
    (warmupTransformer k S hk H κ₁ κ₂).layers 1 = warmupLayer2 k S (H 1) hk κ₂ := rfl

@[simp] private lemma warmupTransformer_outLinear (k S : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ)
    (κ₁ κ₂ : ℝ) :
    (warmupTransformer k S hk H κ₁ κ₂).outLinear = warmupOutLinear k S := rfl

/-- Quantitative first-sublayer inverse temperature `3 * log (N + 2) + log (k + 2) + 4`. -/
noncomputable def warmupKappa1 (k : ℕ) (N : ℝ) : ℝ :=
  3 * Real.log (N + 2) + Real.log ((k : ℝ) + 2) + 4

/-- Quantitative second-sublayer inverse temperature `4 * log (N + 2)`. -/
noncomputable def warmupKappa2 (N : ℝ) : ℝ := 4 * Real.log (N + 2)

lemma warmupKappa1_def (k : ℕ) (N : ℝ) :
    warmupKappa1 k N = 3 * Real.log (N + 2) + Real.log ((k : ℝ) + 2) + 4 := by rfl

lemma warmupKappa2_def (N : ℝ) : warmupKappa2 N = 4 * Real.log (N + 2) := by rfl

/-! ### Analysis of the First Attention Sublayer -/

private lemma score_warmupLayer1Head {k S T : ℕ} (κ₁ : ℝ) (h : Fin k) (seq : Fin T → Fin S)
    (n i : Fin T) :
    (warmupLayer1Head k S κ₁ h).score (fun t ↦ warmupEmb k S (seq t)) n i =
      if n.val - i.val = h.val + 1 then κ₁ else 0 := by
  rw [RelPosHead.score_apply]
  have hK : ∀ a : Fin ((k + 2) * S + k + 1),
      ((warmupLayer1Head k S κ₁ h).wK.mulVec
        ((fun t ↦ warmupEmb k S (seq t)) i + (warmupLayer1Head k S κ₁ h).posK (n.val - i.val))) a =
        if a = 0 then (if n.val - i.val = h.val + 1 then 1 else 0) else 0 := fun a ↦ by
    by_cases ha : a = 0
    · subst ha
      have hl0 : warmupEmb k S (seq i) (lagIdx k S h) = 0 := warmupEmb_lagIdx k S (seq i) h
      simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and,
        Pi.add_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hl0, zero_add, and_true]
    · simp [warmupLayer1Head, Matrix.mulVec, dotProduct, ha]
  have hQ : ∀ a : Fin ((k + 2) * S + k + 1),
      ((warmupLayer1Head k S κ₁ h).wQ.mulVec (warmupEmb k S (seq n))) a =
        if a = 0 then κ₁ else 0 := fun a ↦ by
    by_cases ha : a = 0
    · subst ha
      have hc1 : warmupEmb k S (seq n) (constIdx k S) = 1 := warmupEmb_constIdx k S (seq n)
      simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc1, mul_one]
    · simp [warmupLayer1Head, Matrix.mulVec, dotProduct, ha]
  simp [dotProduct, hK, hQ]

/-- Every head in the first sublayer of `warmupTransformer` realizes a sequence-independent
attention pattern depending solely on relative positions. -/
theorem satisfiesPosOnlyAttn_warmupTransformer (k S T : ℕ) (hk : 1 ≤ k) (H : Fin 2 → ℕ)
    (κ₁ κ₂ : ℝ) :
    SatisfiesPosOnlyAttn (warmupTransformer k S hk H κ₁ κ₂) T := by
  rw [satisfiesPosOnlyAttn_iff]
  intro ℓ hℓ r seq₁ seq₂ n i
  have hℓ0 : ℓ = 0 := Fin.ext (by omega)
  subst hℓ0
  have hhid : ∀ sq : Fin T → Fin S,
      (warmupTransformer k S hk H κ₁ κ₂).hiddenAt sq (0 : Fin 2).val (0 : Fin 2).isLt.le =
        fun t ↦ warmupEmb k S (sq t) := fun sq ↦ by
    ext t a
    change (warmupTransformer k S hk H κ₁ κ₂).hiddenAt sq 0 _ t a = _
    rw [AttentionOnlyTransformer.hiddenAt_zero, warmupTransformer_emb]
  rw [hhid seq₁, hhid seq₂, warmupTransformer_layers_zero, warmupLayer1,
    AttnOnlyLayer.heads_ofBlocks]
  split_ifs with hr
  · by_cases hi : i ∈ NeuralNetwork.causalMask T n
    · rw [RelPosHead.attnWeights_of_mem _ _ n hi, RelPosHead.attnWeights_of_mem _ _ n hi]
      congr 1; ext j; rw [score_warmupLayer1Head, score_warmupLayer1Head]
    · simp [RelPosHead.attnWeights_of_notMem, hi]
  · by_cases hi : i ∈ NeuralNetwork.causalMask T n
    · simp [zeroRelPosHead, RelPosHead.attnWeights_of_mem, hi, RelPosHead.score_apply]
    · simp [RelPosHead.attnWeights_of_notMem, hi]

private lemma attnWeights_warmupLayer1Head_lag_ge {k S T : ℕ} (κ₁ : ℝ) (h : Fin k)
    (seq : Fin T → Fin S) {n : Fin T} (hn : h.val + 1 ≤ n.val) :
    1 - (T : ℝ) * Real.exp (-κ₁) ≤
      (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) n
        ⟨n.val - (h.val + 1), by omega⟩ := by
  let j₀ : Fin T := ⟨n.val - (h.val + 1), by omega⟩
  let s := NeuralNetwork.causalMask T n
  have hj₀ : j₀ ∈ s := NeuralNetwork.mem_causalMask_iff.mpr (by dsimp [j₀]; omega)
  have hsub : ({j₀} : Finset (Fin T)) ⊆ s := Finset.singleton_subset_iff.mpr hj₀
  have hon : ∀ m ∈ ({j₀} : Finset (Fin T)),
      (warmupLayer1Head k S κ₁ h).score (fun t ↦ warmupEmb k S (seq t)) n m = κ₁ := by
    intro m hm
    rw [Finset.mem_singleton.mp hm, score_warmupLayer1Head]
    have hlag : n.val - j₀.val = h.val + 1 := by dsimp [j₀]; omega
    simp [hlag]
  have hoff : ∀ j ∈ s, j ∉ ({j₀} : Finset (Fin T)) →
      (warmupLayer1Head k S κ₁ h).score (fun t ↦ warmupEmb k S (seq t)) n j ≤ κ₁ - κ₁ := by
    intro j hjs hjnot
    have hjle : j.val ≤ n.val := NeuralNetwork.mem_causalMask_iff.mp hjs
    have hjne : j ≠ j₀ := Finset.notMem_singleton.mp hjnot
    have hlag : n.val - j.val ≠ h.val + 1 := fun heq ↦ hjne (Fin.ext (by dsimp [j₀]; omega))
    rw [score_warmupLayer1Head]; simp [hlag]
  have habs := abs_softmax_sub_uniform_le hsub (Finset.singleton_nonempty j₀) hon hoff hj₀
  simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
    inv_one] at habs
  have hcard : (s.card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin T)
  have hbd := habs.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [RelPosHead.attnWeights_of_mem _ _ n hj₀]
  linarith [(abs_le.mp hbd).1]

private lemma mulVec_wV_layer1_lagIdx (k S : ℕ) (κ₁ : ℝ) (h h' : Fin k)
    (v : Fin ((k + 2) * S + k + 1) → ℝ) :
    ((warmupLayer1Head k S κ₁ h).wV.mulVec v) (lagIdx k S h') =
      if h' = h then v (lagIdx k S h) else 0 := by
  by_cases hh : h' = h
  · subst hh; simp [warmupLayer1Head, Matrix.mulVec, dotProduct]
  · have hne : lagIdx k S h' ≠ lagIdx k S h := by simp [Fin.ext_iff]; omega
    have hlt : ¬ (k + 1 + (h.val + 1) * S ≤ h'.val ∧ h'.val < k + 1 + (h.val + 2) * S) := by omega
    simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
      val_lagIdx, hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero, hh]

private lemma mulVec_wV_layer1_constIdx (k S : ℕ) (κ₁ : ℝ) (h : Fin k)
    (v : Fin ((k + 2) * S + k + 1) → ℝ) :
    ((warmupLayer1Head k S κ₁ h).wV.mulVec v) (constIdx k S) = 0 := by
  have hne : constIdx k S ≠ lagIdx k S h := by simp [Fin.ext_iff]; omega
  have hlt : ¬ (k + 1 + (h.val + 1) * S ≤ k ∧ k < k + 1 + (h.val + 2) * S) := by omega
  simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
    val_constIdx, hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

private lemma mulVec_wV_layer1_curIdx (k S : ℕ) (κ₁ : ℝ) (h : Fin k) (s : Fin S)
    (v : Fin ((k + 2) * S + k + 1) → ℝ) :
    ((warmupLayer1Head k S κ₁ h).wV.mulVec v) (curIdx k S s) = 0 := by
  have hne : curIdx k S s ≠ lagIdx k S h := by simp [Fin.ext_iff]; omega
  have hp : S ≤ (h.val + 1) * S := Nat.le_mul_of_pos_left S (by omega)
  have hlt : ¬ (k + 1 + (h.val + 1) * S ≤ k + 1 + s.val ∧
      k + 1 + s.val < k + 1 + (h.val + 2) * S) := by omega
  simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
    val_curIdx, hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

private lemma mulVec_wV_layer1_histIdx (k S : ℕ) (κ₁ : ℝ) (h h' : Fin k) (s : Fin S)
    (v : Fin ((k + 2) * S + k + 1) → ℝ) :
    ((warmupLayer1Head k S κ₁ h).wV.mulVec v) (histIdx k S h' s) =
      if h' = h then v (curIdx k S s) else 0 := by
  have hne : histIdx k S h' s ≠ lagIdx k S h := by simp [Fin.ext_iff]; omega
  by_cases hh : h' = h
  · subst hh
    have hsp : (h'.val + 2) * S = (h'.val + 1) * S + S := Nat.succ_mul (h'.val + 1) S
    have hrange : k + 1 + (h'.val + 1) * S ≤ (histIdx k S h' s).val ∧
        (histIdx k S h' s).val < k + 1 + (h'.val + 2) * S := by simp only [val_histIdx]; omega
    have hb : (⟨k + 1 + ((histIdx k S h' s).val - (k + 1 + (h'.val + 1) * S)), by
        have hle : S ≤ (k + 2) * S := Nat.le_mul_of_pos_left S (by omega)
        simp only [val_histIdx]; omega⟩ : Fin ((k + 2) * S + k + 1)) = curIdx k S s := by
      ext; simp
    simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
      hrange, and_self, ↓reduceDIte, hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
  · have hlt : ¬ (k + 1 + (h.val + 1) * S ≤ k + 1 + (h'.val + 1) * S + s.val ∧
        k + 1 + (h'.val + 1) * S + s.val < k + 1 + (h.val + 2) * S) := by
      rcases lt_or_gt_of_ne (show h'.val ≠ h.val from fun hv ↦ hh (Fin.ext hv)) with hl | hg
      · have hm : (h'.val + 2) * S ≤ (h.val + 1) * S := Nat.mul_le_mul_right S (by omega)
        have hsp : (h'.val + 2) * S = (h'.val + 1) * S + S := Nat.succ_mul (h'.val + 1) S
        omega
      · have hm : (h.val + 2) * S ≤ (h'.val + 1) * S := Nat.mul_le_mul_right S (by omega)
        omega
    simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
      val_histIdx, hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero, hh]

private lemma mulVec_wV_layer1_outIdx (k S : ℕ) (κ₁ : ℝ) (h : Fin k) (s : Fin S)
    (v : Fin ((k + 2) * S + k + 1) → ℝ) :
    ((warmupLayer1Head k S κ₁ h).wV.mulVec v) (outIdx k S s) = 0 := by
  have hne : outIdx k S s ≠ lagIdx k S h := by simp [Fin.ext_iff]; omega
  have hm : (h.val + 2) * S ≤ (k + 1) * S := Nat.mul_le_mul_right S (by omega)
  have hlt : ¬ (k + 1 + (h.val + 1) * S ≤ k + 1 + (k + 1) * S + s.val ∧
      k + 1 + (k + 1) * S + s.val < k + 1 + (h.val + 2) * S) := by omega
  simp only [warmupLayer1Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte,
    val_outIdx, hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

private lemma hidden1_apply {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (a : Fin ((k + 2) * S + k + 1)) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i a =
      warmupEmb k S (seq i) a +
        ∑ h : Fin k, (warmupLayer1Head k S κ₁ h).eval (fun t ↦ warmupEmb k S (seq t)) i a := by
  rw [AttentionOnlyTransformer.hiddenAt_succ, AttnOnlyLayer.eval_apply, Pi.add_apply]
  have h0 : (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 0 (by omega) =
      fun t ↦ warmupEmb k S (seq t) := by
    ext t b; rw [AttentionOnlyTransformer.hiddenAt_zero, warmupTransformer_emb]
  have hL : (warmupTransformer k S hk H κ₁ κ₂).layers ⟨0, by omega⟩ =
      warmupLayer1 k S (H 0) κ₁ := rfl
  rw [h0, hL, warmupLayer1, AttnOnlyLayer.attnOut_eq_sum_wOBlock, Finset.sum_apply]
  simp only [AttnOnlyLayer.wOBlock_ofBlocks, AttnOnlyLayer.heads_ofBlocks]
  congr 1
  let g : ℕ → ℝ := fun r ↦
    ((if r < k then (1 : Matrix _ _ ℝ) else 0).mulVec
      ((if hr : r < k then warmupLayer1Head k S κ₁ ⟨r, hr⟩ else zeroRelPosHead _).eval
        (fun t ↦ warmupEmb k S (seq t)) i)) a
  change (∑ x : Fin (H 0), g x.val) = _
  rw [Fin.sum_univ_eq_sum_range g (H 0), ← Finset.sum_subset (Finset.range_mono hH₀)]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun h _ ↦ by simp [g, h.isLt]
  · intro r _ hrk
    simp [g, Finset.mem_range.not.mp hrk]

/-! ### Hidden State Invariants After the First Sublayer -/

private lemma hidden1_constIdx {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (constIdx k S) = 1 := by
  rw [hidden1_apply hk hH₀, warmupEmb_constIdx, add_eq_left]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [RelPosHead.eval_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_wV_layer1_constIdx, mul_zero]

private lemma hidden1_curIdx {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (s : Fin S) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (curIdx k S s) =
      oneHotVec (seq i) s := by
  rw [hidden1_apply hk hH₀, warmupEmb_curIdx, add_eq_left]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [RelPosHead.eval_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_wV_layer1_curIdx, mul_zero]

private lemma hidden1_outIdx {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (s : Fin S) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (outIdx k S s) = 0 := by
  rw [hidden1_apply hk hH₀, warmupEmb_outIdx, zero_add]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [RelPosHead.eval_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_wV_layer1_outIdx, mul_zero]

private lemma hidden1_lagIdx_eq {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (h : Fin k) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (lagIdx k S h) =
      ∑ j ∈ NeuralNetwork.causalMask T i,
        (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
          (if i.val - j.val = h.val + 1 then 1 else 0) := by
  rw [hidden1_apply hk hH₀, warmupEmb_lagIdx, zero_add]
  have hsingle : ∀ h' : Fin k,
      (warmupLayer1Head k S κ₁ h').eval (fun t ↦ warmupEmb k S (seq t)) i (lagIdx k S h) =
        if h' = h then ∑ j ∈ NeuralNetwork.causalMask T i,
          (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
            (if i.val - j.val = h.val + 1 then 1 else 0)
        else 0 := fun h' ↦ by
    rw [RelPosHead.eval_apply]
    by_cases hh : h' = h
    · subst hh
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_wV_layer1_lagIdx]
      simp only [↓reduceIte, Pi.add_apply, warmupEmb_lagIdx, zero_add]
      have hpv : (warmupLayer1Head k S κ₁ h').posV (i.val - j.val) (lagIdx k S h') =
          if i.val - j.val = h'.val + 1 then 1 else 0 := by simp [warmupLayer1Head]
      rw [hpv]
    · simp only [hh, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mulVec_wV_layer1_lagIdx]
      simp only [Ne.symm hh, ↓reduceIte, mul_zero]
  simp_rw [hsingle]
  simp

private lemma hidden1_validIdx_eq_zero_of_lt {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) {i : Fin T} (hi : i.val < k) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (validIdx k S hk) = 0 := by
  rw [validIdx_eq_lagIdx, hidden1_lagIdx_eq hk hH₀]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j.val ≤ i.val := NeuralNetwork.mem_causalMask_iff.mp hj
  have hne : i.val - j.val ≠ (⟨k - 1, by omega⟩ : Fin k).val + 1 := by dsimp; omega
  simp [hne]

private lemma hidden1_validIdx_bounds {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) :
    0 ≤ (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (validIdx k S hk) ∧
      (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (validIdx k S hk) ≤ 1 := by
  rw [validIdx_eq_lagIdx, hidden1_lagIdx_eq hk hH₀]
  let hlast : Fin k := ⟨k - 1, by omega⟩
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _)
    (by split_ifs <;> norm_num), ?_⟩
  calc ∑ j ∈ NeuralNetwork.causalMask T i,
        (warmupLayer1Head k S κ₁ hlast).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
          (if i.val - j.val = hlast.val + 1 then 1 else 0)
      ≤ ∑ j ∈ NeuralNetwork.causalMask T i,
        (warmupLayer1Head k S κ₁ hlast).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
          (RelPosHead.attnWeights_nonneg _ _ _ _)
    _ = 1 := by simp [RelPosHead.sum_attnWeights_causalMask]

private lemma hidden1_validIdx_ge_of_le {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) {i : Fin T} (hi : k ≤ i.val) :
    1 - (T : ℝ) * Real.exp (-κ₁) ≤
      (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (validIdx k S hk) := by
  rw [validIdx_eq_lagIdx, hidden1_lagIdx_eq hk hH₀]
  let hlast : Fin k := ⟨k - 1, by omega⟩
  let j₀ : Fin T := ⟨i.val - (hlast.val + 1), by dsimp [hlast]; omega⟩
  have hj₀ : j₀ ∈ NeuralNetwork.causalMask T i :=
    NeuralNetwork.mem_causalMask_iff.mpr (by dsimp [j₀]; omega)
  have hlag : i.val - j₀.val = hlast.val + 1 := by dsimp [j₀, hlast]; omega
  have hle := Finset.single_le_sum (f := fun j ↦
    (warmupLayer1Head k S κ₁ hlast).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
      (if i.val - j.val = hlast.val + 1 then 1 else 0))
    (fun j _ ↦ mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _) (by split_ifs <;> norm_num)) hj₀
  simp only [hlag, ↓reduceIte, mul_one] at hle
  exact (attnWeights_warmupLayer1Head_lag_ge κ₁ hlast seq (by dsimp [hlast]; omega)).trans hle

private lemma hidden1_histIdx_eq {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (h : Fin k) (s : Fin S) :
    (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (histIdx k S h s) =
      ∑ j ∈ NeuralNetwork.causalMask T i,
        (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
          oneHotVec (seq j) s := by
  rw [hidden1_apply hk hH₀, warmupEmb_histIdx, zero_add]
  have hsingle : ∀ h' : Fin k,
      (warmupLayer1Head k S κ₁ h').eval (fun t ↦ warmupEmb k S (seq t)) i (histIdx k S h s) =
        if h' = h then ∑ j ∈ NeuralNetwork.causalMask T i,
          (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
            oneHotVec (seq j) s
        else 0 := fun h' ↦ by
    rw [RelPosHead.eval_apply]
    by_cases hh : h' = h
    · subst hh
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_wV_layer1_histIdx]
      simp only [↓reduceIte, Pi.add_apply, warmupEmb_curIdx]
      have hne : curIdx k S s ≠ lagIdx k S h' := by simp [Fin.ext_iff]; omega
      have hpv : (warmupLayer1Head k S κ₁ h').posV (i.val - j.val) (curIdx k S s) = 0 := by
        simp [warmupLayer1Head, hne]
      rw [hpv, add_zero]
    · simp only [hh, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mulVec_wV_layer1_histIdx]
      simp only [Ne.symm hh, ↓reduceIte, mul_zero]
  simp_rw [hsingle]
  simp

private lemma hidden1_histIdx_nonneg {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (h : Fin k) (s : Fin S) :
    0 ≤ (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (histIdx k S h s) := by
  rw [hidden1_histIdx_eq hk hH₀]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _) (oneHotVec_nonneg _ _)

private lemma sum_hidden1_histIdx {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (i : Fin T) (h : Fin k) :
    ∑ s : Fin S,
      (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (histIdx k S h s) = 1 := by
  simp_rw [hidden1_histIdx_eq hk hH₀]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_oneHotVec, mul_one]
  exact RelPosHead.sum_attnWeights_causalMask _ _ _

private lemma hidden1_histIdx_ge_of_lag {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0)
    (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) {i : Fin T} (h : Fin k) (hi : h.val + 1 ≤ i.val) :
    1 - (T : ℝ) * Real.exp (-κ₁) ≤
      (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i
        (histIdx k S h (seq ⟨i.val - (h.val + 1), by omega⟩)) := by
  rw [hidden1_histIdx_eq hk hH₀]
  let j₀ : Fin T := ⟨i.val - (h.val + 1), by omega⟩
  have hj₀ : j₀ ∈ NeuralNetwork.causalMask T i :=
    NeuralNetwork.mem_causalMask_iff.mpr (by dsimp [j₀]; omega)
  have hle := Finset.single_le_sum (f := fun j ↦
    (warmupLayer1Head k S κ₁ h).attnWeights (fun t ↦ warmupEmb k S (seq t)) i j *
      oneHotVec (seq j) (seq j₀))
    (fun j _ ↦ mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _) (oneHotVec_nonneg _ _)) hj₀
  have hone : oneHotVec (seq j₀) (seq j₀) = 1 := by simp
  rw [hone, mul_one] at hle
  exact (attnWeights_warmupLayer1Head_lag_ge κ₁ h seq hi).trans hle

/-! ### Simplex Inner-Product Perturbation Lemmas and Second-Sublayer Score -/

private lemma dotProduct_le_one_of_simplex {S : ℕ} {u v : Fin S → ℝ}
    (hu : ∀ s, 0 ≤ u s) (hsu : ∑ s : Fin S, u s = 1)
    (hv : ∀ s, 0 ≤ v s) (hsv : ∑ s : Fin S, v s = 1) :
    dotProduct u v ≤ 1 := by
  have hv1 : ∀ s : Fin S, v s ≤ 1 := fun s ↦
    hsv ▸ Finset.single_le_sum (fun t _ ↦ hv t) (Finset.mem_univ s)
  calc dotProduct u v
      ≤ ∑ s : Fin S, u s * 1 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hv1 s) (hu s)
    _ = 1 := by simp [hsu]

private lemma dotProduct_ge_of_simplex_match {S : ℕ} {u v : Fin S → ℝ} {s₀ : Fin S} {η : ℝ}
    (hη : η ≤ 1) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s)
    (hus₀ : 1 - η ≤ u s₀) (hvs₀ : 1 - η ≤ v s₀) :
    1 - 2 * η ≤ dotProduct u v := by
  have hsingle : u s₀ * v s₀ ≤ dotProduct u v :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg (hu s) (hv s)) (Finset.mem_univ s₀)
  have hmul : (1 - η) * (1 - η) ≤ u s₀ * v s₀ :=
    mul_le_mul hus₀ hvs₀ (by linarith) (hu s₀)
  nlinarith [sq_nonneg η]

private lemma dotProduct_le_of_simplex_mismatch {S : ℕ} {u v : Fin S → ℝ} {a b : Fin S} {η : ℝ}
    (hab : a ≠ b) (hu : ∀ s, 0 ≤ u s) (hsu : ∑ s : Fin S, u s = 1)
    (hv : ∀ s, 0 ≤ v s) (hsv : ∑ s : Fin S, v s = 1)
    (hua : 1 - η ≤ u a) (hvb : 1 - η ≤ v b) :
    dotProduct u v ≤ 2 * η := by
  have hu1 : u a ≤ 1 := hsu ▸ Finset.single_le_sum (fun s _ ↦ hu s) (Finset.mem_univ a)
  have hv1 : ∀ s : Fin S, v s ≤ 1 := fun s ↦
    hsv ▸ Finset.single_le_sum (fun t _ ↦ hv t) (Finset.mem_univ s)
  have hvab : v a + v b ≤ 1 := by
    rw [← hsv, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    linarith [Finset.single_le_sum (fun s _ ↦ hv s)
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have herase_u : ∑ s ∈ Finset.univ.erase a, u s = 1 - u a := by
    linarith [Finset.add_sum_erase Finset.univ u (Finset.mem_univ a)]
  calc dotProduct u v
      = u a * v a + ∑ s ∈ Finset.univ.erase a, u s * v s :=
        (Finset.add_sum_erase Finset.univ (fun s ↦ u s * v s) (Finset.mem_univ a)).symm
    _ ≤ 1 * η + ∑ s ∈ Finset.univ.erase a, u s * 1 :=
        add_le_add (mul_le_mul hu1 (by linarith) (hv a) zero_le_one)
          (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hv1 s) (hu s))
    _ = η + (1 - u a) := by simp [herase_u]
    _ ≤ 2 * η := by linarith

private lemma sum_range_mul_eq_sum_fin (k S : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range (k * S), g r = ∑ j : Fin k, ∑ s : Fin S, g (j.val * S + s.val) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
    rfl

private lemma score_warmupLayer2Head {k S T : ℕ} (hk : 1 ≤ k) (κ₂ : ℝ)
    (X : Fin T → Fin ((k + 2) * S + k + 1) → ℝ) (n i : Fin T) :
    (warmupLayer2Head k S hk κ₂).score X n i =
      κ₂ * (X i (validIdx k S hk) * X n (constIdx k S) +
        ∑ j : Fin k,
          dotProduct (fun s ↦ X i (histIdx k S j s)) (fun s ↦ X n (queryBlockIdx k S j s))) := by
  rw [RelPosHead.score_apply]
  have hposK : (warmupLayer2Head k S hk κ₂).posK (n.val - i.val) = 0 := rfl
  rw [hposK, add_zero]
  let d := (k + 2) * S + k + 1
  let term : ℕ → ℝ := fun r ↦
    if r = 0 then X i (validIdx k S hk) * (κ₂ * X n (constIdx k S))
    else if hr : r ≤ k * S then
      X i (keyLayer2Idx k S r hr) * (κ₂ * X n (queryLayer2Idx k S r hr))
    else 0
  have hpoint : ∀ a : Fin d,
      ((warmupLayer2Head k S hk κ₂).wK.mulVec (X i)) a *
        ((warmupLayer2Head k S hk κ₂).wQ.mulVec (X n)) a = term a.val := fun a ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      have hc : queryLayer2Idx k S 0 (Nat.zero_le _) = constIdx k S := by ext; simp
      have hK : ((warmupLayer2Head k S hk κ₂).wK.mulVec (X i)) 0 = X i (validIdx k S hk) := by
        simp [warmupLayer2Head, Matrix.mulVec, dotProduct]
      have hQ : ((warmupLayer2Head k S hk κ₂).wQ.mulVec (X n)) 0 = κ₂ * X n (constIdx k S) := by
        simp only [warmupLayer2Head, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_zero,
          _root_.zero_le, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hc]
      rw [hK, hQ]; simp [term]
    · have hva0 : a.val ≠ 0 := fun hv ↦ ha0 (Fin.ext hv)
      by_cases ha_le : a.val ≤ k * S
      · have hK : ((warmupLayer2Head k S hk κ₂).wK.mulVec (X i)) a =
            X i (keyLayer2Idx k S a.val ha_le) := by
          simp only [warmupLayer2Head, Matrix.mulVec, dotProduct, Matrix.of_apply, ha0, ↓reduceIte,
            ha_le, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
        have hQ : ((warmupLayer2Head k S hk κ₂).wQ.mulVec (X n)) a =
            κ₂ * X n (queryLayer2Idx k S a.val ha_le) := by
          simp only [warmupLayer2Head, Matrix.mulVec, dotProduct, Matrix.of_apply, ha_le,
            ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hK, hQ]; simp [term, hva0, ha_le]
      · have hK : ((warmupLayer2Head k S hk κ₂).wK.mulVec (X i)) a = 0 := by
          simp only [warmupLayer2Head, Matrix.mulVec, dotProduct, Matrix.of_apply, ha0, ↓reduceIte,
            ha_le, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        rw [hK, zero_mul]; simp [term, hva0, ha_le]
  change ∑ a : Fin d, _ = _
  simp_rw [hpoint]
  rw [Fin.sum_univ_eq_sum_range term d]
  have hsub : Finset.range (k * S + 1) ⊆ Finset.range d := Finset.range_mono (by
    have := Nat.mul_le_mul_right S (show k ≤ k + 2 by omega); omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ', sum_range_mul_eq_sum_fin]
    have ht0 : term 0 = κ₂ * (X i (validIdx k S hk) * X n (constIdx k S)) := by simp [term]; ring
    have hts : ∀ (j : Fin k) (s : Fin S), term (j.val * S + s.val + 1) =
        κ₂ * (X i (histIdx k S j s) * X n (queryBlockIdx k S j s)) := fun j s ↦ by
      have hr0 : j.val * S + s.val + 1 ≠ 0 := by omega
      have hr_le : j.val * S + s.val + 1 ≤ k * S := by
        have hm : (j.val + 1) * S ≤ k * S := Nat.mul_le_mul_right S j.isLt
        have hsp : (j.val + 1) * S = j.val * S + S := Nat.succ_mul j.val S
        omega
      have hidxK : keyLayer2Idx k S (j.val * S + s.val + 1) hr_le = histIdx k S j s := by
        ext; simp; ring
      have hidxQ : queryLayer2Idx k S (j.val * S + s.val + 1) hr_le = queryBlockIdx k S j s := by
        ext; simp; omega
      simp only [term, hr0, ↓reduceIte, hr_le, ↓reduceDIte, hidxK, hidxQ]
      ring
    simp_rw [ht0, hts, ← Finset.mul_sum, dotProduct]
    ring
  · intro r _ hrnot
    have hr_gt : ¬ r ≤ k * S := by have := Finset.mem_range.not.mp hrnot; omega
    have hr0 : r ≠ 0 := by omega
    simp [term, hr0, hr_gt]

private lemma queryBlock_simplex_and_match {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) {n : Fin T} (hn : k ≤ n.val)
    (j : Fin k) :
    (∀ s : Fin S,
        0 ≤ (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) n
          (queryBlockIdx k S j s)) ∧
      (∑ s : Fin S,
        (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) n
          (queryBlockIdx k S j s) = 1) ∧
      (1 - (T : ℝ) * Real.exp (-κ₁) ≤
        (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) n
          (queryBlockIdx k S j (seq ⟨n.val - j.val, by omega⟩))) := by
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, hk⟩ := Fin.ext hj0
    subst hjeq
    simp_rw [queryBlockIdx_zero k S hk, hidden1_curIdx hk hH₀]
    refine ⟨fun s ↦ oneHotVec_nonneg _ s, sum_oneHotVec _, ?_⟩
    have hidx : (⟨n.val - 0, by omega⟩ : Fin T) = n := by ext; simp
    rw [hidx, oneHotVec_apply]
    simp only [↓reduceIte]
    have hnn : 0 ≤ (T : ℝ) * Real.exp (-κ₁) := by positivity
    linarith
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    simp_rw [queryBlockIdx_pos k S j hjpos]
    refine ⟨fun s ↦ hidden1_histIdx_nonneg hk hH₀ κ₁ κ₂ seq n ⟨j.val - 1, by omega⟩ s,
      sum_hidden1_histIdx hk hH₀ κ₁ κ₂ seq n ⟨j.val - 1, by omega⟩, ?_⟩
    have hge := hidden1_histIdx_ge_of_lag hk hH₀ κ₁ κ₂ seq ⟨j.val - 1, by omega⟩
      (i := n) (by dsimp; omega)
    have hseq : (⟨n.val - ((⟨j.val - 1, by omega⟩ : Fin k).val + 1), by dsimp; omega⟩ : Fin T) =
        ⟨n.val - j.val, by omega⟩ := by ext; dsimp; omega
    rwa [hseq] at hge

private lemma block_dotProduct_le_one {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) {n : Fin T} (hn : k ≤ n.val)
    (i : Fin T) (j : Fin k) :
    dotProduct
      (fun s ↦ (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) i (histIdx k S j s))
      (fun s ↦ (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega) n
        (queryBlockIdx k S j s)) ≤ 1 := by
  rcases queryBlock_simplex_and_match hk hH₀ κ₁ κ₂ seq hn j with ⟨hq_nn, hq_sum, _⟩
  exact dotProduct_le_one_of_simplex
    (fun s ↦ hidden1_histIdx_nonneg hk hH₀ κ₁ κ₂ seq i j s)
    (sum_hidden1_histIdx hk hH₀ κ₁ κ₂ seq i j) hq_nn hq_sum

private lemma score_layer2_bounds_on_match {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) {κ₁ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) (seq : Fin T → Fin S) {n m : Fin T}
    (hn : k ≤ n.val) (hη_le : (T : ℝ) * Real.exp (-κ₁) ≤ 1)
    (hm : m ∈ matchIndices k seq n) :
    κ₂ * ((k + 1 : ℝ) - (2 * (k : ℝ) + 1) * ((T : ℝ) * Real.exp (-κ₁))) ≤
        (warmupLayer2Head k S hk κ₂).score
          ((warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)) n m ∧
      (warmupLayer2Head k S hk κ₂).score
          ((warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)) n m ≤
        κ₂ * (k + 1 : ℝ) := by
  set X₁ := (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)
  set η₁ := (T : ℝ) * Real.exp (-κ₁)
  rcases historyMatches_iff.mp (mem_matchIndices_iff.mp hm).2 with ⟨hkm, _, hmatch⟩
  have hc1 : X₁ n (constIdx k S) = 1 := hidden1_constIdx hk hH₀ κ₁ κ₂ seq n
  rw [score_warmupLayer2Head, hc1, mul_one]
  have hval_bds := hidden1_validIdx_bounds hk hH₀ κ₁ κ₂ seq m
  have hval_ge := hidden1_validIdx_ge_of_le hk hH₀ κ₁ κ₂ seq hkm
  constructor
  · have hsum_ge : (k : ℝ) * (1 - 2 * η₁) ≤
        ∑ j : Fin k, dotProduct (fun s ↦ X₁ m (histIdx k S j s))
          (fun s ↦ X₁ n (queryBlockIdx k S j s)) := by
      calc (k : ℝ) * (1 - 2 * η₁)
          = ∑ _j : Fin k, (1 - 2 * η₁) := by simp; ring
        _ ≤ ∑ j : Fin k, dotProduct (fun s ↦ X₁ m (histIdx k S j s))
              (fun s ↦ X₁ n (queryBlockIdx k S j s)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rcases queryBlock_simplex_and_match hk hH₀ κ₁ κ₂ seq hn j with ⟨hq_nn, _, hq_ge⟩
            have hk_ge := hidden1_histIdx_ge_of_lag hk hH₀ κ₁ κ₂ seq j (i := m) (by omega)
            rw [hmatch j] at hk_ge
            exact dotProduct_ge_of_simplex_match hη_le
              (fun s ↦ hidden1_histIdx_nonneg hk hH₀ κ₁ κ₂ seq m j s) hq_nn hk_ge hq_ge
    exact mul_le_mul_of_nonneg_left (by linarith) hκ₂
  · have hsum_le : ∑ j : Fin k, dotProduct (fun s ↦ X₁ m (histIdx k S j s))
        (fun s ↦ X₁ n (queryBlockIdx k S j s)) ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ block_dotProduct_le_one hk hH₀ κ₁ κ₂ seq hn m j).trans_eq
        (by simp)
    exact mul_le_mul_of_nonneg_left (by linarith [hval_bds.2]) hκ₂

private lemma score_layer2_le_off_match {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) {κ₁ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) (seq : Fin T → Fin S) {n i : Fin T}
    (hn : k ≤ n.val) (hi_mask : i ∈ NeuralNetwork.causalMask T n)
    (hi_not : i ∉ matchIndices k seq n) :
    (warmupLayer2Head k S hk κ₂).score
        ((warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)) n i ≤
      κ₂ * ((k : ℝ) + 2 * ((T : ℝ) * Real.exp (-κ₁))) := by
  set X₁ := (warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)
  set η₁ := (T : ℝ) * Real.exp (-κ₁)
  have hη_nn : 0 ≤ η₁ := by positivity
  have hc1 : X₁ n (constIdx k S) = 1 := hidden1_constIdx hk hH₀ κ₁ κ₂ seq n
  rw [score_warmupLayer2Head, hc1, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hκ₂
  by_cases hik : i.val < k
  · have hv0 : X₁ i (validIdx k S hk) = 0 := hidden1_validIdx_eq_zero_of_lt hk hH₀ κ₁ κ₂ seq hik
    rw [hv0, zero_add]
    have hsum_le : ∑ j : Fin k, dotProduct (fun s ↦ X₁ i (histIdx k S j s))
        (fun s ↦ X₁ n (queryBlockIdx k S j s)) ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ block_dotProduct_le_one hk hH₀ κ₁ κ₂ seq hn i j).trans_eq
        (by simp)
    linarith
  · have hki : k ≤ i.val := Nat.le_of_not_lt hik
    have hile : i.val ≤ n.val := NeuralNetwork.mem_causalMask_iff.mp hi_mask
    have hnot_hist : ¬ HistoryMatches k seq i n := fun hh ↦
      hi_not (mem_matchIndices_iff.mpr ⟨hile, hh⟩)
    rw [historyMatches_iff] at hnot_hist
    push Not at hnot_hist
    rcases hnot_hist hki (by omega) with ⟨j₀, hj₀_ne⟩
    have hval_le := (hidden1_validIdx_bounds hk hH₀ κ₁ κ₂ seq i).2
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin k ↦ dotProduct (fun s ↦ X₁ i (histIdx k S j s))
        (fun s ↦ X₁ n (queryBlockIdx k S j s))) (Finset.mem_univ j₀)]
    rcases queryBlock_simplex_and_match hk hH₀ κ₁ κ₂ seq hn j₀ with ⟨hq0_nn, hq0_sum, hq0_ge⟩
    have hj₀_le : dotProduct (fun s ↦ X₁ i (histIdx k S j₀ s))
        (fun s ↦ X₁ n (queryBlockIdx k S j₀ s)) ≤ 2 * η₁ :=
      dotProduct_le_of_simplex_mismatch hj₀_ne
        (fun s ↦ hidden1_histIdx_nonneg hk hH₀ κ₁ κ₂ seq i j₀ s)
        (sum_hidden1_histIdx hk hH₀ κ₁ κ₂ seq i j₀) hq0_nn hq0_sum
        (hidden1_histIdx_ge_of_lag hk hH₀ κ₁ κ₂ seq j₀ (i := i) (by omega)) hq0_ge
    have herase_le : ∑ j ∈ Finset.univ.erase j₀, dotProduct (fun s ↦ X₁ i (histIdx k S j s))
        (fun s ↦ X₁ n (queryBlockIdx k S j s)) ≤ (k : ℝ) - 1 := by
      calc ∑ j ∈ Finset.univ.erase j₀, dotProduct (fun s ↦ X₁ i (histIdx k S j s))
            (fun s ↦ X₁ n (queryBlockIdx k S j s))
          ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ block_dotProduct_le_one hk hH₀ κ₁ κ₂ seq hn i j
        _ = (k : ℝ) - 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j₀), Nat.cast_sub hk]
    linarith

/-! ### Logit Formula and Quantitative Error Bound -/

private lemma logits_warmupTransformer {k S T : ℕ} (hk : 1 ≤ k) {H : Fin 2 → ℕ}
    (hH₀ : k ≤ H 0) (hH₁ : 1 ≤ H 1) (κ₁ κ₂ : ℝ) (seq : Fin T → Fin S) (n : Fin T)
    (x : Fin S) :
    (warmupTransformer k S hk H κ₁ κ₂).logits seq n x =
      ∑ i ∈ NeuralNetwork.causalMask T n,
        (warmupLayer2Head k S hk κ₂).attnWeights
          ((warmupTransformer k S hk H κ₁ κ₂).hiddenAt seq 1 (by omega)) n i *
          oneHotVec (seq i) x := by
  set M := warmupTransformer k S hk H κ₁ κ₂
  set X₁ := M.hiddenAt seq 1 (by omega)
  rw [AttentionOnlyTransformer.logits_apply, AttentionOnlyTransformer.finalHidden_def,
    NeuralNetwork.AffineLayer.eval_apply]
  have hout : ∀ v : Fin ((k + 2) * S + k + 1) → ℝ,
      (M.outLinear.weight.mulVec v) x + M.outLinear.bias x = v (outIdx k S x) := fun v ↦ by
    simp [M, warmupOutLinear, Matrix.mulVec, dotProduct]
  rw [hout, AttentionOnlyTransformer.hiddenAt_succ, AttnOnlyLayer.eval_apply, Pi.add_apply]
  have hX₁_eq : M.hiddenAt seq 1 (Nat.le_of_succ_le le_rfl) = X₁ := rfl
  have hL1 : M.layers ⟨1, by omega⟩ = warmupLayer2 k S (H 1) hk κ₂ := rfl
  have hout0 : X₁ n (outIdx k S x) = 0 := hidden1_outIdx hk hH₀ κ₁ κ₂ seq n x
  rw [hX₁_eq, hL1, hout0, zero_add, warmupLayer2,
    AttnOnlyLayer.attnOut_eq_sum_wOBlock, Finset.sum_apply]
  simp only [AttnOnlyLayer.wOBlock_ofBlocks, AttnOnlyLayer.heads_ofBlocks]
  let r₀ : Fin (H 1) := ⟨0, hH₁⟩
  have hsum_r : ∀ r : Fin (H 1),
      (((if r.val = 0 then (1 : Matrix _ _ ℝ) else 0).mulVec
        ((warmupLayer2Head k S hk κ₂).eval X₁ n)) (outIdx k S x)) =
        if r = r₀ then (warmupLayer2Head k S hk κ₂).eval X₁ n (outIdx k S x) else 0 := fun r ↦ by
    by_cases hr : r = r₀
    · subst hr; simp [r₀]
    · have hr0 : r.val ≠ 0 := fun hv ↦ hr (Fin.ext hv)
      simp [hr, hr0]
  simp_rw [hsum_r]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RelPosHead.eval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hpv : (warmupLayer2Head k S hk κ₂).posV (n.val - i.val) = 0 := rfl
  have hge : k + 1 + (k + 1) * S ≤ (outIdx k S x).val := by simp
  have hb : (⟨k + 1 + ((outIdx k S x).val - (k + 1 + (k + 1) * S)), by
      have hsp : (k + 2) * S = (k + 1) * S + S := Nat.succ_mul (k + 1) S
      have hle : S ≤ (k + 2) * S := Nat.le_mul_of_pos_left S (by omega)
      omega⟩ : Fin ((k + 2) * S + k + 1)) = curIdx k S x := by ext; simp
  rw [hpv, add_zero]
  simp only [warmupLayer2Head, Matrix.mulVec, dotProduct, Matrix.of_apply, hge, ↓reduceDIte, hb,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hidden1_curIdx hk hH₀ κ₁ κ₂ seq i x

private lemma one_le_log_of_four_le {y : ℝ} (hy : 4 ≤ y) : 1 ≤ Real.log y := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 :=
    mul_le_mul hexp_half hexp_half hpos.le (by norm_num)
  rw [← Real.exp_add] at hsq
  norm_num at hsq
  have hlog := Real.log_le_log (Real.exp_pos 1) (hsq.trans hy)
  rwa [Real.log_exp] at hlog

private lemma abs_tilted_sub_inv_le {ι : Type*} {M : Finset ι} (hMne : M.Nonempty)
    {r : ι → ℝ} {δ : ℝ} (hδ_half : δ ≤ 1 / 2)
    (hr : ∀ m ∈ M, -δ ≤ r m ∧ r m ≤ 0) {i : ι} (hi : i ∈ M) :
    |Real.exp (r i) / (∑ m ∈ M, Real.exp (r m)) - (M.card : ℝ)⁻¹| ≤
      (M.card : ℝ)⁻¹ * (2 * δ) := by
  set Z := ∑ m ∈ M, Real.exp (r m)
  have hδ0 : 0 ≤ δ := by linarith [(hr i hi).1, (hr i hi).2]
  have hcard_pos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast hMne.card_pos
  have hZ_pos : 0 < Z := Finset.sum_pos (fun m _ ↦ Real.exp_pos (r m)) hMne
  have hZ_low : (M.card : ℝ) * Real.exp (-δ) ≤ Z :=
    (Finset.sum_le_sum fun m hm ↦ Real.exp_le_exp.mpr (hr m hm).1).trans_eq' (by simp)
  have hZ_up : Z ≤ (M.card : ℝ) :=
    (Finset.sum_le_sum fun m hm ↦ (by simpa using Real.exp_le_exp.mpr (hr m hm).2 :
      Real.exp (r m) ≤ 1)).trans_eq (by simp)
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hexp_pos : Real.exp δ ≤ 1 + 2 * δ := by
    have hprod : (1 - δ) * Real.exp δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos δ).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    exact le_of_mul_le_mul_left (hprod.trans (by nlinarith [sq_nonneg δ])) (by linarith)
  rw [abs_le]
  constructor
  · have hlow : (M.card : ℝ)⁻¹ * Real.exp (-δ) ≤ Real.exp (r i) / Z := by
      calc (M.card : ℝ)⁻¹ * Real.exp (-δ)
          = Real.exp (-δ) / (M.card : ℝ) := by ring
        _ ≤ Real.exp (r i) / (M.card : ℝ) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hr i hi).1) hcard_pos.le
        _ ≤ Real.exp (r i) / Z :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hZ_pos hZ_up
    have hstep : (M.card : ℝ)⁻¹ * (1 - 2 * δ) ≤ (M.card : ℝ)⁻¹ * Real.exp (-δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hcard_pos.le)
    linarith
  · have hhigh : Real.exp (r i) / Z ≤ (M.card : ℝ)⁻¹ * Real.exp δ := by
      calc Real.exp (r i) / Z
          ≤ 1 / Z := div_le_div_of_nonneg_right
            (by simpa using Real.exp_le_exp.mpr (hr i hi).2) hZ_pos.le
        _ ≤ 1 / ((M.card : ℝ) * Real.exp (-δ)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hcard_pos (Real.exp_pos _)) hZ_low
        _ = (M.card : ℝ)⁻¹ * Real.exp δ := by rw [one_div, mul_inv, ← Real.exp_neg, neg_neg]
    linarith [mul_le_mul_of_nonneg_left hexp_pos (inv_nonneg.mpr hcard_pos.le)]

/-- Parameterized non-asymptotic accuracy bound for `warmupTransformer`: for any `1 ≤ k`,
`k + 1 ≤ T`, head schedule `H` with `k ≤ H 0` and `1 ≤ H 1`, and scale parameter `N ≥ T`, setting
`κ₁ = warmupKappa1 k N` and `κ₂ = warmupKappa2 N` yields prediction error at most `2 / N` uniformly
over all sequences with nonempty matching set. -/
theorem abs_predict_warmupTransformer_sub_condKGram_le {k S T : ℕ} (hk : 1 ≤ k)
    (hT : k + 1 ≤ T) {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0) (hH₁ : 1 ≤ H 1)
    {N : ℝ} (hTN : (T : ℝ) ≤ N) (seq : Fin T → Fin S)
    (hne : (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty) (x : Fin S) :
    |(warmupTransformer k S hk H (warmupKappa1 k N) (warmupKappa2 N)).predict seq x -
        condKGram k seq x| ≤ 2 / N := by
  have hT_pos : 0 < T := by omega
  have hN2 : 2 ≤ N := (show (2 : ℝ) ≤ (T : ℝ) by exact_mod_cast (show 2 ≤ T by omega)).trans hTN
  have hN_pos : 0 < N := by linarith
  have hN2_pos : 0 < N + 2 := by linarith
  have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
  set κ₁ := warmupKappa1 k N
  set κ₂ := warmupKappa2 N
  set Mnet := warmupTransformer k S hk H κ₁ κ₂
  set last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  have hlast_k : k ≤ last.val := by dsimp [last]; omega
  have hlog1 : 1 ≤ Real.log (N + 2) := one_le_log_of_four_le (by linarith)
  have hlog_le : Real.log (N + 2) ≤ N + 2 := by
    have h := Real.add_one_le_exp (Real.log (N + 2))
    rw [Real.exp_log hN2_pos] at h; linarith
  have hκ₂_ge : 4 ≤ κ₂ := by change 4 ≤ 4 * Real.log (N + 2); linarith
  have hκ₂_nn : 0 ≤ κ₂ := by linarith
  have hκ₂_le : κ₂ ≤ 4 * (N + 2) := by change 4 * Real.log (N + 2) ≤ 4 * (N + 2); linarith
  set η₁ := (T : ℝ) * Real.exp (-κ₁)
  set δ_on := κ₂ * (2 * (k : ℝ) + 1) * η₁
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_κ₁ : 16 * ((N + 2) ^ 3 * ((k : ℝ) + 2)) ≤ Real.exp κ₁ := by
    change 16 * ((N + 2) ^ 3 * ((k : ℝ) + 2)) ≤
      Real.exp (3 * Real.log (N + 2) + Real.log ((k : ℝ) + 2) + 4)
    rw [Real.exp_add, Real.exp_add, show (3 : ℝ) * Real.log (N + 2) = ↑(3 : ℕ) * Real.log (N + 2)
      by norm_num, Real.exp_nat_mul, Real.exp_log hN2_pos, Real.exp_log hk2_pos, mul_comm 16]
    exact mul_le_mul_of_nonneg_left hexp4 (by positivity)
  have hδ_on_le : δ_on ≤ 1 / (2 * (N + 2)) := by
    have h1 : κ₂ * (2 * (k : ℝ) + 1) ≤ (4 * (N + 2)) * (2 * ((k : ℝ) + 2)) :=
      mul_le_mul hκ₂_le (by linarith) (by positivity) (by positivity)
    have h2 : (κ₂ * (2 * (k : ℝ) + 1)) * (T : ℝ) ≤
        ((4 * (N + 2)) * (2 * ((k : ℝ) + 2))) * (N + 2) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have hle_exp : 2 * (N + 2) * (κ₂ * (2 * (k : ℝ) + 1) * (T : ℝ)) ≤ Real.exp κ₁ :=
      (by nlinarith : 2 * (N + 2) * (κ₂ * (2 * (k : ℝ) + 1) * (T : ℝ)) ≤
        16 * ((N + 2) ^ 3 * ((k : ℝ) + 2))).trans hexp_κ₁
    dsimp only [δ_on, η₁]
    rw [Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc,
      div_le_div_iff₀ (Real.exp_pos κ₁) (by positivity)]
    linarith
  have hδ_on_half : δ_on ≤ 1 / 2 :=
    hδ_on_le.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hη₁_le : η₁ ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h12 : 12 * η₁ ≤ δ_on :=
      mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ κ₂ * (2 * (k : ℝ) + 1) by nlinarith)
        (by positivity)
    linarith
  set X₁ := Mnet.hiddenAt seq 1 (by omega)
  set s_mask := NeuralNetwork.causalMask T last
  set Mset := matchIndices k seq last
  set g : Fin T → ℝ := fun i ↦ (warmupLayer2Head k S hk κ₂).score X₁ last i
  set C := κ₂ * (k + 1 : ℝ)
  set r : Fin T → ℝ := fun i ↦ g i - C
  set Δ := κ₂ * (1 - 2 * η₁)
  have hMs : Mset ⊆ s_mask := fun i hi ↦
    NeuralNetwork.mem_causalMask_iff.mpr (mem_matchIndices_iff.mp hi).1
  have hr_bds : ∀ m ∈ Mset, -δ_on ≤ r m ∧ r m ≤ 0 := fun m hm ↦ by
    have hb := score_layer2_bounds_on_match hk hH₀ hκ₂_nn seq hlast_k hη₁_le hm
    dsimp only [r, g, C, δ_on, η₁, X₁, Mnet] at hb ⊢
    exact ⟨by linarith, by linarith⟩
  have hoff : ∀ j ∈ s_mask, j ∉ Mset → g j ≤ C - Δ := fun j hjs hjnot ↦ by
    have hb := score_layer2_le_off_match hk hH₀ (κ₁ := κ₁) hκ₂_nn seq hlast_k hjs hjnot
    dsimp only [g, C, Δ, η₁, X₁, Mnet] at hb ⊢; linarith
  set Z := ∑ m ∈ Mset, Real.exp (r m)
  set ptilt : Fin T → ℝ := fun i ↦ if i ∈ Mset then Real.exp (r i) / Z else 0
  have hZ_low : Real.exp (-δ_on) ≤ Z := by
    have hc1 : (1 : ℝ) ≤ (Mset.card : ℝ) := by exact_mod_cast hne.card_pos
    calc Real.exp (-δ_on) ≤ (Mset.card : ℝ) * Real.exp (-δ_on) :=
          by simpa using mul_le_mul_of_nonneg_right hc1 (Real.exp_pos _).le
      _ ≤ Z := (Finset.sum_le_sum fun m hm ↦ Real.exp_le_exp.mpr (hr_bds m hm).1).trans_eq'
          (by simp)
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_low
  have hgap : 3 * Real.log (N + 2) ≤ Δ - δ_on := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2κ : 2 * κ₂ * η₁ ≤ δ_on :=
      mul_le_mul_of_nonneg_right (show 2 * κ₂ ≤ κ₂ * (2 * (k : ℝ) + 1) by nlinarith)
        (by positivity)
    have h1 : 2 * δ_on ≤ 1 / (N + 2) := by
      have h := mul_le_mul_of_nonneg_left hδ_on_le zero_le_two
      field_simp [hN2_pos.ne'] at h ⊢; exact h
    have h2 : 1 / (N + 2) ≤ 1 := (div_le_one hN2_pos).mpr (by linarith)
    have hΔ_eq : Δ = 4 * Real.log (N + 2) - 2 * κ₂ * η₁ := by
      dsimp only [Δ, κ₂, warmupKappa2]; ring
    linarith
  have hsoft : ∀ i ∈ s_mask,
      |s_mask.softmax g i - ptilt i| ≤ (T : ℝ) * Real.exp (-(3 * Real.log (N + 2))) :=
    fun i hi ↦ by
    have h1 := abs_softmax_sub_tilted_le hMs hne (r := r) (fun m _ ↦ by dsimp [r]; ring) hoff hi
    have hsdiff : ((s_mask \ Mset).card : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    calc |s_mask.softmax g i - ptilt i|
        ≤ ((s_mask \ Mset).card : ℝ) * Real.exp (-Δ) / Z := h1
      _ ≤ (T : ℝ) * Real.exp (-Δ) / Real.exp (-δ_on) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsdiff (Real.exp_pos _).le)
            hZ_pos.le).trans (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hZ_low)
      _ = (T : ℝ) * Real.exp (δ_on - Δ) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.exp_neg, neg_neg, ← Real.exp_add]; ring_nf
      _ ≤ (T : ℝ) * Real.exp (-(3 * Real.log (N + 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg T)
  have hone_le : ∀ i : Fin T, oneHotVec (seq i) x ≤ 1 := fun i ↦ by
    rw [oneHotVec_apply]; split_ifs <;> norm_num
  have hlogit_err : |Mnet.logits seq last x - condKGram k seq x| ≤ 2 / N := by
    have hlogit_eq : Mnet.logits seq last x =
        ∑ i ∈ s_mask, s_mask.softmax g i * oneHotVec (seq i) x := by
      rw [logits_warmupTransformer hk hH₀ hH₁]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [RelPosHead.attnWeights_of_mem _ _ last hi]
    have hcond_eq : condKGram k seq x =
        ∑ i ∈ s_mask, (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x := by
      rw [condKGram_eq_sum_oneHotVec k hT_pos seq x]
      change (∑ i ∈ Mset, oneHotVec (seq i) x) / (Mset.card : ℝ) = _
      rw [div_eq_mul_inv, mul_comm, Finset.mul_sum, ← Finset.sum_subset hMs]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hinot; simp [hinot]
    rw [hlogit_eq, hcond_eq, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ s_mask, (s_mask.softmax g i * oneHotVec (seq i) x -
            (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x)|
        ≤ ∑ i ∈ s_mask, |(s_mask.softmax g i -
            (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)) * oneHotVec (seq i) x| := by
          simp_rw [← sub_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s_mask, (|s_mask.softmax g i - ptilt i| * oneHotVec (seq i) x +
            |ptilt i - (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)| * oneHotVec (seq i) x) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (oneHotVec_nonneg _ _), ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (oneHotVec_nonneg _ _)
          have hsp : s_mask.softmax g i - (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0) =
              (s_mask.softmax g i - ptilt i) +
                (ptilt i - (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)) := by ring
          rw [hsp]; exact abs_add_le _ _
      _ = (∑ i ∈ s_mask, |s_mask.softmax g i - ptilt i| * oneHotVec (seq i) x) +
            ∑ i ∈ s_mask,
              |ptilt i - (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)| * oneHotVec (seq i) x :=
          Finset.sum_add_distrib
      _ ≤ 1 / N + 1 / N := by
          refine add_le_add ?_ ?_
          · have hcm : (s_mask.card : ℝ) ≤ (T : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
            have hexp3 : Real.exp (-(3 * Real.log (N + 2))) = ((N + 2) ^ 3)⁻¹ := by
              rw [Real.exp_neg, show (3 : ℝ) * Real.log (N + 2) = ↑(3 : ℕ) * Real.log (N + 2)
                by norm_num, Real.exp_nat_mul, Real.exp_log hN2_pos]
            calc ∑ i ∈ s_mask, |s_mask.softmax g i - ptilt i| * oneHotVec (seq i) x
                ≤ ∑ _i ∈ s_mask, (T : ℝ) * Real.exp (-(3 * Real.log (N + 2))) :=
                  Finset.sum_le_sum fun i hi ↦
                    (mul_le_mul_of_nonneg_left (hone_le i) (abs_nonneg _)).trans
                      (by rw [mul_one]; exact hsoft i hi)
              _ = (s_mask.card : ℝ) * ((T : ℝ) * ((N + 2) ^ 3)⁻¹) := by simp [hexp3]
              _ ≤ N * (N * ((N + 2) ^ 3)⁻¹) :=
                  mul_le_mul (hcm.trans hTN)
                    (mul_le_mul_of_nonneg_right hTN (by positivity)) (by positivity) hN_pos.le
              _ = N ^ 2 / (N + 2) ^ 3 := by ring
              _ ≤ N ^ 2 / N ^ 3 := div_le_div_of_nonneg_left (sq_nonneg N) (pow_pos hN_pos 3)
                  (pow_le_pow_left₀ hN_pos.le (by linarith) 3)
              _ = 1 / N := by field_simp [hN_pos.ne']
          · have hsub_eq : ∑ i ∈ s_mask,
                |ptilt i - (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)| * oneHotVec (seq i) x =
                ∑ i ∈ Mset, |Real.exp (r i) / Z - (Mset.card : ℝ)⁻¹| * oneHotVec (seq i) x := by
              rw [← Finset.sum_subset hMs]
              · exact Finset.sum_congr rfl fun i hi ↦ by simp [ptilt, hi]
              · intro i _ hinot; simp [ptilt, hinot]
            rw [hsub_eq]
            have hne0 : (Mset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
            calc ∑ i ∈ Mset, |Real.exp (r i) / Z - (Mset.card : ℝ)⁻¹| * oneHotVec (seq i) x
                ≤ ∑ _i ∈ Mset, (Mset.card : ℝ)⁻¹ * (2 * δ_on) :=
                  Finset.sum_le_sum fun i hi ↦
                    (mul_le_mul_of_nonneg_left (hone_le i) (abs_nonneg _)).trans
                      (by rw [mul_one]; exact abs_tilted_sub_inv_le hne hδ_on_half hr_bds hi)
              _ = 2 * δ_on := by
                  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne0,
                    one_mul]
              _ ≤ 1 / (N + 2) := by
                  have h := mul_le_mul_of_nonneg_left hδ_on_le zero_le_two
                  field_simp [hN2_pos.ne'] at h ⊢; exact h
              _ ≤ 1 / N := div_le_div_of_nonneg_left zero_le_one hN_pos (by linarith)
      _ = 2 / N := by ring
  rw [AttentionOnlyTransformer.predict_of_pos hT_pos]
  rw [← NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg k seq x)]
  have hlip : |NeuralNetwork.relu (Mnet.logits seq last x) -
      NeuralNetwork.relu (condKGram k seq x)| ≤
      |Mnet.logits seq last x - condKGram k seq x| := by
    simpa [Real.dist_eq, one_mul] using
      NeuralNetwork.lipschitzWith_relu.dist_le_mul (Mnet.logits seq last x) (condKGram k seq x)
  exact hlip.trans hlogit_err

/-! ### Main Theorems: Quantitative $O(\log T)$ Bound and Uniform Representation -/

/-- Quantitative finite-temperature representation bound for two-layer attention-only
transformers: for `1 ≤ k`, `k + 1 ≤ T`, and any head schedule `H` with `k ≤ H 0` and `1 ≤ H 1`,
setting `κ₂ = 4 * Real.log (T + 2)` and `κ₁ = 3 * Real.log (T + 2) + Real.log (k + 2) + 4` ensures
all weight and relative-position entries are bounded by `O(log T)` while achieving uniform additive
error at most `2 / (T : ℝ)` across all sequences with nonempty matching set. -/
theorem theorem_simple_k_quant {k S T : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    {H : Fin 2 → ℕ} (hH₀ : k ≤ H 0) (hH₁ : 1 ≤ H 1) :
    let κ₁ := 3 * Real.log ((T : ℝ) + 2) + Real.log ((k : ℝ) + 2) + 4
    let κ₂ := 4 * Real.log ((T : ℝ) + 2)
    let M := warmupTransformer k S hk H κ₁ κ₂
    κ₁ ≤ 4 * Real.log ((T : ℝ) + 2) + 4 ∧
      κ₂ = 4 * Real.log ((T : ℝ) + 2) ∧
      ∀ (seq : Fin T → Fin S),
        (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
        ∀ x : Fin S, |M.predict seq x - condKGram k seq x| ≤ 2 / (T : ℝ) := by
  dsimp only
  have hlog_mono : Real.log ((k : ℝ) + 2) ≤ Real.log ((T : ℝ) + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have hkT : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show k ≤ T by omega)
    linarith
  exact ⟨by linarith, rfl, fun seq hne x ↦
    abs_predict_warmupTransformer_sub_condKGram_le hk hT hH₀ hH₁ le_rfl seq hne x⟩

/-- A 2-layer attention-only transformer in dimension `(k + 2) * S + k + 1` uniformly represents
the conditional $k$-gram model both under head schedule `![k, 1]` and under uniform `k`-head
layers `fun _ ↦ k`. -/
theorem theorem_simple_k {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    AttnOnlyRepresentsCondKGram k S 2 ((k + 2) * S + k + 1) ![k, 1] ∧
      AttnOnlyRepresentsCondKGram k S 2 ((k + 2) * S + k + 1) (fun _ ↦ k) := by
  have hgeneral : ∀ (H : Fin 2 → ℕ), k ≤ H 0 → 1 ≤ H 1 →
      AttnOnlyRepresentsCondKGram k S 2 ((k + 2) * S + k + 1) H := by
    intro H hH₀ hH₁
    rw [attnOnlyRepresentsCondKGram_iff]
    intro T hT ε hε
    let N : ℝ := max (T : ℝ) (3 / ε)
    refine ⟨warmupTransformer k S hk H (warmupKappa1 k N) (warmupKappa2 N), fun seq hne x ↦ ?_⟩
    have hle := abs_predict_warmupTransformer_sub_condKGram_le hk hT hH₀ hH₁
      (le_max_left (T : ℝ) (3 / ε)) seq hne x
    have hlt : 2 / N < ε := by
      calc 2 / N ≤ 2 / (3 / ε) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) (le_max_right (T : ℝ) (3 / ε))
        _ = (2 / 3) * ε := by field_simp [hε.ne']
        _ < ε := by linarith
    exact hle.trans_lt hlt
  exact ⟨hgeneral ![k, 1] le_rfl le_rfl, hgeneral (fun _ ↦ k) le_rfl hk⟩

/-- The conditional $1$-gram model is uniformly represented by a 2-layer, 1-head attention-only
transformer with embedding dimension `3 * S + 2`. -/
theorem theorem_simple (S : ℕ) :
    AttnOnlyRepresentsCondKGram 1 S 2 (3 * S + 2) (fun _ ↦ 1) := by
  have hdim : (1 + 2) * S + 1 + 1 = 3 * S + 2 := by ring
  simpa [hdim] using (theorem_simple_k le_rfl S).2

/-! ### Intended-Domain Non-Vacuity Verification (`k = 1, S = 2, T = 4`) -/

/-- Exact evaluation of `condKGram 1` on the binary length-4 sequence `![0, 1, 0, 0]` at symbol
`1`, confirming nonempty history matches `{1, 3}` and empirical conditional probability `1 / 2`. -/
theorem condKGram_example_seq :
    let seq : Fin 4 → Fin 2 := ![0, 1, 0, 0]
    (matchIndices 1 seq ⟨3, by omega⟩).Nonempty ∧
      condKGram 1 seq 1 = 1 / 2 := by
  dsimp only
  have hm0 : (0 : Fin 4) ∉ matchIndices 1 (![0, 1, 0, 0] : Fin 4 → Fin 2) ⟨3, by omega⟩ := by
    rw [mem_matchIndices_iff, historyMatches_iff]
    rintro ⟨_, h1, _⟩; simp at h1
  have hm1 : (1 : Fin 4) ∈ matchIndices 1 (![0, 1, 0, 0] : Fin 4 → Fin 2) ⟨3, by omega⟩ := by
    rw [mem_matchIndices_iff, historyMatches_iff]
    refine ⟨by decide, ⟨by decide, by decide, fun j ↦ ?_⟩⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; rfl
  have hm2 : (2 : Fin 4) ∉ matchIndices 1 (![0, 1, 0, 0] : Fin 4 → Fin 2) ⟨3, by omega⟩ := by
    rw [mem_matchIndices_iff, historyMatches_iff]
    rintro ⟨_, _, _, hall⟩
    have h0 := hall 0
    simp at h0
  have hm3 : (3 : Fin 4) ∈ matchIndices 1 (![0, 1, 0, 0] : Fin 4 → Fin 2) ⟨3, by omega⟩ := by
    rw [mem_matchIndices_iff, historyMatches_iff]
    refine ⟨by decide, ⟨by decide, by decide, fun j ↦ ?_⟩⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; rfl
  have hM_eq : matchIndices 1 (![0, 1, 0, 0] : Fin 4 → Fin 2) ⟨3, by omega⟩ =
      ({1, 3} : Finset (Fin 4)) := by
    ext ⟨v, hv⟩
    match v with
    | 0 => exact iff_of_false hm0 (by simp)
    | 1 => exact iff_of_true hm1 (by simp)
    | 2 => exact iff_of_false hm2 (by simp)
    | 3 => exact iff_of_true hm3 (by simp)
    | n + 4 => omega
  refine ⟨⟨1, hm1⟩, ?_⟩
  rw [condKGram_of_pos 1 (by decide) (![0, 1, 0, 0] : Fin 4 → Fin 2) 1, hM_eq]
  have hfilt : (({1, 3} : Finset (Fin 4)).filter
      (fun i ↦ (![0, 1, 0, 0] : Fin 4 → Fin 2) i = 1)) = ({1} : Finset (Fin 4)) := by decide
  have hcardM : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hfilt, hcardM, Finset.card_singleton]
  norm_num

/-- Concrete finite-temperature instantiation of `warmupTransformer` on `seq = ![0, 1, 0, 0]`
(`k = 1, S = 2, T = 4`) achieving explicit prediction accuracy `< 1 / 10` around `1 / 2`. -/
theorem warmupTransformer_example_approx :
    let seq : Fin 4 → Fin 2 := ![0, 1, 0, 0]
    let M := warmupTransformer 1 2 le_rfl (fun _ ↦ 1) (warmupKappa1 1 21) (warmupKappa2 21)
    |M.predict seq 1 - 1 / 2| < 1 / 10 := by
  dsimp only
  rcases condKGram_example_seq with ⟨hne, hval⟩
  have hbound := abs_predict_warmupTransformer_sub_condKGram_le (k := 1) (S := 2) (T := 4)
    le_rfl (by omega) (H := fun _ ↦ 1) le_rfl le_rfl (N := 21) (by norm_num)
    (![0, 1, 0, 0] : Fin 4 → Fin 2) hne 1
  rw [hval] at hbound
  linarith

end Papers.arxiv_2407_17686
